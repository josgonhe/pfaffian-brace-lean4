module

public import MathLean.Erdos151.D5.BicWCaseB_Part1

@[expose] public section

-- === Merged from hbicw_case3.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

section Case3NotCofacing

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Cyclic open-closed arc [a, b) on Fin m (for a ≠ b). -/
def inFinArc (m : ℕ) (a b r : Fin m) : Prop :=
  (a.val < b.val ∧ a.val ≤ r.val ∧ r.val < b.val) ∨
  (b.val < a.val ∧ (a.val ≤ r.val ∨ r.val < b.val))

/-- Previous element on Fin m (for 0 < m). -/
def prevFin (m : ℕ) (hm : 0 < m) (b : Fin m) : Fin m :=
  ⟨(b.val + m - 1) % m, Nat.mod_lt _ hm⟩

/-- Helper: cyclic shift inverse on Fin m. -/
private lemma fin_rot_inv {m : ℕ} (hm : 0 < m) (s r : Fin m) :
    (⟨(s.val + (r.val + m - s.val) % m) % m, Nat.mod_lt _ hm⟩ : Fin m) = r := by
  apply Fin.ext; dsimp only
  by_cases hle : s.val ≤ r.val
  · have h1 : (r.val + m - s.val) % m = r.val - s.val := by
      rw [show r.val + m - s.val = (r.val - s.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show s.val + (r.val - s.val) = r.val by omega, Nat.mod_eq_of_lt r.isLt]
  · have h1 : (r.val + m - s.val) % m = r.val + m - s.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show s.val + (r.val + m - s.val) = r.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

/-- Helper: cyclic rotation of 4 distinct elements in order on Fin m produces 4 elements
with strictly increasing values alternating A₁/A₂ (in one of the two parities). -/
private lemma four_cycle_to_sorted {m : ℕ} (hm : 3 ≤ m) (A₁ A₂ : Fin m → Prop)
    (s : Fin m) (k₁ k₂ k₃ : ℕ) (hk1 : 0 < k₁) (hk12 : k₁ < k₂) (hk23 : k₂ < k₃) (hk3 : k₃ < m)
    (h0 : A₁ s)
    (h1 : A₂ ⟨(s.val + k₁) % m, Nat.mod_lt _ (by omega)⟩)
    (h2 : A₁ ⟨(s.val + k₂) % m, Nat.mod_lt _ (by omega)⟩)
    (h3 : A₂ ⟨(s.val + k₃) % m, Nat.mod_lt _ (by omega)⟩) :
    ∃ a b c d : Fin m, a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
      ((A₁ a ∧ A₂ b ∧ A₁ c ∧ A₂ d) ∨ (A₂ a ∧ A₁ b ∧ A₂ c ∧ A₁ d)) := by
  let x₀ : Fin m := s
  let x₁ : Fin m := ⟨(s.val + k₁) % m, Nat.mod_lt _ (by omega)⟩
  let x₂ : Fin m := ⟨(s.val + k₂) % m, Nat.mod_lt _ (by omega)⟩
  let x₃ : Fin m := ⟨(s.val + k₃) % m, Nat.mod_lt _ (by omega)⟩
  by_cases hlt3 : s.val + k₃ < m
  · refine ⟨x₀, x₁, x₂, x₃, ?_, ?_, ?_, Or.inl ⟨h0, h1, h2, h3⟩⟩
    · dsimp [x₀, x₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · dsimp [x₁, x₂]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · dsimp [x₂, x₃]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases hlt2 : s.val + k₂ < m
    · refine ⟨x₃, x₀, x₁, x₂, ?_, ?_, ?_, Or.inr ⟨h3, h0, h1, h2⟩⟩
      · dsimp [x₃, x₀]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · dsimp [x₀, x₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · dsimp [x₁, x₂]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases hlt1 : s.val + k₁ < m
      · refine ⟨x₂, x₃, x₀, x₁, ?_, ?_, ?_, Or.inl ⟨h2, h3, h0, h1⟩⟩
        · dsimp [x₂, x₃]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp [x₃, x₀]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp [x₀, x₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨x₁, x₂, x₃, x₀, ?_, ?_, ?_, Or.inr ⟨h1, h2, h3, h0⟩⟩
        · dsimp [x₁, x₂]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp [x₂, x₃]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp [x₃, x₀]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Cyclic separability dichotomy for Case 3:** -/
theorem cyclic_sep_dichotomy {m : ℕ} (hm : 3 ≤ m) (A₁ A₂ : Fin m → Prop)
    [DecidablePred A₁] [DecidablePred A₂]
    (hcov : ∀ r : Fin m, A₁ r ∨ A₂ r)
    (hc1 : 2 ≤ (Finset.univ.filter A₁).card)
    (hc2 : 2 ≤ (Finset.univ.filter A₂).card) :
    (∃ a b : Fin m, a ≠ b ∧ (∀ r, inFinArc m a b r ↔ A₂ r) ∧ (∀ r, ¬ inFinArc m a b r ↔ A₁ r)) ∨
    (∃ a b : Fin m, a ≠ b ∧ (∀ r, inFinArc m a b r ↔ A₂ r) ∧
      (∀ r, (¬ inFinArc m a b r ∨ r = prevFin m (by omega) b) ↔ A₁ r)) ∨
    (∃ a b : Fin m, a ≠ b ∧ (∀ r, inFinArc m a b r ↔ A₁ r) ∧
      (∀ r, (¬ inFinArc m a b r ∨ r = prevFin m (by omega) b) ↔ A₂ r)) ∨
    (∃ s₁ s₂ : Fin m, s₁ ≠ s₂ ∧ A₁ s₁ ∧ A₂ s₁ ∧ A₁ s₂ ∧ A₂ s₂) ∨
    (∃ a b c d : Fin m, a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
      ((A₁ a ∧ A₂ b ∧ A₁ c ∧ A₂ d) ∨ (A₂ a ∧ A₁ b ∧ A₂ c ∧ A₁ d))) := by
  by_cases hO1 : ∃ s₁ s₂ : Fin m, s₁ ≠ s₂ ∧ A₁ s₁ ∧ A₂ s₁ ∧ A₁ s₂ ∧ A₂ s₂
  · exact Or.inr (Or.inr (Or.inr (Or.inl hO1)))
  · push Not at hO1
    by_cases hsh : ∃ s : Fin m, A₁ s ∧ A₂ s
    · rcases hsh with ⟨s, hs1, hs2⟩
      have huniq : ∀ r : Fin m, r ≠ s → ¬ (A₁ r ∧ A₂ r) := fun r hrs ⟨h1, h2⟩ ↦ hO1 r s hrs h1 h2 hs1 hs2
      let p : ℕ → Fin m := fun j ↦ ⟨(s.val + j) % m, Nat.mod_lt _ (by omega)⟩
      have hp0 : p 0 = s := by apply Fin.ext; dsimp [p]; simp [Nat.mod_eq_of_lt s.isLt]
      have hp_ne : ∀ j, 0 < j → j < m → p j ≠ s := fun j hj0 hjm h ↦ by
        have hv := congrArg Fin.val h; dsimp [p] at hv
        by_cases hlt : s.val + j < m
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hex_non_s : ∀ (P : Fin m → Prop) [DecidablePred P], 2 ≤ (Finset.univ.filter P).card →
          ∃ j, 0 < j ∧ j < m ∧ P (p j) := by
        intro P _ hP
        rcases Finset.one_lt_card.mp (show 1 < (Finset.univ.filter P).card by omega) with ⟨x, hx, y, hy, hxy⟩
        have hpick : ∃ r : Fin m, r ≠ s ∧ P r :=
          if h : x = s then ⟨y, h ▸ hxy.symm, (Finset.mem_filter.mp hy).2⟩ else ⟨x, h, (Finset.mem_filter.mp hx).2⟩
        rcases hpick with ⟨r, hrs, hrP⟩
        let j := (r.val + m - s.val) % m
        have hj_lt : j < m := Nat.mod_lt _ (by omega)
        have hpr : p j = r := fin_rot_inv (by omega) s r
        have hj0 : 0 < j := by
          by_contra h0; have hjz : j = 0 := by omega
          rw [hjz, hp0] at hpr; exact hrs hpr.symm
        exact ⟨j, hj0, hj_lt, hpr.symm ▸ hrP⟩
      have hex1 := hex_non_s A₁ hc1
      have hex2 := hex_non_s A₂ hc2
      have hp_inj : ∀ a b, a < m → b < m → p a = p b → a = b := fun a b ha hb h ↦ by
        have hv := congrArg Fin.val h; dsimp [p] at hv
        by_cases ha' : s.val + a < m <;> by_cases hb' : s.val + b < m
        · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv; omega
        · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb'] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hinArc_pk_p1 : ∀ k, 1 < k → k < m → ∀ r : Fin m,
          inFinArc m (p k) (p 1) r ↔ (r = s ∨ ∃ j, k ≤ j ∧ j < m ∧ r = p j) := by
        intro k hk1 hkm r
        let j := (r.val + m - s.val) % m
        have hj_lt : j < m := Nat.mod_lt _ (by omega)
        have hpr : p j = r := fin_rot_inv (by omega) s r
        have hr_eq : r = s ↔ j = 0 := by
          constructor
          · intro h; subst h; exact hp_inj j 0 hj_lt (by omega) (hpr.trans hp0.symm)
          · intro h; rw [← hpr, h, hp0]
        have hiff : (r = s ∨ ∃ j', k ≤ j' ∧ j' < m ∧ r = p j') ↔ (j = 0 ∨ k ≤ j) := by
          constructor
          · rintro (h | ⟨j', hkj', hj'm, hr⟩)
            · exact Or.inl (hr_eq.mp h)
            · right; have := hp_inj j j' hj_lt hj'm (hpr.trans hr); omega
          · rintro (h | h)
            · exact Or.inl (hr_eq.mpr h)
            · exact Or.inr ⟨j, h, hj_lt, hpr.symm⟩
        rw [hiff, ← hpr]
        dsimp only [inFinArc, p]
        by_cases h1 : s.val + 1 < m
        · by_cases hk : s.val + k < m
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk]
            by_cases hj : s.val + j < m
            · rw [Nat.mod_eq_of_lt hj]; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            by_cases hj : s.val + j < m
            · rw [Nat.mod_eq_of_lt hj]; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · have hsm : s.val = m - 1 := by omega
          rw [hsm, show m - 1 + 1 = m by omega, Nat.mod_self,
              show m - 1 + k = (k - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hj0 : j = 0
          · rw [hj0, Nat.add_zero, Nat.mod_eq_of_lt (show m - 1 < m by omega)]; omega
          · rw [show m - 1 + j = (j - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hprev_p1 : prevFin m (by omega) (p 1) = s := by
        apply Fin.ext; dsimp [prevFin, p]
        by_cases h1 : s.val + 1 < m
        · rw [Nat.mod_eq_of_lt h1, show s.val + 1 + m - 1 = s.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
        · have hsm : s.val = m - 1 := by omega
          rw [hsm, show m - 1 + 1 = m by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hsep1_helper : ∀ (X Y : Fin m → Prop) [DecidablePred X] [DecidablePred Y],
          X s → Y s → (∀ r, X r ∨ Y r) → (∀ r, r ≠ s → ¬ (X r ∧ Y r)) →
          (∃ j, 0 < j ∧ j < m ∧ X (p j)) → (∃ j, 0 < j ∧ j < m ∧ Y (p j)) →
          (∀ i j, 1 ≤ i → i < j → j < m → Y (p i) → X (p j) → False) →
          ∃ a b : Fin m, a ≠ b ∧ (∀ r, inFinArc m a b r ↔ Y r) ∧
            (∀ r, (¬ inFinArc m a b r ∨ r = prevFin m (by omega) b) ↔ X r) := by
        intro X Y _ _ hXs hYs hXYcov hXYuniq hXex hYex hord
        have hneY : (Finset.Ico 1 m |>.filter (fun j ↦ Y (p j))).Nonempty := by
          rcases hYex with ⟨j, hj0, hjm, hjY⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjm⟩, hjY⟩⟩
        let k := (Finset.Ico 1 m |>.filter (fun j ↦ Y (p j))).min' hneY
        have hk_mem := Finset.min'_mem _ hneY
        have hk_lt : k < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk_mem).1).2
        have hk_Y : Y (p k) := (Finset.mem_filter.mp hk_mem).2
        have hk_gt1 : 1 < k := by
          rcases hXex with ⟨j₁, hj10, hj1m, hj1⟩
          have : j₁ < k := by
            by_contra hge; push Not at hge
            by_cases heq : j₁ = k
            · exact hXYuniq (p k) (hp_ne k (by omega) hk_lt) ⟨heq ▸ hj1, hk_Y⟩
            · exact hord k j₁ (Finset.mem_Ico.mp (Finset.mem_filter.mp hk_mem).1).1 (by omega) hj1m hk_Y hj1
          omega
        have hY_iff : ∀ r, inFinArc m (p k) (p 1) r ↔ Y r := fun r ↦ by
          rw [hinArc_pk_p1 k hk_gt1 hk_lt r]
          constructor
          · rintro (rfl | ⟨j, hkj, hjm, rfl⟩)
            · exact hYs
            · by_cases heq : j = k
              · exact heq ▸ hk_Y
              · exact (hXYcov (p j)).elim (fun hX ↦ False.elim (hord k j (by omega) (by omega) hjm hk_Y hX)) id
          · intro hrY
            by_cases hrs : r = s
            · exact Or.inl hrs
            · right
              let j := (r.val + m - s.val) % m
              have hj_lt : j < m := Nat.mod_lt _ (by omega)
              have hpr : p j = r := fin_rot_inv (by omega) s r
              have hj0 : 0 < j := by
                by_contra h0; have hjz : j = 0 := by omega
                rw [hjz, hp0] at hpr; exact hrs hpr.symm
              exact ⟨j, Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj_lt⟩, hpr ▸ hrY⟩), hj_lt, hpr.symm⟩
        refine ⟨p k, p 1, fun h ↦ by have := hp_inj k 1 hk_lt (by omega) h; omega, hY_iff, fun r ↦ ?_⟩
        rw [hprev_p1, hY_iff r]
        constructor
        · rintro (hnotY | rfl)
          · exact (hXYcov r).elim id (fun hY ↦ absurd hY hnotY)
          · exact hXs
        · intro hrX
          by_cases hrs : r = s
          · exact Or.inr hrs
          · exact Or.inl (fun hrY ↦ hXYuniq r hrs ⟨hrX, hrY⟩)
      by_cases hord1 : ∀ i j, 1 ≤ i → i < j → j < m → A₂ (p i) → A₁ (p j) → False
      · exact Or.inr (Or.inl (hsep1_helper A₁ A₂ hs1 hs2 hcov huniq hex1 hex2 hord1))
      · by_cases hord2 : ∀ i j, 1 ≤ i → i < j → j < m → A₁ (p i) → A₂ (p j) → False
        · exact Or.inr (Or.inr (Or.inl (hsep1_helper A₂ A₁ hs2 hs1 (fun r ↦ (hcov r).symm) (fun r hrs h ↦ huniq r hrs h.symm) hex2 hex1 hord2)))
        · right; right; right; right
          push Not at hord1 hord2
          rcases hord1 with ⟨i₁, j₁, hi1, hi1j1, hj1m, h2i1, h1j1⟩
          rcases hord2 with ⟨i₂, j₂, hi2, hi2j2, hj2m, h1i2, h2j2⟩
          rcases hcov (p 1) with hp1_1 | hp1_2
          · have hi1_gt1 : 1 < i₁ := by
              by_contra hle; have heq : i₁ = 1 := by omega
              exact huniq (p 1) (hp_ne 1 (by omega) (by omega)) ⟨hp1_1, heq ▸ h2i1⟩
            rcases four_cycle_to_sorted hm A₂ A₁ s 1 i₁ j₁ (by omega) hi1_gt1 hi1j1 hj1m hs2 hp1_1 h2i1 h1j1.1 with
              ⟨a, b, c, d, hab, hbc, hcd, h⟩
            exact ⟨a, b, c, d, hab, hbc, hcd, h.symm⟩
          · have hi2_gt1 : 1 < i₂ := by
              by_contra hle; have heq : i₂ = 1 := by omega
              exact huniq (p 1) (hp_ne 1 (by omega) (by omega)) ⟨heq ▸ h1i2, hp1_2⟩
            exact four_cycle_to_sorted hm A₁ A₂ s 1 i₂ j₂ (by omega) hi2_gt1 hi2j2 hj2m hs1 hp1_2 h1i2 h2j2.1
    · push Not at hsh
      have hA1_iff : ∀ r, A₁ r ↔ ¬ A₂ r := fun r ↦
        ⟨fun h1 h2 ↦ hsh r h1 h2, fun h2 ↦ (hcov r).elim id (fun h ↦ absurd h h2)⟩
      have hex_tr : ∃ a : Fin m, ¬ A₂ (prevFin m (by omega) a) ∧ A₂ a := by
        by_contra hno; push Not at hno
        rcases Finset.card_pos.mp (show 0 < (Finset.univ.filter A₂).card by omega) with ⟨x, hx⟩
        have hx2 : A₂ x := (Finset.mem_filter.mp hx).2
        have hall_back : ∀ k : ℕ, A₂ ((prevFin m (by omega))^[k] x) := fun k ↦ by
          induction k with
          | zero => exact hx2
          | succ k ih => rw [Function.iterate_succ_apply']; by_contra hnot; exact hno _ hnot ih
        have hprev_val : ∀ k : ℕ, ((prevFin m (by omega))^[k] x).val = (x.val + m - k % m) % m := fun k ↦ by
          induction k with
          | zero => simp [Nat.mod_eq_of_lt x.isLt]
          | succ k ih =>
            rw [Function.iterate_succ_apply']; dsimp only [prevFin]; rw [ih]
            have hk : k % m < m := Nat.mod_lt k (by omega)
            by_cases hkm : k % m + 1 = m
            · have hkp : (k + 1) % m = 0 := by
                rw [Nat.add_mod, show 1 % m = 1 from Nat.mod_eq_of_lt (by omega), hkm, Nat.mod_self]
              rw [hkp, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
              have hle : x.val + 1 ≤ m := by omega
              have hxm : x.val + m - k % m = x.val + 1 := by omega
              rw [hxm]
              by_cases hlt : x.val + 1 < m
              · rw [Nat.mod_eq_of_lt hlt, show x.val + 1 + m - 1 = x.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
              · have hxe : x.val + 1 = m := by omega
                rw [hxe, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · have hkp : (k + 1) % m = k % m + 1 := by
                rw [Nat.add_mod, show 1 % m = 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hkp]
              by_cases hlt : x.val + m - k % m < m
              · rw [Nat.mod_eq_of_lt hlt, show x.val + m - k % m + m - 1 = (x.val + m - (k % m + 1)) + m by omega, Nat.add_mod_right]
              · have hsub : (x.val + m - k % m) % m = x.val + m - k % m - m := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hsub, show x.val + m - k % m - m + m - 1 = x.val + m - (k % m + 1) by omega]
        rcases Finset.card_pos.mp (show 0 < (Finset.univ.filter A₁).card by omega) with ⟨y, hy⟩
        have hy1 : A₁ y := (Finset.mem_filter.mp hy).2
        let k := (x.val + m - y.val) % m
        have hk_eq : (prevFin m (by omega))^[k] x = y := by
          apply Fin.ext; rw [hprev_val k]; dsimp only [k]; rw [Nat.mod_mod]
          by_cases hle : y.val ≤ x.val
          · have h1 : (x.val + m - y.val) % m = x.val - y.val := by
              rw [show x.val + m - y.val = (x.val - y.val) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show x.val + m - (x.val - y.val) = y.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
          · have h1 : (x.val + m - y.val) % m = x.val + m - y.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show x.val + m - (x.val + m - y.val) = y.val by omega, Nat.mod_eq_of_lt y.isLt]
        exact (hA1_iff y).mp hy1 (hk_eq ▸ hall_back k)
      rcases hex_tr with ⟨a, ha_prev, ha2⟩
      let q : ℕ → Fin m := fun j ↦ ⟨(a.val + j) % m, Nat.mod_lt _ (by omega)⟩
      have hqm1 : q (m - 1) = prevFin m (by omega) a := by
        apply Fin.ext; dsimp [q, prevFin]; congr 1; omega
      have hne_out : (Finset.Ico 1 m |>.filter (fun j ↦ ¬ A₂ (q j))).Nonempty :=
        ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hqm1 ▸ ha_prev⟩⟩
      let k := (Finset.Ico 1 m |>.filter (fun j ↦ ¬ A₂ (q j))).min' hne_out
      have hk_mem := Finset.min'_mem _ hne_out
      have hk_ge1 : 1 ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk_mem).1).1
      have hk_lt : k < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk_mem).1).2
      have hk_not2 : ¬ A₂ (q k) := (Finset.mem_filter.mp hk_mem).2
      have hq_inArc : ∀ r : Fin m, inFinArc m a (q k) r ↔ ∃ j < k, r = q j := by
        intro r
        let j := (r.val + m - a.val) % m
        have hj_lt : j < m := Nat.mod_lt _ (by omega)
        have hqr : q j = r := fin_rot_inv (by omega) a r
        have hq_inj : ∀ x y, x < m → y < m → q x = q y → x = y := fun x y hx hy h ↦ by
          have hv := congrArg Fin.val h; dsimp [q] at hv
          by_cases hx' : a.val + x < m <;> by_cases hy' : a.val + y < m
          · rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at hv; omega
          · rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy'] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hiff : (∃ j' < k, r = q j') ↔ j < k :=
          ⟨fun ⟨j', hj'k, hr⟩ ↦ hq_inj j j' hj_lt (by omega) (hqr.trans hr) ▸ hj'k,
           fun hjk ↦ ⟨j, hjk, hqr.symm⟩⟩
        rw [hiff, ← hqr]
        dsimp only [inFinArc, q]
        by_cases hk' : a.val + k < m
        · rw [Nat.mod_eq_of_lt hk']
          by_cases hj' : a.val + j < m
          · rw [Nat.mod_eq_of_lt hj']; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          by_cases hj' : a.val + j < m
          · rw [Nat.mod_eq_of_lt hj']; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      by_cases hall_out : ∀ j, k ≤ j → j < m → ¬ A₂ (q j)
      · left
        have hA2_eq : ∀ r, inFinArc m a (q k) r ↔ A₂ r := fun r ↦ by
          rw [hq_inArc r]
          constructor
          · rintro ⟨j, hjk, rfl⟩
            by_cases hj0 : j = 0
            · subst hj0; convert ha2 using 1; apply Fin.ext; dsimp [q]; simp [Nat.mod_eq_of_lt a.isLt]
            · by_contra hnot
              have := Finset.min'_le (Finset.Ico 1 m |>.filter (fun j ↦ ¬ A₂ (q j))) j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hnot⟩)
              omega
          · intro hr2
            let j := (r.val + m - a.val) % m
            have hj_lt : j < m := Nat.mod_lt _ (by omega)
            have hqr : q j = r := fin_rot_inv (by omega) a r
            by_cases hjk : j < k
            · exact ⟨j, hjk, hqr.symm⟩
            · exact absurd (hqr ▸ hr2) (hall_out j (by omega) hj_lt)
        refine ⟨a, q k, fun h ↦ ?_, hA2_eq, fun r ↦ (not_congr (hA2_eq r)).trans (hA1_iff r).symm⟩
        have hv := congrArg Fin.val h; dsimp [q] at hv
        by_cases hk' : a.val + k < m
        · rw [Nat.mod_eq_of_lt hk'] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · right; right; right; right
        push Not at hall_out
        rcases hall_out with ⟨j, hkj, hjm, hj2⟩
        have hkj_lt : k < j := by
          by_contra hle; have heq : j = k := by omega
          exact hk_not2 (heq ▸ hj2)
        have hjm1 : j < m - 1 := by
          by_contra hge; have heq : j = m - 1 := by omega
          exact ha_prev (hqm1 ▸ heq ▸ hj2)
        have hnot_m1 : ¬ A₂ (q (m - 1)) := hqm1.symm ▸ ha_prev
        rcases four_cycle_to_sorted hm A₂ A₁ a k j (m - 1) (show 0 < k by omega) hkj_lt hjm1 (by omega)
          ha2 ((hA1_iff _).mpr hk_not2) hj2 ((hA1_iff _).mpr hnot_m1) with
          ⟨x, y, z, w, hxy, hyz, hzw, h⟩
        exact ⟨x, y, z, w, hxy, hyz, hzw, h.symm⟩


private lemma castAdj_not_cofacing {G₁ G₂ : BipGraph U W} (M : SphereBipMap G₁)
    (h : ∀ u w, G₁.adj u w ↔ G₂.adj u w) {u₀ : U} {w₀ : W}
    (hnc : ∀ d_u d_w : Dart G₁, M.faceOf d_u = M.faceOf d_w → d_u.head = Sum.inl u₀ → d_w.head = Sum.inr w₀ → False) :
    ∀ d_u d_w : Dart G₂, (SphereBipMap.castAdj M h).faceOf d_u = (SphereBipMap.castAdj M h).faceOf d_w →
      d_u.head = Sum.inl u₀ → d_w.head = Sum.inr w₀ → False := by
  have heq : G₁ = G₂ := by
    cases G₁ with | mk adj₁ d₁ =>
    cases G₂ with | mk adj₂ d₂ =>
    have h1 : adj₁ = adj₂ := funext fun u ↦ funext fun w ↦ propext (h u w)
    subst h1; congr 1; exact Subsingleton.elim _ _
  subst heq
  exact hnc

/-- **Subcase 3a of hbicW_caseB_not_cofacing (separable with ≤ 1 shared edge):** -/
theorem hbicW_caseB_not_cofacing_sep
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hnot_cof : ∀ d₁ d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      M'.faceOf d₁ = M'.faceOf d₀ →
      d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩ →
      d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ → False)
    (d₁ d₂ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd1_tail : d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd2_tail : d₂.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd12_ne : d₁ ≠ d₂)
    (hwk_u2 : G.adj u₂ (M'.σ.symm d₂).1.1.2.1)
    (hsplit_u2 : ∀ w (hw : w ≠ w₀), G.adj u₂ w →
      ∃ (ha : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ ⟨w, hw⟩),
        inCyclicArc M'.σ d₁ d₂ ⟨((⟨u₁, hdeg.1⟩, ⟨w, hw⟩), false), ha⟩)
    (hsplit_u1 : ∀ w (hw : w ≠ w₀), G.adj u₁ w → w ≠ (M'.σ.symm d₂).1.1.2.1 →
      ∃ (ha : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ ⟨w, hw⟩),
        inCyclicArc M'.σ d₂ d₁ ⟨((⟨u₁, hdeg.1⟩, ⟨w, hw⟩), false), ha⟩) :
    False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hu0_ne_u1 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu0_ne_u2 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  have hu1_ne_u2 : u₁ ≠ u₂ := hdeg.1
  let w_k : W := (M'.σ.symm d₂).1.1.2.1
  have hwk_ne_w0 : w_k ≠ w₀ := (M'.σ.symm d₂).1.1.2.2
  have hd12_orb : ∃ k : ℕ, (M'.σ^[k]) d₁ = d₂ := M'.σ_trans d₁ d₂ (hd1_tail.trans hd2_tail.symm)
  rcases exists_sphereBipMap_expandU hdeg M' d₁ d₂ hd1_tail hd2_tail hd12_ne with
    ⟨M_exp, f_emb, hlift, ⟨e1p, _, _⟩, ⟨e1m, he1m_head, he1m_face⟩, ⟨dk, hdk_head, hdk_face⟩, hw0_faces⟩
  let G_exp := expandU_graph hdeg M' d₁ d₂
  have hGexp_u0_face : ∀ d_u : Dart G_exp, d_u.head = Sum.inl u₀ →
      ∃ d : Dart H, d.head = Sum.inl v₀ ∧ M_exp.faceOf d_u = f_emb (M'.faceOf d) := by
    intro d_u hdu
    rcases d_u with ⟨⟨⟨u, w⟩, b⟩, hadj_du⟩
    cases b
    · simp [Dart.head] at hdu
    · simp only [Dart.head, ↓reduceIte, Sum.inl.injEq] at hdu
      subst u
      have hw_ne : w ≠ w₀ := by
        intro hw; subst hw
        simp only [G_exp, expandU_graph, ↓reduceDIte] at hadj_du
        exact hadj_du.elim hu0_ne_u1 hu0_ne_u2
      have hH_adj : H.adj v₀ ⟨w, hw_ne⟩ := by
        simpa [G_exp, expandU_graph, hw_ne, hu0_ne_u2, hu0_ne_u1, H, v₀] using hadj_du
      let d : Dart H := ⟨((v₀, ⟨w, hw_ne⟩), true), hH_adj⟩
      rcases hlift d with ⟨d', hd'_w, hd'_dir, hd'_u, hd'_face⟩
      have hd'_eq : d' = ⟨((u₀, w), true), hadj_du⟩ := by
        apply Subtype.ext; apply Prod.ext
        · apply Prod.ext
          · exact hd'_u (fun h ↦ hu0_ne_u1 (congrArg Subtype.val h))
          · exact hd'_w
        · exact hd'_dir
      exact ⟨d, rfl, hd'_eq ▸ hd'_face⟩
  have hGexp_not_cof : ∀ d_u d_w : Dart G_exp, M_exp.faceOf d_u = M_exp.faceOf d_w →
      d_u.head = Sum.inl u₀ → d_w.head = Sum.inr w₀ → False := by
    intro d_u d_w hfeq hdu hdw
    rcases hGexp_u0_face d_u hdu with ⟨d, hd_head, hdu_face⟩
    rcases hw0_faces d_w hdw with hw1 | hw2
    · exact hnot_cof d₁ d (f_emb.injective (hw1.symm.trans (hfeq.symm.trans hdu_face))) hd1_tail hd_head
    · exact hnot_cof d₂ d (f_emb.injective (hw2.symm.trans (hfeq.symm.trans hdu_face))) hd2_tail hd_head
  have hGexp_adj_iff : ∀ u w, (u = u₁ → w ≠ w_k) → (G_exp.adj u w ↔ (deleteEdge G u₀ w₀).adj u w) := by
    intro u w hnot_pair
    by_cases hw : w = w₀
    · subst hw
      simp only [G_exp, expandU_graph, ↓reduceDIte]
      exact (hdeg.2 u).symm
    · by_cases hu2 : u = u₂
      · rw [hu2]
        simp only [G_exp, expandU_graph, hw, ↓reduceDIte, ↓reduceIte, deleteEdge, hu0_ne_u2.symm, false_and, not_false_eq_true, and_true]
        constructor
        · rintro ⟨ha, harc⟩
          have hH : G.adj u₁ w ∨ G.adj u₂ w := by
            have h1 : (G.adj u₁ w ∧ (u₁ = u₀ → ¬w = w₀)) ∨ (G.adj u₂ w ∧ (u₂ = u₀ → ¬w = w₀)) := by
              simpa [H, bicontractW, v₁, deleteEdge] using ha
            exact h1.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
          rcases hH with h1 | h2
          · by_cases hwk : w = w_k
            · exact hwk ▸ hwk_u2
            · rcases hsplit_u1 w hw h1 hwk with ⟨ha', harc'⟩
              exfalso
              exact (cyclicArc_partition M'.σ hd12_ne hd12_orb ⟨((v₁, ⟨w, hw⟩), false), ha⟩
                (M'.σ_trans d₁ _ (hd1_tail.trans rfl))).2 ⟨harc, harc'⟩
          · exact h2
        · intro h2; exact hsplit_u2 w hw h2
      · by_cases hu1 : u = u₁
        · rw [hu1]
          have hwk : w ≠ w_k := hnot_pair hu1
          simp only [G_exp, expandU_graph, hw, hu1_ne_u2, ↓reduceDIte, ↓reduceIte, deleteEdge, hu0_ne_u1.symm, false_and, not_false_eq_true, and_true]
          constructor
          · rintro ⟨ha, hnotarc⟩
            have hH : G.adj u₁ w ∨ G.adj u₂ w := by
              have h1 : (G.adj u₁ w ∧ (u₁ = u₀ → ¬w = w₀)) ∨ (G.adj u₂ w ∧ (u₂ = u₀ → ¬w = w₀)) := by
                simpa [H, bicontractW, v₁, deleteEdge] using ha
              exact h1.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
            rcases hH with h1 | h2
            · exact h1
            · exact absurd (hsplit_u2 w hw h2) hnotarc
          · intro h1
            rcases hsplit_u1 w hw h1 hwk with ⟨ha', harc'⟩
            refine ⟨ha', fun ⟨ha, harc⟩ ↦ ?_⟩
            exact (cyclicArc_partition M'.σ hd12_ne hd12_orb ⟨((v₁, ⟨w, hw⟩), false), ha⟩
              (M'.σ_trans d₁ _ (hd1_tail.trans rfl))).2 ⟨harc, harc'⟩
        · simp only [G_exp, expandU_graph, hw, hu2, hu1, ↓reduceDIte, ↓reduceIte, H, bicontractW, deleteEdge]
  have hnotadj_exp_wk : ¬ G_exp.adj u₁ w_k := by
    simp only [G_exp, expandU_graph, hwk_ne_w0, hu1_ne_u2, ↓reduceDIte, ↓reduceIte, not_and, not_not]
    intro ha
    have hd_end2_eq : (⟨((v₁, ⟨w_k, hwk_ne_w0⟩), false), ha⟩ : Dart H) = M'.σ.symm d₂ := by
      have ht : (M'.σ.symm d₂).tail = Sum.inl v₁ := by rw [← M'.tail_σ (M'.σ.symm d₂), Equiv.apply_symm_apply]; exact hd2_tail
      rcases h : M'.σ.symm d₂ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
      rw [h] at ht; cases b'
      · simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at ht
        apply Subtype.ext; apply Prod.ext
        · apply Prod.ext
          · exact ht.symm
          · apply Subtype.ext; dsimp only [w_k]; rw [h]
        · rfl
      · simp [Dart.tail] at ht
    have hprev_in : inCyclicArc M'.σ d₁ d₂ (M'.σ.symm d₂) := by
      rcases hd12_orb with ⟨k, hk⟩
      have hex : ∃ n : ℕ, (M'.σ^[n]) d₁ = d₂ := ⟨k, hk⟩
      let n₀ := Nat.find hex
      have hn₀_eq : (M'.σ^[n₀]) d₁ = d₂ := Nat.find_spec hex
      have hn₀_pos : 0 < n₀ := by
        by_contra h0; have : n₀ = 0 := by omega
        rw [this, Function.iterate_zero, id_eq] at hn₀_eq; exact hd12_ne hn₀_eq
      refine ⟨n₀ - 1, ?_, fun j hj heq ↦ ?_⟩
      · apply M'.σ.injective; rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' M'.σ, Nat.succ_eq_add_one, show n₀ - 1 + 1 = n₀ by omega, hn₀_eq]
      · exact Nat.find_min hex (show j < n₀ by omega) heq
    exact ⟨ha, hd_end2_eq.symm ▸ hprev_in⟩
  by_cases h1k : G.adj u₁ w_k
  · let M1 := M_exp.addEdge_cofacing hnotadj_exp_wk e1m dk (he1m_face.trans hdk_face.symm) he1m_head hdk_head
    have hadj_M1 : ∀ u w, (addEdge G_exp u₁ w_k).adj u w ↔ (deleteEdge G u₀ w₀).adj u w := by
      intro u w
      by_cases hp : u = u₁ ∧ w = w_k
      · rcases hp with ⟨rfl, rfl⟩
        simp only [addEdge, and_self, or_true, true_iff, deleteEdge, hu0_ne_u1.symm, false_and, not_false_eq_true, and_true]
        exact h1k
      · simp only [addEdge, hp, or_false]
        exact hGexp_adj_iff u w (fun hu hw ↦ hp ⟨hu, hw⟩)
    let M_del : SphereBipMap (deleteEdge G u₀ w₀) := SphereBipMap.castAdj M1 hadj_M1
    have hnot_cof_M1 : ∀ d_u d_w : Dart (addEdge G_exp u₁ w_k),
        M1.faceOf d_u = M1.faceOf d_w → d_u.head = Sum.inl u₀ → d_w.head = Sum.inr w₀ → False := by
      intro d_u d_w hfeq hdu hdw
      have hdu_ne : d_u.1.1 ≠ (u₁, w_k) := fun h ↦ by
        rcases d_u with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b
        · simp [Dart.head] at hdu
        · simp only [Dart.head, ↓reduceIte, Sum.inl.injEq] at hdu
          exact hu0_ne_u1 (hdu.symm.trans (congrArg Prod.fst h))
      have hdw_ne : d_w.1.1 ≠ (u₁, w_k) := fun h ↦ by
        rcases d_w with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b
        · simp only [Dart.head, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hdw
          exact hwk_ne_w0 ((congrArg Prod.snd h).symm.trans hdw)
        · simp [Dart.head] at hdw
      have hdu_old : G_exp.adj d_u.1.1.1 d_u.1.1.2 := d_u.2.elim id (fun h ↦ absurd (Prod.ext h.1 h.2) hdu_ne)
      have hdw_old : G_exp.adj d_w.1.1.1 d_w.1.1.2 := d_w.2.elim id (fun h ↦ absurd (Prod.ext h.1 h.2) hdw_ne)
      let a : Dart G_exp := ⟨d_u.1, hdu_old⟩
      let b : Dart G_exp := ⟨d_w.1, hdw_old⟩
      have ha_ne : M_exp.faceOf a ≠ M_exp.faceOf e1m := by
        have hdu_a : a.head = Sum.inl u₀ := hdu
        intro heq
        rcases hGexp_u0_face a hdu_a with ⟨d, hd_head, ha_face⟩
        exact hnot_cof d₂ d (f_emb.injective (he1m_face.symm.trans (heq.symm.trans ha_face))) hd2_tail hd_head
      let emb : Dart G_exp → Dart (addEdge G_exp u₁ w_k) := fun d ↦ ⟨d.1, Or.inl d.2⟩
      have hstep : ∀ c : Dart G_exp, M_exp.faceOf c ≠ M_exp.faceOf e1m → M1.φ (emb c) = emb (M_exp.φ c) := by
        intro c hc
        have hcu : c ≠ e1m := fun h ↦ hc (h ▸ rfl)
        have hcw : c ≠ dk := fun h ↦ hc (h ▸ (he1m_face.trans hdk_face.symm).symm)
        have hrcu : Dart.rev c ≠ Dart.rev e1m := fun h ↦ hcu (Dart.rev.injective h)
        have hrcw : Dart.rev c ≠ Dart.rev dk := fun h ↦ hcw (Dart.rev.injective h)
        have hne_pair : (Dart.rev c).1.1 ≠ (u₁, w_k) := fun h ↦ by
          have h1 : (Dart.rev c).1.1.1 = u₁ := congrArg Prod.fst h
          have h2 : (Dart.rev c).1.1.2 = w_k := congrArg Prod.snd h
          exact hnotadj_exp_wk (h1 ▸ h2 ▸ (Dart.rev c).2)
        have hne_plus : emb (Dart.rev c) ≠ ⟨((u₁, w_k), false), Or.inr ⟨rfl, rfl⟩⟩ := fun h ↦
          hne_pair (congrArg (fun x : Dart (addEdge G_exp u₁ w_k) ↦ x.1.1) h)
        have hne_minus : emb (Dart.rev c) ≠ ⟨((u₁, w_k), true), Or.inr ⟨rfl, rfl⟩⟩ := fun h ↦
          hne_pair (congrArg (fun x : Dart (addEdge G_exp u₁ w_k) ↦ x.1.1) h)
        change M1.σ (Dart.rev (emb c)) = emb (M_exp.σ (Dart.rev c))
        have hrev : Dart.rev (emb c) = emb (Dart.rev c) := rfl
        rw [hrev]
        dsimp only [M1, SphereBipMap.addEdge_cofacing, Equiv.ofBijective_apply]
        simp only [emb, hne_plus, hne_minus, hne_pair, ↓reduceIte, ↓reduceDIte]
        rw [if_neg hrcu, if_neg hrcw]
      have hiter : ∀ k : ℕ, (M1.φ^[k]) (emb a) = emb ((M_exp.φ^[k]) a) := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          apply hstep
          have : M_exp.faceOf a = M_exp.faceOf ((M_exp.φ^[k]) a) := (M_exp.faceOf_eq_iff a _).mpr ⟨k, rfl⟩
          rwa [← this]
      rcases (M1.faceOf_eq_iff d_u d_w).mp hfeq with ⟨k, hk⟩
      have hkeq : (M1.φ^[k]) (emb a) = emb b := hk
      rw [hiter k] at hkeq
      have hMexp_eq : (M_exp.φ^[k]) a = b := Subtype.ext (congrArg (fun d : Dart (addEdge G_exp u₁ w_k) ↦ d.1) hkeq)
      exact hGexp_not_cof a b ((M_exp.faceOf_eq_iff a b).mpr ⟨k, hMexp_eq⟩) hdu hdw
    exact not_pfaffian_addEdge_not_cofacing_of_isBrace (by omega) hpf hadj hGbr M_del
      (castAdj_not_cofacing M1 hadj_M1 hnot_cof_M1)
  · have hadj_exp : ∀ u w, G_exp.adj u w ↔ (deleteEdge G u₀ w₀).adj u w := by
      intro u w
      by_cases hp : u = u₁ ∧ w = w_k
      · rcases hp with ⟨rfl, rfl⟩; simp [hnotadj_exp_wk, deleteEdge, h1k]
      · exact hGexp_adj_iff u w (fun hu hw ↦ hp ⟨hu, hw⟩)
    let M_del : SphereBipMap (deleteEdge G u₀ w₀) := SphereBipMap.castAdj M_exp hadj_exp
    exact not_pfaffian_addEdge_not_cofacing_of_isBrace (by omega) hpf hadj hGbr M_del
      (castAdj_not_cofacing M_exp hadj_exp hGexp_not_cof)


/-- Helper: follow an injective partial function f : V → Option (V ⊕ Unit) from an in-degree-0 start s
until hitting either `none` or `some (Sum.inr ())`. -/
private lemma trace_inj_partial {V : Type} [Fintype V] [DecidableEq V]
    (f : V → Option (V ⊕ Unit))
    (hf_inj : ∀ u₁ u₂ y, f u₁ = some y → f u₂ = some y → u₁ = u₂)
    (s : V) (hs_in0 : ∀ u, f u ≠ some (Sum.inl s)) :
    ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ (∀ h : L ≠ [], L.head h = s) ∧
      (∀ i (hi : i + 1 < L.length), f L[i] = some (Sum.inl L[i + 1])) ∧
      (∀ h : L ≠ [], f (L.getLast h) = none ∨ f (L.getLast h) = some (Sum.inr ())) := by
  -- Build maximal nodup chain starting at s by strong induction on Fintype.card V - L.length
  suffices h : ∀ (k : ℕ) (L : List V), Fintype.card V - L.length ≤ k →
      L ≠ [] → L.Nodup → (∀ h : L ≠ [], L.head h = s) →
      (∀ i (hi : i + 1 < L.length), f L[i] = some (Sum.inl L[i + 1])) →
      ∃ L' : List V, L' ≠ [] ∧ L'.Nodup ∧ (∀ h : L' ≠ [], L'.head h = s) ∧
        (∀ i (hi : i + 1 < L'.length), f L'[i] = some (Sum.inl L'[i + 1])) ∧
        (∀ h : L' ≠ [], f (L'.getLast h) = none ∨ f (L'.getLast h) = some (Sum.inr ())) by
    exact h (Fintype.card V) [s] (by omega) (by simp) (List.nodup_singleton s) (fun _ ↦ rfl) (fun i hi ↦ by simp at hi)
  intro k; induction k with
  | zero =>
    intro L hk hne hnd hhd hed
    have hcard : L.length = Fintype.card V := by
      have hle : L.length ≤ Fintype.card V := by simpa using hnd.length_le_card
      omega
    refine ⟨L, hne, hnd, hhd, hed, fun h ↦ ?_⟩
    cases hfl : f (L.getLast h) with
    | none => exact Or.inl rfl
    | some y =>
      cases y with
      | inr u => cases u; exact Or.inr rfl
      | inl w =>
        exfalso
        have hw_mem : w ∈ L := by
          have : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hcard])
          exact List.mem_toFinset.mp (this ▸ Finset.mem_univ w)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw_mem
        cases idx with
        | zero =>
          have h0 : L[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero hne]; exact hhd hne
          exact hs_in0 (L.getLast h) (h0 ▸ hfl)
        | succ j =>
          have heq : L.getLast h = L[j]'(by omega) := hf_inj _ _ _ hfl (hed j hidx)
          rw [List.getLast_eq_getElem] at heq
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  | succ k ih =>
    intro L hk hne hnd hhd hed
    cases hfl : f (L.getLast hne) with
    | none => exact ⟨L, hne, hnd, hhd, hed, fun _ ↦ Or.inl hfl⟩
    | some y =>
      cases y with
      | inr u => cases u; exact ⟨L, hne, hnd, hhd, hed, fun _ ↦ Or.inr hfl⟩
      | inl w =>
        have hw_not : w ∉ L := by
          intro hw
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
          cases idx with
          | zero =>
            have h0 : L[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero hne]; exact hhd hne
            exact hs_in0 (L.getLast hne) (h0 ▸ hfl)
          | succ j =>
            have heq : L.getLast hne = L[j]'(by omega) := hf_inj _ _ _ hfl (hed j hidx)
            rw [List.getLast_eq_getElem] at heq
            have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        apply ih (L ++ [w]) (by simp; omega) (by simp)
          (List.nodup_append.mpr ⟨hnd, List.nodup_singleton w, fun a ha b hb heq ↦ hw_not (by rw [heq, List.mem_singleton.mp hb] at ha; exact ha)⟩)
          (fun h ↦ by rw [List.head_append_of_ne_nil hne]; exact hhd hne)
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hed i hlt
        · have hi_eq : i = L.length - 1 := by omega
          have hLpos : 0 < L.length := List.length_pos_of_ne_nil hne
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [show i + 1 - L.length = 0 by omega, List.getElem_singleton]
          have hlast : L[i]'(by omega) = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
          rw [hlast]; exact hfl

/-- Helper: two chains of an injective partial function starting at distinct in-degree-0 vertices are disjoint. -/
private lemma trace_inj_disjoint {V : Type} [DecidableEq V]
    (f : V → Option (V ⊕ Unit))
    (hf_inj : ∀ u₁ u₂ y, f u₁ = some y → f u₂ = some y → u₁ = u₂)
    (s₁ s₂ : V) (hs12 : s₁ ≠ s₂)
    (hs1_in0 : ∀ u, f u ≠ some (Sum.inl s₁)) (hs2_in0 : ∀ u, f u ≠ some (Sum.inl s₂))
    (L₁ L₂ : List V) (hne1 : L₁ ≠ []) (hne2 : L₂ ≠ [])
    (hhd1 : L₁.head hne1 = s₁) (hhd2 : L₂.head hne2 = s₂)
    (hed1 : ∀ i (hi : i + 1 < L₁.length), f L₁[i] = some (Sum.inl L₁[i + 1]))
    (hed2 : ∀ i (hi : i + 1 < L₂.length), f L₂[i] = some (Sum.inl L₂[i + 1])) :
    ∀ v ∈ L₁, v ∉ L₂ := by
  intro v hv1 hv2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv1
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hv2
  -- Induct on i + j
  suffices h : ∀ n i j (hi : i < L₁.length) (hj : j < L₂.length), i + j ≤ n → L₁[i] ≠ L₂[j] from
    h (i + j) i j hi hj (le_refl _) heq.symm
  intro n; induction n with
  | zero =>
    intro i j hi hj hle heq'
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rw [← List.head_eq_getElem_zero hne1, hhd1, ← List.head_eq_getElem_zero hne2, hhd2] at heq'
    exact hs12 heq'
  | succ n ih =>
    intro i j hi hj hle heq'
    cases i with
    | zero =>
      cases j with
      | zero =>
        rw [← List.head_eq_getElem_zero hne1, hhd1, ← List.head_eq_getElem_zero hne2, hhd2] at heq'
        exact hs12 heq'
      | succ j' =>
        have h1 : L₁[0]'hi = s₁ := by rw [← List.head_eq_getElem_zero hne1, hhd1]
        exact hs1_in0 L₂[j'] (by rw [← h1, heq']; exact hed2 j' hj)
    | succ i' =>
      cases j with
      | zero =>
        have h2 : L₂[0]'hj = s₂ := by rw [← List.head_eq_getElem_zero hne2, hhd2]
        exact hs2_in0 L₁[i'] (by rw [← h2, ← heq']; exact hed1 i' hi)
      | succ j' =>
        exact ih i' j' (by omega) (by omega) (by omega) (hf_inj _ _ _ (hed1 i' hi) (heq'.symm ▸ hed2 j' hj))

/-- **2-path Menger for directed graphs (used for O1: two shared neighbors):** -/
theorem exists_two_disjoint_dpaths_or_cut {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E]
    (Src T_a T_b : V → Prop) [DecidablePred Src] [DecidablePred T_a] [DecidablePred T_b] :
    (∃ (Pa Pb : List V),
      Pa ≠ [] ∧ Pa.Nodup ∧ (∀ h : Pa ≠ [], Src (Pa.head h)) ∧ (∀ h : Pa ≠ [], T_a (Pa.getLast h)) ∧
      (∀ i (hi : i + 1 < Pa.length), E Pa[i] Pa[i + 1]) ∧
      Pb ≠ [] ∧ Pb.Nodup ∧ (∀ h : Pb ≠ [], Src (Pb.head h)) ∧ (∀ h : Pb ≠ [], T_b (Pb.getLast h)) ∧
      (∀ i (hi : i + 1 < Pb.length), E Pb[i] Pb[i + 1]) ∧
      (∀ v ∈ Pa, v ∉ Pb)) ∨
    (∃ S : Finset V, (∀ v, Src v → v ∈ S) ∧ (∀ u ∈ S, ∀ v, E u v → v ∈ S) ∧ (∀ v ∈ S, ¬ T_a v)) ∨
    (∃ S : Finset V, (∀ v, Src v → v ∈ S) ∧ (∀ u ∈ S, ∀ v, E u v → v ∈ S) ∧ (∀ v ∈ S, ¬ T_b v)) ∨
    (∃ (z : V) (S : Finset V), z ∉ S ∧ (∀ v, Src v → v ≠ z → v ∈ S) ∧
      (∀ u ∈ S, ∀ v, E u v → v ∈ S ∨ v = z) ∧ (∀ v ∈ S, ¬ T_a v ∧ ¬ T_b v)) := by
  classical
  let Reach : V → Prop := fun v ↦ ∃ (L : List V),
    L ≠ [] ∧ L.Nodup ∧ (∀ h : L ≠ [], Src (L.head h)) ∧ (∀ h : L ≠ [], L.getLast h = v) ∧
    (∀ i (hi : i + 1 < L.length), E L[i] L[i + 1])
  have hReach_src : ∀ v, Src v → Reach v := fun v hv ↦
    ⟨[v], by simp, List.nodup_singleton v, fun _ ↦ hv, fun _ ↦ rfl, fun i hi ↦ by simp at hi⟩
  have hReach_step : ∀ u v, Reach u → E u v → Reach v := by
    intro u v ⟨L, hne, hnd, hhd, hlt, hed⟩ huv
    by_cases hv : v ∈ L
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      let L' := L.take (idx + 1)
      have hlen : L'.length = idx + 1 := List.length_take_of_le (by omega)
      refine ⟨L', by intro h; rw [h] at hlen; simp at hlen, hnd.sublist (List.take_sublist _ _),
        fun h ↦ by
          have : L'.head h = L.head hne := by
            rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [L']
          rw [this]; exact hhd hne,
        fun h ↦ by rw [List.getLast_eq_getElem]; simp [L', hlen],
        fun i hi ↦ by rw [hlen] at hi; simpa [L', List.getElem_take] using hed i (by omega)⟩
    · refine ⟨L ++ [v], by simp,
        List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun x hx y hy heq ↦ hv (by rw [heq, List.mem_singleton.mp hy] at hx; exact hx)⟩,
        fun h ↦ by rw [List.head_append_of_ne_nil hne]; exact hhd hne,
        fun h ↦ by simp,
        fun i hi ↦ by
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt' : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']; exact hed i hlt'
          · have hi_eq : i = L.length - 1 := by omega
            have hLpos : 0 < L.length := List.length_pos_of_ne_nil hne
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [show i + 1 - L.length = 0 by omega, List.getElem_singleton]
            have hlast : L[i]'(by omega) = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
            rw [hlast, hlt hne]; exact huv⟩
  by_cases hRa : ∃ v, Reach v ∧ T_a v
  · have hex_len : ∃ n, ∃ (P : List V), P.length = n ∧ P ≠ [] ∧ P.Nodup ∧
        (∀ h : P ≠ [], Src (P.head h)) ∧ (∀ h : P ≠ [], T_a (P.getLast h)) ∧
        (∀ i (hi : i + 1 < P.length), E P[i] P[i + 1]) := by
      rcases hRa with ⟨v, ⟨L, hne, hnd, hhd, hlt, hed⟩, hva⟩
      exact ⟨L.length, L, rfl, hne, hnd, hhd, fun h ↦ (hlt h) ▸ hva, hed⟩
    rcases Nat.find_spec hex_len with ⟨P, hPlen, hPne, hPnd, hPhd, hPlast, hPed⟩
    have hPmin : ∀ (L : List V), L ≠ [] → L.Nodup → (∀ h : L ≠ [], Src (L.head h)) →
        (∀ h : L ≠ [], T_a (L.getLast h)) → (∀ i (hi : i + 1 < L.length), E L[i] L[i + 1]) →
        P.length ≤ L.length := fun L hne hnd hhd hlt hed ↦
      hPlen ▸ Nat.find_min' hex_len ⟨L, rfl, hne, hnd, hhd, hlt, hed⟩
    have hP_pos : 0 < P.length := List.length_pos_of_ne_nil hPne
    have hP_no_src : ∀ j (hj : j < P.length), 0 < j → ¬ Src P[j] := by
      intro j hj hj0 hsrc
      let L := P.drop j
      have hLlen : L.length = P.length - j := List.length_drop
      have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
      have hle := hPmin L hLne (hPnd.sublist (List.drop_sublist _ _))
        (fun h ↦ by rw [List.head_eq_getElem_zero]; simpa [L] using hsrc)
        (fun h ↦ by
          rw [List.getLast_eq_getElem]
          have : L[L.length - 1]'(by omega) = P.getLast hPne := by
            rw [List.getLast_eq_getElem]; simp [L, hLlen, show j + (P.length - j - 1) = P.length - 1 by omega]
          rw [this]; exact hPlast hPne)
        (fun i hi ↦ by rw [hLlen] at hi; simpa [L, show j + (i + 1) = j + i + 1 by omega] using hPed (j + i) (by omega))
      omega
    have hP_no_Ta : ∀ j (hj : j + 1 < P.length), ¬ T_a P[j] := by
      intro j hj hta
      let L := P.take (j + 1)
      have hLlen : L.length = j + 1 := List.length_take_of_le (by omega)
      have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen
      have hle := hPmin L hLne (hPnd.sublist (List.take_sublist _ _))
        (fun h ↦ by
          have : L.head h = P.head hPne := by rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [L]
          rw [this]; exact hPhd hPne)
        (fun h ↦ by rw [List.getLast_eq_getElem]; simpa [L, hLlen] using hta)
        (fun i hi ↦ by rw [hLlen] at hi; simpa [L] using hPed i (by omega))
      omega
    let idxOf : V → Option (Fin P.length) := fun v ↦
      if h : ∃ i : Fin P.length, P[i.val] = v then some h.choose else none
    have hidx_some : ∀ v i, idxOf v = some i → P[i.val] = v := fun v i h ↦ by
      dsimp only [idxOf] at h; split_ifs at h with hex
      exact (Option.some.inj h) ▸ hex.choose_spec
    have hidx_of_get : ∀ i : Fin P.length, idxOf P[i.val] = some i := fun i ↦ by
      dsimp only [idxOf]; rw [dif_pos ⟨i, rfl⟩]
      congr 1; apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hPnd).mp (Exists.choose_spec (⟨i, rfl⟩ : ∃ j : Fin P.length, P[j.val] = P[i.val]))
    have hidx_none : ∀ v, idxOf v = none ↔ v ∉ P := fun v ↦ by
      dsimp only [idxOf]; split_ifs with hex
      · simp only [reduceCtorEq, false_iff, not_not]
        rcases hex with ⟨i, rfl⟩; exact List.getElem_mem i.isLt
      · simp only [true_iff]; intro hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        exact hex ⟨⟨i, hi⟩, rfl⟩
    -- Injective map nodeOf : V → V ⊕ Unit with range (V ⊕ Unit) \ {Sum.inl P[0]}
    let nodeOf : V → V ⊕ Unit := fun v ↦
      match idxOf v with
      | none => Sum.inl v
      | some i => if h : i.val + 1 < P.length then Sum.inl P[i.val + 1] else Sum.inr ()
    have hnodeOf_inj : Function.Injective nodeOf := by
      intro u₁ u₂ h
      dsimp only [nodeOf] at h
      cases h1 : idxOf u₁ <;> cases h2 : idxOf u₂ <;> rw [h1, h2] at h; dsimp only at h
      · exact Sum.inl.inj h
      · rename_i i₂; dsimp only at h; split_ifs at h with hlt
        exfalso; exact (hidx_none u₁).mp h1 ((Sum.inl.inj h) ▸ List.getElem_mem hlt)
      · rename_i i₁; dsimp only at h; split_ifs at h with hlt
        exfalso; exact (hidx_none u₂).mp h2 ((Sum.inl.inj h).symm ▸ List.getElem_mem hlt)
      · rename_i i₁ i₂; dsimp only at h; split_ifs at h with hlt1 hlt2
        · have heq := (List.Nodup.getElem_inj_iff hPnd).mp (Sum.inl.inj h)
          have hi : i₁ = i₂ := Fin.ext (by omega)
          rw [← hidx_some u₁ i₁ h1, ← hidx_some u₂ i₂ h2, hi]
        · have hi : i₁ = i₂ := Fin.ext (by omega)
          rw [← hidx_some u₁ i₁ h1, ← hidx_some u₂ i₂ h2, hi]
    have hnodeOf_ne_P0 : ∀ v, nodeOf v ≠ Sum.inl P[0] := by
      intro v h; dsimp only [nodeOf] at h
      cases h1 : idxOf v <;> rw [h1] at h; dsimp only at h
      · exact (hidx_none v).mp h1 ((Sum.inl.inj h) ▸ List.getElem_mem hP_pos)
      · rename_i i; dsimp only at h; split_ifs at h with hlt
        have := (List.Nodup.getElem_inj_iff hPnd).mp (Sum.inl.inj h); omega
    have hnodeOf_surj : ∀ x : V ⊕ Unit, x ≠ Sum.inl P[0] → ∃ v : V, nodeOf v = x := by
      intro x hx
      cases x with
      | inr u =>
        cases u
        refine ⟨P[P.length - 1], ?_⟩
        dsimp only [nodeOf]; rw [hidx_of_get ⟨P.length - 1, by omega⟩]; dsimp only
        rw [dif_neg (by omega)]
      | inl w =>
        cases hw : idxOf w with
        | none => refine ⟨w, ?_⟩; dsimp only [nodeOf]; rw [hw]
        | some i =>
          have hi0 : 0 < i.val := by
            by_contra h0; have hi_eq : i.val = 0 := by omega
            apply hx; rw [← hidx_some w i hw]; congr 1; exact congrArg (fun k : Fin P.length ↦ P[k.val]) (Fin.ext hi_eq : i = ⟨0, hP_pos⟩)
          refine ⟨P[i.val - 1]'(by omega), ?_⟩
          dsimp only [nodeOf]; rw [hidx_of_get ⟨i.val - 1, by omega⟩]; dsimp only
          have hlt : i.val - 1 + 1 < P.length := by omega
          rw [dif_pos hlt]; congr 1
          have heq : P[i.val - 1 + 1]'(hlt) = P[i.val] := by congr 1; omega
          rw [heq, hidx_some w i hw]
    let ResE : (V ⊕ Unit) → (V ⊕ Unit) → Prop := fun x y ↦
      match x with
      | Sum.inl v =>
        match idxOf v with
        | none => (match y with | Sum.inl w => E v w | Sum.inr () => T_a v)
        | some i =>
          if hi : 0 < i.val then
            let u := P[i.val - 1]'(by omega)
            y = Sum.inl u ∨ (match y with | Sum.inl w => E u w | Sum.inr () => T_a u)
          else False
      | Sum.inr () =>
        let u := P[P.length - 1]'(by omega)
        y = Sum.inl u ∨ (match y with | Sum.inl w => E u w | Sum.inr () => T_a u)
    let ResSrc : (V ⊕ Unit) → Prop := fun x ↦
      match x with | Sum.inl v => v ∉ P ∧ Src v | Sum.inr () => False
    let ResTgt : (V ⊕ Unit) → Prop := fun x ↦
      match x with
      | Sum.inl v =>
        match idxOf v with
        | none => T_b v
        | some i => if hi : 0 < i.val then T_b (P[i.val - 1]'(by omega)) else False
      | Sum.inr () => T_b (P[P.length - 1]'(by omega))
    have hResE_of_nodeOf : ∀ v y, ResE (nodeOf v) y ↔
        (v ∈ P ∧ y = Sum.inl v) ∨ (match y with | Sum.inl w => E v w | Sum.inr () => T_a v) := by
      intro v y; dsimp only [nodeOf]
      cases hv : idxOf v with
      | none =>
        have hvnot : v ∉ P := (hidx_none v).mp hv
        simp [ResE, hv, hvnot]
      | some i =>
        have hvP : v ∈ P := (hidx_some v i hv) ▸ List.getElem_mem i.isLt
        dsimp only; split_ifs with hlt
        · dsimp only [ResE]; rw [hidx_of_get ⟨i.val + 1, hlt⟩]
          simp only [Nat.add_pos_right, Nat.zero_lt_one, ↓reduceDIte, Nat.add_sub_cancel, hidx_some v i hv, hvP, true_and]
        · dsimp only [ResE]
          have hieq : i.val = P.length - 1 := by omega
          have hv_eq : P[P.length - 1] = v := by
            have h1 : P[P.length - 1]'(by omega) = P[i.val] := congrArg (fun k : Fin P.length ↦ P[k.val]) (Fin.ext hieq.symm : (⟨P.length - 1, by omega⟩ : Fin P.length) = i)
            rw [h1, hidx_some v i hv]
          simp [hv_eq, hvP]
    have hResTgt_of_nodeOf : ∀ v, ResTgt (nodeOf v) ↔ T_b v := by
      intro v; dsimp only [nodeOf]
      cases hv : idxOf v with
      | none => simp [ResTgt, hv]
      | some i =>
        dsimp only; split_ifs with hlt
        · dsimp only [ResTgt]; rw [hidx_of_get ⟨i.val + 1, hlt⟩]
          simp [hidx_some v i hv]
        · dsimp only [ResTgt]
          have hieq : i.val = P.length - 1 := by omega
          have hv_eq : P[P.length - 1] = v := by
            have h1 : P[P.length - 1]'(by omega) = P[i.val] := congrArg (fun k : Fin P.length ↦ P[k.val]) (Fin.ext hieq.symm : (⟨P.length - 1, by omega⟩ : Fin P.length) = i)
            rw [h1, hidx_some v i hv]
          rw [hv_eq]
    let ResReach : (V ⊕ Unit) → Prop := fun x ↦ ∃ (R : List (V ⊕ Unit)),
      R ≠ [] ∧ R.Nodup ∧ (∀ h : R ≠ [], ResSrc (R.head h)) ∧ (∀ h : R ≠ [], R.getLast h = x) ∧
      (∀ i (hi : i + 1 < R.length), ResE R[i] R[i + 1])
    have hRes_src : ∀ v, v ∉ P → Src v → ResReach (Sum.inl v) := fun v hvp hv ↦
      ⟨[Sum.inl v], by simp, List.nodup_singleton _, fun _ ↦ ⟨hvp, hv⟩, fun _ ↦ rfl, fun i hi ↦ by simp at hi⟩
    have hRes_step : ∀ x y, ResReach x → ResE x y → ResReach y := by
      intro x y ⟨R, hne, hnd, hhd, hlt, hed⟩ hxy
      by_cases hy : y ∈ R
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
        let R' := R.take (idx + 1)
        have hlen : R'.length = idx + 1 := List.length_take_of_le (by omega)
        refine ⟨R', by intro h; rw [h] at hlen; simp at hlen, hnd.sublist (List.take_sublist _ _),
          fun h ↦ by
            have : R'.head h = R.head hne := by
              rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [R']
            rw [this]; exact hhd hne,
          fun h ↦ by rw [List.getLast_eq_getElem]; simp [R', hlen],
          fun i hi ↦ by rw [hlen] at hi; simpa [R', List.getElem_take] using hed i (by omega)⟩
      · refine ⟨R ++ [y], by simp,
          List.nodup_append.mpr ⟨hnd, List.nodup_singleton y, fun a ha b hb heq ↦ hy (by rw [heq, List.mem_singleton.mp hb] at ha; exact ha)⟩,
          fun h ↦ by rw [List.head_append_of_ne_nil hne]; exact hhd hne,
          fun h ↦ by simp,
          fun i hi ↦ by
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt' : i + 1 < R.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']; exact hed i hlt'
            · have hi_eq : i = R.length - 1 := by omega
              have hRpos : 0 < R.length := List.length_pos_of_ne_nil hne
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simp only [show i + 1 - R.length = 0 by omega, List.getElem_singleton]
              have hlast : R[i]'(by omega) = R.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
              rw [hlast, hlt hne]; exact hxy⟩
    by_cases hAug : ∃ x, ResReach x ∧ ResTgt x
    · left
      rcases hAug with ⟨x_end, ⟨R, hRne, hRnd, hRhd, hRlast_eq, hRed⟩, hx_tgt⟩
      have hRlast : ResTgt (R.getLast hRne) := (hRlast_eq hRne) ▸ hx_tgt
      have hR_pos : 0 < R.length := List.length_pos_of_ne_nil hRne
      have hP0_not_R : Sum.inl P[0] ∉ R := by
        intro hmem
        obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem
        by_cases htl : t + 1 < R.length
        · have he := hRed t htl
          rw [hteq] at he; dsimp only [ResE] at he; rw [hidx_of_get ⟨0, hP_pos⟩] at he; simp at he
        · have ht_eq : t = R.length - 1 := by omega
          have hlast_eq : R.getLast hRne = Sum.inl P[0] := by rw [List.getLast_eq_getElem]; exact ht_eq ▸ hteq
          rw [hlast_eq] at hRlast; dsimp only [ResTgt] at hRlast; rw [hidx_of_get ⟨0, hP_pos⟩] at hRlast; simp at hRlast
      -- Extract r₀ from R.head hRne
      have hR0 : ∃ r₀ : V, R[0] = Sum.inl r₀ ∧ r₀ ∉ P ∧ Src r₀ := by
        have hh := hRhd hRne; rw [List.head_eq_getElem_zero] at hh
        cases h0 : R[0] with
        | inl r₀ => rw [h0] at hh; exact ⟨r₀, rfl, hh⟩
        | inr u => rw [h0] at hh; exact False.elim hh
      rcases hR0 with ⟨r₀, hR0_eq, hr0_notP, hr0_src⟩
      -- Extract t_b with nodeOf t_b = R.getLast hRne
      obtain ⟨t_b, htb_node⟩ := hnodeOf_surj (R.getLast hRne) (fun h ↦ hP0_not_R (h ▸ List.getLast_mem hRne))
      have htb_Tb : T_b t_b := (hResTgt_of_nodeOf t_b).mp (htb_node ▸ hRlast)
      -- Define F_next : V → Option (V ⊕ Unit)
      let idxR : (V ⊕ Unit) → Option (Fin R.length) := fun x ↦
        if h : ∃ t : Fin R.length, R[t.val] = x then some h.choose else none
      have hidxR_some : ∀ x t, idxR x = some t → R[t.val] = x := fun x t h ↦ by
        dsimp only [idxR] at h; split_ifs at h with hex
        exact (Option.some.inj h) ▸ hex.choose_spec
      have hidxR_get : ∀ t : Fin R.length, idxR R[t.val] = some t := fun t ↦ by
        dsimp only [idxR]; rw [dif_pos ⟨t, rfl⟩]; congr 1; apply Fin.ext
        exact (List.Nodup.getElem_inj_iff hRnd).mp (Exists.choose_spec (⟨t, rfl⟩ : ∃ s : Fin R.length, R[s.val] = R[t.val]))
      have hidxR_none : ∀ x, idxR x = none ↔ x ∉ R := fun x ↦ by
        dsimp only [idxR]; split_ifs with hex
        · simp only [reduceCtorEq, false_iff, not_not]; rcases hex with ⟨t, rfl⟩; exact List.getElem_mem t.isLt
        · simp only [true_iff]; intro hx; obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx; exact hex ⟨⟨t, ht⟩, rfl⟩
      let F_next : V → Option (V ⊕ Unit) := fun v ↦
        match idxR (nodeOf v) with
        | none => if v ∈ P then some (nodeOf v) else none
        | some t =>
          if ht : t.val + 1 < R.length then
            if R[t.val + 1] = Sum.inl v then none else some R[t.val + 1]
          else none
      have hF_valid : ∀ v y, F_next v = some y → (match y with | Sum.inl w => E v w | Sum.inr () => T_a v) := by
        intro v y hfy; dsimp only [F_next] at hfy
        cases hr : idxR (nodeOf v) with
        | none =>
          rw [hr] at hfy; dsimp only at hfy; split_ifs at hfy with hvP
          · have hy : nodeOf v = y := Option.some.inj hfy
            subst hy; dsimp only [nodeOf]
            cases hv : idxOf v with
            | none => exact absurd hvP ((hidx_none v).mp hv)
            | some i =>
              dsimp only; split_ifs with hlt
              · rw [← hidx_some v i hv]; exact hPed i.val hlt
              · have hieq : i.val = P.length - 1 := by omega
                have hv_last : v = P.getLast hPne := by
                  rw [List.getLast_eq_getElem, ← hidx_some v i hv]
                  exact congrArg (fun k : Fin P.length ↦ P[k.val]) (Fin.ext hieq : i = ⟨P.length - 1, by omega⟩)
                exact hv_last ▸ hPlast hPne
        | some t =>
          rw [hr] at hfy; dsimp only at hfy
          by_cases ht : t.val + 1 < R.length
          · rw [dif_pos ht] at hfy
            by_cases hback : R[t.val + 1] = Sum.inl v
            · rw [if_pos hback] at hfy; exact nomatch hfy
            · rw [if_neg hback] at hfy
              have hy : R[t.val + 1] = y := Option.some.inj hfy
              have hed := hRed t.val ht
              rw [hidxR_some _ t hr, hy, hResE_of_nodeOf] at hed
              exact hed.elim (fun h ↦ absurd (hy.trans h.2) hback) id
          · rw [dif_neg ht] at hfy; exact nomatch hfy
      have hF_some : ∀ u y, F_next u = some y →
          (idxR (nodeOf u) = none ∧ u ∈ P ∧ nodeOf u = y) ∨
          (∃ t : Fin R.length, idxR (nodeOf u) = some t ∧ ∃ ht : t.val + 1 < R.length, R[t.val + 1] ≠ Sum.inl u ∧ R[t.val + 1] = y) := by
        intro u y h; dsimp only [F_next] at h
        cases hr : idxR (nodeOf u) with
        | none =>
          rw [hr] at h; dsimp only at h
          by_cases huP : u ∈ P
          · rw [if_pos huP] at h; exact Or.inl ⟨rfl, huP, Option.some.inj h⟩
          · rw [if_neg huP] at h; exact nomatch h
        | some t =>
          rw [hr] at h; dsimp only at h
          by_cases ht : t.val + 1 < R.length
          · rw [dif_pos ht] at h
            by_cases hback : R[t.val + 1] = Sum.inl u
            · rw [if_pos hback] at h; exact nomatch h
            · rw [if_neg hback] at h; exact Or.inr ⟨t, rfl, ht, hback, Option.some.inj h⟩
          · rw [dif_neg ht] at h; exact nomatch h
      have hF_inj : ∀ u₁ u₂ y, F_next u₁ = some y → F_next u₂ = some y → u₁ = u₂ := by
        intro u₁ u₂ y h1 h2
        rcases hF_some u₁ y h1 with ⟨hr1, _, hy1⟩ | ⟨t₁, hr1, ht1, _, hy1⟩ <;>
        rcases hF_some u₂ y h2 with ⟨hr2, _, hy2⟩ | ⟨t₂, hr2, ht2, _, hy2⟩
        · exact hnodeOf_inj (hy1.trans hy2.symm)
        · exfalso; exact (hidxR_none _).mp hr1 (by rw [hy1, ← hy2]; exact List.getElem_mem ht2)
        · exfalso; exact (hidxR_none _).mp hr2 (by rw [hy2, ← hy1]; exact List.getElem_mem ht1)
        · have hy : R[t₁.val + 1] = R[t₂.val + 1] := hy1.trans hy2.symm
          have ht : t₁ = t₂ := Fin.ext (by have := (List.Nodup.getElem_inj_iff hRnd).mp hy; omega)
          exact hnodeOf_inj ((hidxR_some _ t₁ hr1).symm.trans (ht ▸ hidxR_some _ t₂ hr2))
      have hs1_in0 : ∀ u, F_next u ≠ some (Sum.inl P[0]) := by
        intro u h
        rcases hF_some u (Sum.inl P[0]) h with ⟨_, _, hy⟩ | ⟨t, _, ht, _, hy⟩
        · exact hnodeOf_ne_P0 u hy
        · exact hP0_not_R (hy ▸ List.getElem_mem ht)
      have hs2_in0 : ∀ u, F_next u ≠ some (Sum.inl r₀) := by
        intro u h
        rcases hF_some u (Sum.inl r₀) h with ⟨hr, _, hy⟩ | ⟨t, _, ht, _, hy⟩
        · exact (hidxR_none _).mp hr (hy.symm ▸ hR0_eq ▸ List.getElem_mem hR_pos)
        · have heq : R[t.val + 1] = R[0] := hy.trans hR0_eq.symm
          have := (List.Nodup.getElem_inj_iff hRnd).mp heq; omega
      have hnone_is_tb : ∀ v, F_next v = none → (v = P[0] ∨ v = r₀ ∨ ∃ u, F_next u = some (Sum.inl v)) → v = t_b := by
        intro v hfv hreach; dsimp only [F_next] at hfv
        cases hr : idxR (nodeOf v) with
        | none =>
          rw [hr] at hfv; dsimp only at hfv; split_ifs at hfv with hvP
          · rcases hreach with rfl | rfl | ⟨u, hfu⟩
            · exact absurd (List.getElem_mem hP_pos) hvP
            · exfalso
              have hnr : nodeOf v = Sum.inl v := by dsimp only [nodeOf]; rw [(hidx_none v).mpr hr0_notP]
              exact (hidxR_none _).mp hr (hnr.symm ▸ hR0_eq ▸ List.getElem_mem hR_pos)
            · exfalso
              have hnv : nodeOf v = Sum.inl v := by dsimp only [nodeOf]; rw [(hidx_none v).mpr hvP]
              rcases hF_some u (Sum.inl v) hfu with ⟨_, huP, hy⟩ | ⟨t, _, ht, _, hy⟩
              · exact hvP ((hnodeOf_inj (hy.trans hnv.symm)) ▸ huP)
              · exact (hidxR_none _).mp hr (by rw [hnv, ← hy]; exact List.getElem_mem ht)
        | some t =>
          rw [hr] at hfv; dsimp only at hfv
          by_cases ht : t.val + 1 < R.length
          · rw [dif_pos ht] at hfv
            by_cases hback : R[t.val + 1] = Sum.inl v
            · exfalso
              rcases hreach with rfl | rfl | ⟨u, hfu⟩
              · exact hP0_not_R (hback ▸ List.getElem_mem ht)
              · have := (List.Nodup.getElem_inj_iff hRnd).mp (hback.trans hR0_eq.symm); omega
              · rcases hF_some u (Sum.inl v) hfu with ⟨hru, _, hy⟩ | ⟨t', hru, ht', hback', hy⟩
                · exact (hidxR_none _).mp hru (by rw [hy, ← hback]; exact List.getElem_mem ht)
                · have heq : R[t'.val + 1] = R[t.val + 1] := hy.trans hback.symm
                  have htt : t' = t := Fin.ext (by have := (List.Nodup.getElem_inj_iff hRnd).mp heq; omega)
                  have huv : u = v := hnodeOf_inj ((hidxR_some _ t' hru).symm.trans (htt ▸ hidxR_some _ t hr))
                  exact hback' (by rw [huv]; exact hy)
            · rw [if_neg hback] at hfv; exact nomatch hfv
          · have ht_last : t.val = R.length - 1 := by omega
            have hlast_eq : R[t.val] = R.getLast hRne := by
              rw [List.getLast_eq_getElem]
              exact congrArg (fun k : Fin R.length ↦ R[k.val]) (Fin.ext ht_last : t = ⟨R.length - 1, by omega⟩)
            exact hnodeOf_inj ((hidxR_some _ t hr).symm.trans (hlast_eq.trans htb_node.symm))
      -- Trace two disjoint chains L₁ (from P[0]) and L₂ (from r₀)!
      obtain ⟨L₁, hL1ne, hL1nd, hL1hd, hL1ed, hL1end⟩ := trace_inj_partial F_next hF_inj P[0] hs1_in0
      obtain ⟨L₂, hL2ne, hL2nd, hL2hd, hL2ed, hL2end⟩ := trace_inj_partial F_next hF_inj r₀ hs2_in0
      have hP0_ne_r0 : P[0] ≠ r₀ := fun h ↦ hr0_notP (h ▸ List.getElem_mem hP_pos)
      have hdisj12 : ∀ v ∈ L₁, v ∉ L₂ :=
        trace_inj_disjoint F_next hF_inj P[0] r₀ hP0_ne_r0 hs1_in0 hs2_in0 L₁ L₂ hL1ne hL2ne (hL1hd hL1ne) (hL2hd hL2ne) hL1ed hL2ed
      have hL1_src : ∀ h : L₁ ≠ [], Src (L₁.head h) := fun h ↦ by rw [hL1hd h, ← List.head_eq_getElem_zero hPne]; exact hPhd hPne
      have hL2_src : ∀ h : L₂ ≠ [], Src (L₂.head h) := fun h ↦ by rw [hL2hd h]; exact hr0_src
      have hL1_E : ∀ i (hi : i + 1 < L₁.length), E L₁[i] L₁[i + 1] := fun i hi ↦ hF_valid L₁[i] (Sum.inl L₁[i + 1]) (hL1ed i hi)
      have hL2_E : ∀ i (hi : i + 1 < L₂.length), E L₂[i] L₂[i + 1] := fun i hi ↦ hF_valid L₂[i] (Sum.inl L₂[i + 1]) (hL2ed i hi)
      have hreach_last : ∀ (L : List V) (hne : L ≠ []) (s : V), L.head hne = s →
          (∀ i (hi : i + 1 < L.length), F_next L[i] = some (Sum.inl L[i + 1])) →
          L.getLast hne = s ∨ ∃ u, F_next u = some (Sum.inl (L.getLast hne)) := by
        intro L hne s hhd hed
        by_cases hlen : L.length = 1
        · left; rw [List.getLast_eq_getElem, ← hhd, List.head_eq_getElem_zero]; congr 1; omega
        · right; have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
          refine ⟨L[L.length - 2]'(by omega), ?_⟩
          rw [List.getLast_eq_getElem]
          simpa [show L.length - 2 + 1 = L.length - 1 by omega] using hed (L.length - 2) (by omega)
      rcases hL1end hL1ne with h1none | h1sink <;> rcases hL2end hL2ne with h2none | h2sink
      · -- Impossible: both L₁.getLast and L₂.getLast equal t_b, contradicting disjointness!
        exfalso
        have h1tb : L₁.getLast hL1ne = t_b := hnone_is_tb _ h1none ((hreach_last L₁ hL1ne P[0] (hL1hd hL1ne) hL1ed).elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
        have h2tb : L₂.getLast hL2ne = t_b := hnone_is_tb _ h2none ((hreach_last L₂ hL2ne r₀ (hL2hd hL2ne) hL2ed).elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h)))
        exact hdisj12 t_b (h1tb ▸ List.getLast_mem hL1ne) (h2tb ▸ List.getLast_mem hL2ne)
      · -- L₁ ends at t_b (Pb), L₂ ends at sink_a (Pa)!
        have h1tb : L₁.getLast hL1ne = t_b := hnone_is_tb _ h1none ((hreach_last L₁ hL1ne P[0] (hL1hd hL1ne) hL1ed).elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
        exact ⟨L₂, L₁, hL2ne, hL2nd, hL2_src, fun _ ↦ hF_valid _ (Sum.inr ()) h2sink, hL2_E,
          hL1ne, hL1nd, hL1_src, fun _ ↦ h1tb.symm ▸ htb_Tb, hL1_E, fun v hv2 hv1 ↦ hdisj12 v hv1 hv2⟩
      · -- L₁ ends at sink_a (Pa), L₂ ends at t_b (Pb)!
        have h2tb : L₂.getLast hL2ne = t_b := hnone_is_tb _ h2none ((hreach_last L₂ hL2ne r₀ (hL2hd hL2ne) hL2ed).elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h)))
        exact ⟨L₁, L₂, hL1ne, hL1nd, hL1_src, fun _ ↦ hF_valid _ (Sum.inr ()) h1sink, hL1_E,
          hL2ne, hL2nd, hL2_src, fun _ ↦ h2tb.symm ▸ htb_Tb, hL2_E, hdisj12⟩
      · -- Impossible: both L₁.getLast and L₂.getLast map to Sum.inr (), contradicting hF_inj + hdisj12!
        exfalso
        have heq := hF_inj _ _ _ h1sink h2sink
        exact hdisj12 _ (List.getLast_mem hL1ne) (heq ▸ List.getLast_mem hL2ne)
    · -- No augmenting path: extract closed set avoiding T_b (if sink_a reachable) or 1-vertex cut z!
      push Not at hAug
      have hback_reach : ∀ i : Fin P.length, ResReach (Sum.inl P[i.val]) → ∀ j : Fin P.length, j.val ≤ i.val → ResReach (Sum.inl P[j.val]) := by
        intro i hi j hle
        suffices h : ∀ d, j.val + d = i.val → ResReach (Sum.inl P[j.val]) from h (i.val - j.val) (by omega)
        intro d; induction d generalizing j with
        | zero => intro heq; have : j = i := Fin.ext (by omega); exact this ▸ hi
        | succ d ih =>
          intro heq
          have hstep := ih ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          apply hRes_step (Sum.inl P[j.val + 1]) (Sum.inl P[j.val]) hstep
          dsimp only [ResE]; rw [hidx_of_get ⟨j.val + 1, by omega⟩]
          simp
      by_cases hSink : ResReach (Sum.inr ())
      · -- sink_a is reachable → every P[j] is reachable, so S = P ∪ {v ∉ P | ResReach (inl v)} avoids T_b!
        right; right; left
        have hP_all_reach : ∀ j : Fin P.length, ResReach (Sum.inl P[j.val]) := by
          intro j
          have hlast : ResReach (Sum.inl P[P.length - 1]) := by
            apply hRes_step (Sum.inr ()) _ hSink; dsimp only [ResE]; left; rfl
          exact hback_reach ⟨P.length - 1, by omega⟩ hlast j (by dsimp; omega)
        have hnodeOf_reach : ∀ v, (v ∈ P ∨ ResReach (Sum.inl v)) → ResReach (nodeOf v) := by
          intro v hv; dsimp only [nodeOf]
          cases hidx : idxOf v with
          | none => exact hv.elim (fun h ↦ absurd h ((hidx_none v).mp hidx)) id
          | some i =>
            dsimp only; split_ifs with hlt
            · exact hP_all_reach ⟨i.val + 1, hlt⟩
            · exact hSink
        refine ⟨Finset.univ.filter (fun v ↦ v ∈ P ∨ ResReach (Sum.inl v)), fun v hv ↦ ?_, fun u hu v huv ↦ ?_, fun v hv ↦ ?_⟩
        · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hvP : v ∈ P
          · exact Or.inl hvP
          · exact Or.inr (hRes_src v hvP hv)
        · rw [Finset.mem_filter] at hu ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hvP : v ∈ P
          · exact Or.inl hvP
          · exact Or.inr (hRes_step (nodeOf u) (Sum.inl v) (hnodeOf_reach u hu.2) ((hResE_of_nodeOf u (Sum.inl v)).mpr (Or.inr huv)))
        · rw [Finset.mem_filter] at hv
          exact fun htb ↦ hAug (nodeOf v) (hnodeOf_reach v hv.2) ((hResTgt_of_nodeOf v).mpr htb)
      · -- sink_a is NOT reachable → extract 1-vertex cut z = P[m_max]!
        right; right; right
        let reachIdx := Finset.univ.filter (fun i : Fin P.length ↦ ResReach (Sum.inl P[i.val]))
        let m_max : Fin P.length := if hne : reachIdx.Nonempty then reachIdx.max' hne else ⟨0, hP_pos⟩
        have hm_reach : ∀ j : Fin P.length, (hjm : j.val < m_max.val) → ResReach (Sum.inl (P[j.val + 1]'(by omega))) := by
          intro j hj
          by_cases hne : reachIdx.Nonempty
          · have hmax_mem : m_max ∈ reachIdx := by dsimp [m_max]; rw [dif_pos hne]; exact Finset.max'_mem _ hne
            exact hback_reach m_max (Finset.mem_filter.mp hmax_mem).2 ⟨j.val + 1, by omega⟩ (by dsimp; omega)
          · have : m_max.val = 0 := by dsimp [m_max]; rw [dif_neg hne]
            omega
        have hm_max : ∀ i : Fin P.length, ResReach (Sum.inl P[i.val]) → i.val ≤ m_max.val := by
          intro i hi
          have hne : reachIdx.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          have hle : i ≤ m_max := by dsimp [m_max]; rw [dif_pos hne]; exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          exact hle
        let z : V := P[m_max.val]
        let S : Finset V := Finset.univ.filter (fun v ↦ (∃ j : Fin P.length, j.val < m_max.val ∧ P[j.val] = v) ∨ (v ∉ P ∧ ResReach (Sum.inl v)))
        have hS_node_reach : ∀ u ∈ S, ResReach (nodeOf u) := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨j, hjm, rfl⟩ | ⟨huP, hru⟩
          · dsimp only [nodeOf]; rw [hidx_of_get j]; dsimp only; rw [dif_pos (show j.val + 1 < P.length by omega)]
            exact hm_reach j hjm
          · dsimp only [nodeOf]; rw [(hidx_none u).mpr huP]; exact hru
        refine ⟨z, S, ?_, ?_, ?_, ?_⟩
        · rw [Finset.mem_filter]; rintro ⟨_, ⟨j, hjm, heq⟩ | ⟨hzP, _⟩⟩
          · have := (List.Nodup.getElem_inj_iff hPnd).mp heq; omega
          · exact hzP (List.getElem_mem m_max.isLt)
        · intro v hv hvz; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hvP : v ∈ P
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvP
            have hj0 : j = 0 := by by_contra h0; exact hP_no_src j hj (by omega) hv
            have hm_pos : 0 < m_max.val := by
              by_contra h0
              have hm0 : m_max.val = 0 := by omega
              have hjeq : (⟨j, hj⟩ : Fin P.length) = m_max := Fin.ext (by dsimp; omega)
              exact hvz (congrArg (fun k : Fin P.length ↦ P[k.val]) hjeq)
            exact Or.inl ⟨⟨j, hj⟩, by dsimp; omega, rfl⟩
          · exact Or.inr ⟨hvP, hRes_src v hvP hv⟩
        · intro u hu v huv
          have hv_reach : ResReach (Sum.inl v) :=
            hRes_step (nodeOf u) (Sum.inl v) (hS_node_reach u hu) ((hResE_of_nodeOf u (Sum.inl v)).mpr (Or.inr huv))
          by_cases hvP : v ∈ P
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvP
            have hle : i ≤ m_max.val := hm_max ⟨i, hi⟩ hv_reach
            by_cases heq : i = m_max.val
            · have hieq : (⟨i, hi⟩ : Fin P.length) = m_max := Fin.ext heq
              exact Or.inr (congrArg (fun k : Fin P.length ↦ P[k.val]) hieq)
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨⟨i, hi⟩, by dsimp; omega, rfl⟩⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvP, hv_reach⟩⟩)
        · intro v hv
          refine ⟨fun hva ↦ hSink (hRes_step (nodeOf v) (Sum.inr ()) (hS_node_reach v hv) ((hResE_of_nodeOf v (Sum.inr ())).mpr (Or.inr hva))),
                  fun hvb ↦ hAug (nodeOf v) (hS_node_reach v hv) ((hResTgt_of_nodeOf v).mpr hvb)⟩
  · right; left
    refine ⟨Finset.univ.filter Reach, fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_src v hv⟩,
      fun u hu v huv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_step u v (Finset.mem_filter.mp hu).2 huv⟩,
      fun v hv hva ↦ hRa ⟨v, (Finset.mem_filter.mp hv).2, hva⟩⟩

/-- **Subcase 3b-(O1) of hbicW_caseB_not_cofacing (two distinct shared neighbors w_a ≠ w_b):**
Pure brace combinatorics (no planarity needed!): Hall PM on G \ {u₀,u₁,u₂,w₀,w_a,w_b} +
2-path Menger + 9 AltPaths on {u₀,u₁,u₂} × {w₀,w_a,w_b} → False! -/
theorem hbicW_caseB_not_cofacing_two_shared
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ w_a w_b : W}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hwa_ne : w_a ≠ w₀) (hwb_ne : w_b ≠ w₀) (hwab : w_a ≠ w_b)
    (h1a : G.adj u₁ w_a) (h2a : G.adj u₂ w_a) (h1b : G.adj u₁ w_b) (h2b : G.adj u₂ w_b) :
    False := by
  classical
  have hu01 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu02 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  have hu12 : u₁ ≠ u₂ := hdeg.1
  have h10 : G.adj u₁ w₀ := ((hdeg.2 u₁).mpr (Or.inl rfl)).1
  have h20 : G.adj u₂ w₀ := ((hdeg.2 u₂).mpr (Or.inr rfl)).1
  have hw0_nbrs : ∀ u : U, G.adj u w₀ → u = u₀ ∨ u = u₁ ∨ u = u₂ := fun u hu ↦ by
    by_cases h0 : u = u₀
    · exact Or.inl h0
    · exact Or.inr ((hdeg.2 u).mp ⟨hu, fun h ↦ h0 h.1⟩)
  -- Step 1: Perfect matching pm' on V = U \ {u₀, u₁, u₂} ↔ W' = W \ {w₀, w_a, w_b} via Hall!
  let V := {u : U // u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂}
  let W' := {w : W // w ≠ w₀ ∧ w ≠ w_a ∧ w ≠ w_b}
  have hcardV : Fintype.card V = Fintype.card U - 3 := by
    have h1 : Fintype.card V = (Finset.univ.filter (fun u : U ↦ u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂)).card := Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun u : U ↦ u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂) = ((Finset.univ.erase u₀).erase u₁).erase u₂ := by
      ext u; simp [and_comm, and_left_comm, and_assoc]
    rw [h1, h2,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_erase.mpr ⟨hu02.symm, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hcardW' : Fintype.card W' = Fintype.card W - 3 := by
    have h1 : Fintype.card W' = (Finset.univ.filter (fun w : W ↦ w ≠ w₀ ∧ w ≠ w_a ∧ w ≠ w_b)).card := Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun w : W ↦ w ≠ w₀ ∧ w ≠ w_a ∧ w ≠ w_b) = ((Finset.univ.erase w₀).erase w_a).erase w_b := by
      ext w; simp [and_comm, and_left_comm, and_assoc]
    rw [h1, h2,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwab.symm, Finset.mem_erase.mpr ⟨hwb_ne, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwa_ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hcardVW : Fintype.card V = Fintype.card W' := by rw [hcardV, hcardW', hGbr.1]
  let t : V → Finset W' := fun u ↦ Finset.univ.filter (fun w : W' ↦ G.adj u.1 w.1)
  have hhall : ∀ S : Finset V, S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : S.Nonempty
    · let SU : Finset U := S.image Subtype.val
      have hSU_card : SU.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
      have hSU_ne : SU.Nonempty := hS.image Subtype.val
      have hSU_le : SU.card + 2 ≤ Fintype.card U := by
        have : S.card ≤ Fintype.card V := Finset.card_le_univ S
        omega
      have hbrS : SU.card + 2 ≤ (nbrU G SU).card := hGbr.2 SU hSU_ne hSU_le
      have hsub : (nbrU G SU) ⊆ (S.biUnion t).image Subtype.val ∪ {w_a, w_b} := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        have hw0 : w ≠ w₀ := fun h ↦ by
          rcases hw0_nbrs v.1 (h ▸ huw) with h0 | h1 | h2
          · exact v.2.1 h0
          · exact v.2.2.1 h1
          · exact v.2.2.2 h2
        by_cases hwa : w = w_a
        · exact Finset.mem_union_right _ (by simp [hwa])
        · by_cases hwb : w = w_b
          · exact Finset.mem_union_right _ (by simp [hwb])
          · apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨⟨w, hw0, hwa, hwb⟩, Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩, rfl⟩
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le ((S.biUnion t).image Subtype.val) ({w_a, w_b} : Finset W)
      have hle3 : ((S.biUnion t).image Subtype.val).card ≤ (S.biUnion t).card := Finset.card_image_le
      have hle4 : ({w_a, w_b} : Finset W).card ≤ 2 := Finset.card_le_two
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall with ⟨f, hf_inj, hf_mem⟩
  let pm' : V ≃ W' := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcardVW⟩)
  have hpm'_adj : ∀ v : V, G.adj v.1 (pm' v).1 := fun v ↦ (Finset.mem_filter.mp (hf_mem v)).2
  -- Step 2: Find two disjoint AltChains La (u₀ → w_a) and Lb (u₀ → w_b) inside V!
  let E : V → V → Prop := fun x y ↦ G.adj x.1 (pm' y).1
  let Src : V → Prop := fun x ↦ G.adj u₀ (pm' x).1
  let T_a : V → Prop := fun x ↦ G.adj x.1 w_a
  let T_b : V → Prop := fun x ↦ G.adj x.1 w_b
  have hno_closed_avoid_one : ∀ (w_miss : W), (w_miss = w_a ∨ w_miss = w_b) → ∀ (S : Finset V),
      (∀ v, Src v → v ∈ S) → (∀ u ∈ S, ∀ v, E u v → v ∈ S) → (∀ v ∈ S, ¬ G.adj v.1 w_miss) →
      ¬ G.adj u₀ w_miss → False := by
    intro w_miss hwm S hSrc hCl hAvoid h0miss
    let SU : Finset U := insert u₀ (S.image Subtype.val)
    have hu0_not : u₀ ∉ S.image Subtype.val := by intro h; rcases Finset.mem_image.mp h with ⟨v, _, hv⟩; exact v.2.1 hv
    have hSU_card : SU.card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hu0_not, Finset.card_image_of_injective S Subtype.val_injective]
    have hSU_le : SU.card + 2 ≤ Fintype.card U := by
      have : S.card ≤ Fintype.card V := Finset.card_le_univ S; omega
    have hbrS : SU.card + 2 ≤ (nbrU G SU).card := hGbr.2 SU (Finset.insert_nonempty _ _) hSU_le
    -- Every neighbor of SU lies in pm'(S) ∪ {w₀, w_other} (missing w_miss!), size ≤ S.card + 2 < SU.card + 2!
    let w_other : W := if w_miss = w_a then w_b else w_a
    have hsub : nbrU G SU ⊆ (S.image (fun v ↦ (pm' v).1)) ∪ {w₀, w_other} := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
      by_cases hw0 : w = w₀
      · exact Finset.mem_union_right _ (by simp [hw0])
      · by_cases hwa : w = w_a
        · rw [hwa] at huw ⊢
          by_cases hm : w_miss = w_a
          · exfalso; rw [hm] at h0miss hAvoid
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact h0miss huw
            · rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩; exact hAvoid v hv huw
          · exact Finset.mem_union_right _ (by simp [w_other, hm])
        · by_cases hwb : w = w_b
          · rw [hwb] at huw ⊢
            by_cases hm : w_miss = w_b
            · exfalso; rw [hm] at h0miss hAvoid
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact h0miss huw
              · rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩; exact hAvoid v hv huw
            · have hma : w_miss = w_a ∨ w_miss ≠ w_a := em _
              by_cases hma' : w_miss = w_a
              · exact Finset.mem_union_right _ (by simp [w_other, hma'])
              · exact False.elim (hwm.elim hma' hm)
          · apply Finset.mem_union_left
            let w' : W' := ⟨w, hw0, hwa, hwb⟩
            let v := pm'.symm w'
            have hv_pm : (pm' v).1 = w := congrArg Subtype.val (pm'.apply_symm_apply w')
            have hv_mem : v ∈ S := by
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hSrc v (by dsimp only [Src]; rwa [hv_pm])
              · rcases Finset.mem_image.mp hu' with ⟨u', hu'S, hval⟩; subst hval; exact hCl u' hu'S v (by dsimp only [E]; rwa [hv_pm])
            exact Finset.mem_image.mpr ⟨v, hv_mem, hv_pm⟩
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_union_le (S.image (fun v ↦ (pm' v).1)) ({w₀, w_other} : Finset W)
    have hle3 : (S.image (fun v ↦ (pm' v).1)).card ≤ S.card := Finset.card_image_le
    have hle4 : ({w₀, w_other} : Finset W).card ≤ 2 := Finset.card_le_two
    omega

  have hno_cut_avoid_both : ∀ (z : V) (S : Finset V), z ∉ S →
      (∀ v, Src v → v ≠ z → v ∈ S) → (∀ u ∈ S, ∀ v, E u v → v ∈ S ∨ v = z) →
      (∀ v ∈ S, ¬ T_a v ∧ ¬ T_b v) → ¬ G.adj u₀ w_a → ¬ G.adj u₀ w_b → False := by
    intro z S hzS hSrc hCl hAvoid h0a h0b
    let SU : Finset U := insert u₀ (S.image Subtype.val)
    have hu0_not : u₀ ∉ S.image Subtype.val := by intro h; rcases Finset.mem_image.mp h with ⟨v, _, hv⟩; exact v.2.1 hv
    have hSU_card : SU.card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hu0_not, Finset.card_image_of_injective S Subtype.val_injective]
    have hSU_le : SU.card + 2 ≤ Fintype.card U := by
      have : S.card ≤ Fintype.card V := Finset.card_le_univ S; omega
    have hbrS : SU.card + 2 ≤ (nbrU G SU).card := hGbr.2 SU (Finset.insert_nonempty _ _) hSU_le
    have hsub : nbrU G SU ⊆ (S.image (fun v ↦ (pm' v).1)) ∪ {w₀, (pm' z).1} := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
      by_cases hw0 : w = w₀
      · exact Finset.mem_union_right _ (by simp [hw0])
      · by_cases hwa : w = w_a
        · subst hwa; exfalso
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact h0a huw
          · rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩; exact (hAvoid v hv).1 huw
        · by_cases hwb : w = w_b
          · subst hwb; exfalso
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact h0b huw
            · rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩; exact (hAvoid v hv).2 huw
          · let w' : W' := ⟨w, hw0, hwa, hwb⟩
            let v := pm'.symm w'
            have hv_pm : (pm' v).1 = w := congrArg Subtype.val (pm'.apply_symm_apply w')
            by_cases hvz : v = z
            · exact Finset.mem_union_right _ (by simp [← hv_pm, hvz])
            · apply Finset.mem_union_left
              have hv_mem : v ∈ S := by
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact hSrc v (by dsimp only [Src]; rwa [hv_pm]) hvz
                · rcases Finset.mem_image.mp hu' with ⟨u', hu'S, hval⟩
                  subst hval
                  exact (hCl u' hu'S v (by dsimp only [E]; rwa [hv_pm])).elim id (fun h ↦ absurd h hvz)
              exact Finset.mem_image.mpr ⟨v, hv_mem, hv_pm⟩
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_union_le (S.image (fun v ↦ (pm' v).1)) ({w₀, (pm' z).1} : Finset W)
    have hle3 : (S.image (fun v ↦ (pm' v).1)).card ≤ S.card := Finset.card_image_le
    have hle4 : ({w₀, (pm' z).1} : Finset W).card ≤ 2 := Finset.card_le_two
    omega
  -- Helper: direct 1-path reachability from Src to a target T
  have hex_one : ∀ (w_miss : W), (w_miss = w_a ∨ w_miss = w_b) → ¬ G.adj u₀ w_miss →
      ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ (∀ h : L ≠ [], Src (L.head h)) ∧
        (∀ h : L ≠ [], G.adj (L.getLast h).1 w_miss) ∧
        (∀ i (hi : i + 1 < L.length), E L[i] L[i + 1]) := by
    intro w_miss hwm h0miss
    let Reach : V → Prop := fun v ↦ ∃ (L : List V),
      L ≠ [] ∧ L.Nodup ∧ (∀ h : L ≠ [], Src (L.head h)) ∧ (∀ h : L ≠ [], L.getLast h = v) ∧
      (∀ i (hi : i + 1 < L.length), E L[i] L[i + 1])
    have hR_src : ∀ v, Src v → Reach v := fun v hv ↦
      ⟨[v], by simp, List.nodup_singleton v, fun _ ↦ hv, fun _ ↦ rfl, fun i hi ↦ by simp at hi⟩
    have hR_step : ∀ u v, Reach u → E u v → Reach v := by
      intro u v ⟨L, hne, hnd, hhd, hlt, hed⟩ huv
      by_cases hv : v ∈ L
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
        let L' := L.take (idx + 1)
        have hlen : L'.length = idx + 1 := List.length_take_of_le (by omega)
        refine ⟨L', by intro h; rw [h] at hlen; simp at hlen, hnd.sublist (List.take_sublist _ _),
          fun h ↦ by
            have : L'.head h = L.head hne := by rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [L']
            rw [this]; exact hhd hne,
          fun h ↦ by rw [List.getLast_eq_getElem]; simp [L', hlen],
          fun i hi ↦ by rw [hlen] at hi; simpa [L', List.getElem_take] using hed i (by omega)⟩
      · refine ⟨L ++ [v], by simp,
          List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun x hx y hy heq ↦ hv (by rw [heq, List.mem_singleton.mp hy] at hx; exact hx)⟩,
          fun h ↦ by rw [List.head_append_of_ne_nil hne]; exact hhd hne,
          fun h ↦ by simp,
          fun i hi ↦ by
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt' : i + 1 < L.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']; exact hed i hlt'
            · have hi_eq : i = L.length - 1 := by omega
              have hLpos : 0 < L.length := List.length_pos_of_ne_nil hne
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simp only [show i + 1 - L.length = 0 by omega, List.getElem_singleton]
              have hlast : L[i]'(by omega) = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
              rw [hlast, hlt hne]; exact huv⟩
    by_cases hhit : ∃ v, Reach v ∧ G.adj v.1 w_miss
    · rcases hhit with ⟨v, ⟨L, hne, hnd, hhd, hlt, hed⟩, hv⟩
      exact ⟨L, hne, hnd, hhd, fun h ↦ (hlt h) ▸ hv, hed⟩
    · exfalso
      exact hno_closed_avoid_one w_miss hwm (Finset.univ.filter Reach)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_src v hv⟩)
        (fun u hu v huv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_step u v (Finset.mem_filter.mp hu).2 huv⟩)
        (fun v hv hvm ↦ hhit ⟨v, (Finset.mem_filter.mp hv).2, hvm⟩) h0miss
  -- Extract disjoint lists La, Lb : List V (possibly empty when G.adj u₀ w_a or G.adj u₀ w_b)
  have hchains : ∃ (La Lb : List V),
      La.Nodup ∧ Lb.Nodup ∧ (∀ v ∈ La, v ∉ Lb) ∧
      (La.length = 0 → G.adj u₀ w_a) ∧
      (∀ h : 0 < La.length, Src La[0]) ∧
      (∀ i (hi : i + 1 < La.length), E La[i] La[i + 1]) ∧
      (∀ h : 0 < La.length, T_a La[La.length - 1]) ∧
      (Lb.length = 0 → G.adj u₀ w_b) ∧
      (∀ h : 0 < Lb.length, Src Lb[0]) ∧
      (∀ i (hi : i + 1 < Lb.length), E Lb[i] Lb[i + 1]) ∧
      (∀ h : 0 < Lb.length, T_b Lb[Lb.length - 1]) := by
    by_cases h0a : G.adj u₀ w_a
    · by_cases h0b : G.adj u₀ w_b
      · exact ⟨[], [], List.nodup_nil, List.nodup_nil, fun _ h ↦ (nomatch h),
          fun _ ↦ h0a, fun h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun h ↦ (nomatch h),
          fun _ ↦ h0b, fun h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun h ↦ (nomatch h)⟩
      · rcases hex_one w_b (Or.inr rfl) h0b with ⟨Lb, hne, hnd, hhd, hlt, hed⟩
        exact ⟨[], Lb, List.nodup_nil, hnd, fun _ h ↦ (nomatch h),
          fun _ ↦ h0a, fun h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun h ↦ (nomatch h),
          fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hne,
          fun _ ↦ by rw [← List.head_eq_getElem_zero hne]; exact hhd hne,
          hed,
          fun _ ↦ by rw [← List.getLast_eq_getElem hne]; exact hlt hne⟩
    · by_cases h0b : G.adj u₀ w_b
      · rcases hex_one w_a (Or.inl rfl) h0a with ⟨La, hne, hnd, hhd, hlt, hed⟩
        exact ⟨La, [], hnd, List.nodup_nil, fun _ _ h ↦ (nomatch h),
          fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hne,
          fun _ ↦ by rw [← List.head_eq_getElem_zero hne]; exact hhd hne,
          hed,
          fun _ ↦ by rw [← List.getLast_eq_getElem hne]; exact hlt hne,
          fun _ ↦ h0b, fun h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun h ↦ (nomatch h)⟩
      · rcases exists_two_disjoint_dpaths_or_cut E Src T_a T_b with
          ⟨La, Lb, hane, hand, hahd, halt, haed, hbne, hbnd, hbhd, hblt, hbed, hdisj⟩ |
          ⟨S, hSrc, hCl, hAv⟩ | ⟨S, hSrc, hCl, hAv⟩ | ⟨z, S, hzS, hSrc, hCl, hAv⟩
        · exact ⟨La, Lb, hand, hbnd, hdisj,
            fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hane,
            fun _ ↦ by rw [← List.head_eq_getElem_zero hane]; exact hahd hane,
            haed,
            fun _ ↦ by rw [← List.getLast_eq_getElem hane]; exact halt hane,
            fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hbne,
            fun _ ↦ by rw [← List.head_eq_getElem_zero hbne]; exact hbhd hbne,
            hbed,
            fun _ ↦ by rw [← List.getLast_eq_getElem hbne]; exact hblt hbne⟩
        · exact False.elim (hno_closed_avoid_one w_a (Or.inl rfl) S hSrc hCl hAv h0a)
        · exact False.elim (hno_closed_avoid_one w_b (Or.inr rfl) S hSrc hCl hAv h0b)
        · exact False.elim (hno_cut_avoid_both z S hzS hSrc hCl hAv h0a h0b)
  rcases hchains with ⟨La, Lb, hand, hbnd, hdisj_ab, ha0, ha_hd, ha_ed, ha_lt, hb0, hb_hd, hb_ed, hb_lt⟩
  -- Step 3: Build ConformalSubgraph K₀ G on ιU = {u₀, u₁, u₂}, ιW = {w₀, w_a, w_b} and 9 AltPaths!
  let fU : Fin 3 → U := fun a ↦ if a = 0 then u₀ else if a = 1 then u₁ else u₂
  let fW : Fin 3 → W := fun b ↦ if b = 0 then w₀ else if b = 1 then w_a else w_b
  have hfU_inj : Function.Injective fU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    · exact absurd hab hu01
    · exact absurd hab hu02
    · exact absurd hab.symm hu01
    · exact absurd hab hu12
    · exact absurd hab.symm hu02
    · exact absurd hab.symm hu12
  have hfW_inj : Function.Injective fW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    · exact absurd hab.symm hwa_ne
    · exact absurd hab.symm hwb_ne
    · exact absurd hab hwa_ne
    · exact absurd hab hwab
    · exact absurd hab hwb_ne
    · exact absurd hab.symm hwab
  let ιU : Fin 3 ↪ U := ⟨fU, hfU_inj⟩
  let ιW : Fin 3 ↪ W := ⟨fW, hfW_inj⟩
  have hmemU : ∀ u : U, u ∉ Set.range ιU ↔ u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂ := fun u ↦ by
    constructor
    · intro h; refine ⟨fun heq ↦ h ⟨0, by simp [ιU, fU, heq]⟩, fun heq ↦ h ⟨1, by simp [ιU, fU, heq]⟩, fun heq ↦ h ⟨2, by simp [ιU, fU, heq]⟩⟩
    · rintro ⟨h0, h1, h2⟩ ⟨a, ha⟩; fin_cases a <;> simp [ιU, fU] at ha
      · exact h0 ha.symm
      · exact h1 ha.symm
      · exact h2 ha.symm
  have hmemW : ∀ w : W, w ∉ Set.range ιW ↔ w ≠ w₀ ∧ w ≠ w_a ∧ w ≠ w_b := fun w ↦ by
    constructor
    · intro h; refine ⟨fun heq ↦ h ⟨0, by simp [ιW, fW, heq]⟩, fun heq ↦ h ⟨1, by simp [ιW, fW, heq]⟩, fun heq ↦ h ⟨2, by simp [ιW, fW, heq]⟩⟩
    · rintro ⟨h0, h1, h2⟩ ⟨b, hb⟩; fin_cases b <;> simp [ιW, fW] at hb
      · exact h0 hb.symm
      · exact h1 hb.symm
      · exact h2 hb.symm
  let eU : {u : U // u ∉ Set.range ιU} ≃ V :=
    { toFun := fun u ↦ ⟨u.1, (hmemU u.1).mp u.2⟩
      invFun := fun v ↦ ⟨v.1, (hmemU v.1).mpr v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eW : W' ≃ {w : W // w ∉ Set.range ιW} :=
    { toFun := fun w ↦ ⟨w.1, (hmemW w.1).mpr w.2⟩
      invFun := fun w ↦ ⟨w.1, (hmemW w.1).mp w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let M_rest : {u : U // u ∉ Set.range ιU} ≃ {w : W // w ∉ Set.range ιW} := (eU.trans pm').trans eW
  let K₀ : BipGraph (Fin 3) (Fin 3) := { adj := fun _ _ ↦ False, decAdj := inferInstance }
  let cs : ConformalSubgraph K₀ G :=
    { ιU := ιU
      ιW := ιW
      map_adj := fun _ _ h ↦ False.elim h
      M_rest := M_rest
      M_rest_adj := fun u ↦ hpm'_adj (eU u) }
  let mkEdge : ∀ (a b : Fin 3), G.adj (ιU a) (ιW b) → D4.AltPath cs a b := fun a b h ↦
    { len := 0
      us := Fin.elim0
      us_inj := fun x ↦ Fin.elim0 x
      adj_first := by rw [dif_pos rfl]; exact h
      adj_mid := fun x ↦ Fin.elim0 x
      adj_last := fun h0 ↦ (nomatch h0) }
  let Pa : D4.AltPath cs 0 1 :=
    { len := La.length
      us := fun i ↦ ⟨La[i.val].1, (hmemU _).mpr La[i.val].2⟩
      us_inj := fun i j h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hand).mp (Subtype.ext (Subtype.mk.inj h)))
      adj_first := by
        split_ifs with h0
        · exact ha0 h0
        · exact ha_hd (Nat.pos_of_ne_zero h0)
      adj_mid := fun i hi ↦ ha_ed i.val hi
      adj_last := fun hpos ↦ ha_lt hpos }
  let Pb : D4.AltPath cs 0 2 :=
    { len := Lb.length
      us := fun i ↦ ⟨Lb[i.val].1, (hmemU _).mpr Lb[i.val].2⟩
      us_inj := fun i j h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hbnd).mp (Subtype.ext (Subtype.mk.inj h)))
      adj_first := by
        split_ifs with h0
        · exact hb0 h0
        · exact hb_hd (Nat.pos_of_ne_zero h0)
      adj_mid := fun i hi ↦ hb_ed i.val hi
      adj_last := fun hpos ↦ hb_lt hpos }
  let Ps : ∀ (a b : Fin 3), D4.AltPath cs a b := fun a b ↦
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => mkEdge 0 0 hadj
    | ⟨0, _⟩, ⟨1, _⟩ => Pa
    | ⟨0, _⟩, ⟨2, _⟩ => Pb
    | ⟨1, _⟩, ⟨0, _⟩ => mkEdge 1 0 h10
    | ⟨1, _⟩, ⟨1, _⟩ => mkEdge 1 1 h1a
    | ⟨1, _⟩, ⟨2, _⟩ => mkEdge 1 2 h1b
    | ⟨2, _⟩, ⟨0, _⟩ => mkEdge 2 0 h20
    | ⟨2, _⟩, ⟨1, _⟩ => mkEdge 2 1 h2a
    | ⟨2, _⟩, ⟨2, _⟩ => mkEdge 2 2 h2b
  have hdisj : ∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) →
      ∀ (x : Fin (Ps a₁ b₁).len) (y : Fin (Ps a₂ b₂).len), (Ps a₁ b₁).us x ≠ (Ps a₂ b₂).us y := by
    intro a₁ b₁ a₂ b₂ hne x y hxy
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> dsimp only [Ps, mkEdge, Pa, Pb] at x y hxy
    all_goals first | exact Fin.elim0 x | exact Fin.elim0 y | exact hne rfl | skip
    · exact hdisj_ab La[x.val] (List.getElem_mem x.isLt) (by
        have heq : La[x.val] = Lb[y.val] := Subtype.ext (Subtype.mk.inj hxy)
        rw [heq]; exact List.getElem_mem y.isLt)
    · exact hdisj_ab La[y.val] (List.getElem_mem y.isLt) (by
        have heq : Lb[x.val] = La[y.val] := Subtype.ext (Subtype.mk.inj hxy)
        rw [← heq]; exact List.getElem_mem x.isLt)
  exact not_pfaffian_of_k33_minor (CaseA.hasMatchingMinor_k33_of_nine_altPaths K₀ cs Ps hdisj) hpf

end Case3NotCofacing

end MathLean.Erdos151.D5.BicWCaseB

-- === Merged from hbicw_case3_o2.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

section Case3O2

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Chunk 1: Well-fitted (x, y)-3-fan (McCuaig Lemma 50/51) & Cycle Separation -/

/-- Cyclic permutation of a nodup nonempty list: C[r] ↦ C[(r + 1) % C.length], fixing u ∉ C. -/
private def listCycPerm {α : Type*} [DecidableEq α] (C : List α) (hnd : C.Nodup) (hne : C ≠ []) :
    Equiv.Perm α :=
  let n := C.length
  have hn : 0 < n := List.length_pos_of_ne_nil hne
  { toFun := fun a ↦
      if a ∈ C then C[(C.idxOf a + 1) % n]'(Nat.mod_lt _ hn) else a
    invFun := fun a ↦
      if a ∈ C then C[(C.idxOf a + n - 1) % n]'(Nat.mod_lt _ hn) else a
    left_inv := fun a ↦ by
      by_cases h : a ∈ C
      · have hi : C.idxOf a < n := List.idxOf_lt_length_of_mem h
        have hmem : C[(C.idxOf a + 1) % n]'(Nat.mod_lt _ hn) ∈ C := List.getElem_mem _
        simp only [h, hmem, ↓reduceIte]
        have hidx : C.idxOf (C[(C.idxOf a + 1) % n]'(Nat.mod_lt _ hn)) = (C.idxOf a + 1) % n :=
          List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ hn)
        have hmod : ((C.idxOf a + 1) % n + n - 1) % n = C.idxOf a := by
          by_cases hlt : C.idxOf a + 1 < n
          · rw [Nat.mod_eq_of_lt hlt, show C.idxOf a + 1 + n - 1 = C.idxOf a + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have heq : C.idxOf a + 1 = n := by omega
            rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
        have heq_idx : (C.idxOf (C[(C.idxOf a + 1) % n]'(Nat.mod_lt _ hn)) + n - 1) % n = C.idxOf a := by
          rw [hidx, hmod]
        simp only [heq_idx, List.getElem_idxOf]
      · simp only [h, ↓reduceIte]
    right_inv := fun a ↦ by
      by_cases h : a ∈ C
      · have hi : C.idxOf a < n := List.idxOf_lt_length_of_mem h
        have hmem : C[(C.idxOf a + n - 1) % n]'(Nat.mod_lt _ hn) ∈ C := List.getElem_mem _
        simp only [h, hmem, ↓reduceIte]
        have hidx : C.idxOf (C[(C.idxOf a + n - 1) % n]'(Nat.mod_lt _ hn)) = (C.idxOf a + n - 1) % n :=
          List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ hn)
        have hmod : ((C.idxOf a + n - 1) % n + 1) % n = C.idxOf a := by
          by_cases h0 : C.idxOf a = 0
          · have h1 : (0 + n - 1) % n = n - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [h0, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
          · have h1 : (C.idxOf a + n - 1) % n = C.idxOf a - 1 := by
              rw [show C.idxOf a + n - 1 = (C.idxOf a - 1) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
            rw [h1, show C.idxOf a - 1 + 1 = C.idxOf a by omega, Nat.mod_eq_of_lt hi]
        have heq_idx : (C.idxOf (C[(C.idxOf a + n - 1) % n]'(Nat.mod_lt _ hn)) + 1) % n = C.idxOf a := by
          rw [hidx, hmod]
        simp only [heq_idx, List.getElem_idxOf]
      · simp only [h, ↓reduceIte] }

private lemma listCycPerm_getElem {α : Type*} [DecidableEq α] (C : List α) (hnd : C.Nodup) (hne : C ≠ [])
    (r : ℕ) (hr : r < C.length) :
    listCycPerm C hnd hne C[r] = C[(r + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) := by
  change (if C[r] ∈ C then C[(C.idxOf C[r] + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) else C[r]) = _
  simp only [List.getElem_mem hr, ↓reduceIte, List.Nodup.idxOf_getElem hnd r hr]

private lemma listCycPerm_notMem {α : Type*} [DecidableEq α] (C : List α) (hnd : C.Nodup) (hne : C ≠ [])
    (a : α) (ha : a ∉ C) : listCycPerm C hnd hne a = a := by
  change (if a ∈ C then _ else a) = a
  simp only [ha, ↓reduceIte]

private lemma listCycPerm_symm_zero {α : Type*} [DecidableEq α] (C : List α) (hnd : C.Nodup) (hne : C ≠ []) :
    (listCycPerm C hnd hne).symm (C[0]'(List.length_pos_of_ne_nil hne)) =
      C[C.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) := by
  have hn : 0 < C.length := List.length_pos_of_ne_nil hne
  apply (listCycPerm C hnd hne).injective
  rw [Equiv.apply_symm_apply, listCycPerm_getElem]
  congr 1; rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]

/-- Well-fitted (x, y)-3-fan in a bipartite graph H:
a PM pm with 3 internally vertex-disjoint pm-alternating (x, y)-paths:
one matched-ends path P (via P_int) and two unmatched-ends paths Q, R (via Q_int, R_int). -/
structure WellFittedThreeFan (H : BipGraph U W) (x : U) (y : W) where
  pm : U ≃ W
  hpm : ∀ u, H.adj u (pm u)
  P_int : List U
  Q_int : List U
  R_int : List U
  hP_nd : P_int.Nodup
  hQ_nd : Q_int.Nodup
  hR_nd : R_int.Nodup
  hP_av : ∀ u ∈ P_int, u ≠ x ∧ u ≠ pm.symm y
  hQ_av : ∀ u ∈ Q_int, u ≠ x ∧ u ≠ pm.symm y
  hR_av : ∀ u ∈ R_int, u ≠ x ∧ u ≠ pm.symm y
  hPQ : ∀ u ∈ P_int, u ∉ Q_int
  hPR : ∀ u ∈ P_int, u ∉ R_int
  hQR : ∀ u ∈ Q_int, u ∉ R_int
  hP_spec : (pm x = y ∧ P_int = []) ∨
    (pm x ≠ y ∧
      (P_int = [] → H.adj (pm.symm y) (pm x)) ∧
      (∀ h : 0 < P_int.length, H.adj (pm.symm y) (pm P_int[0])) ∧
      (∀ i (hi : i + 1 < P_int.length), H.adj (P_int[i]'(by omega)) (pm P_int[i + 1])) ∧
      (∀ h : 0 < P_int.length, H.adj (P_int[P_int.length - 1]'(by omega)) (pm x)))
  hQ_spec : (Q_int = [] → H.adj x y) ∧
      (∀ h : 0 < Q_int.length, H.adj x (pm Q_int[0])) ∧
      (∀ i (hi : i + 1 < Q_int.length), H.adj (Q_int[i]'(by omega)) (pm Q_int[i + 1])) ∧
      (∀ h : 0 < Q_int.length, H.adj (Q_int[Q_int.length - 1]'(by omega)) y)
  hR_spec : (R_int = [] → H.adj x y) ∧
      (∀ h : 0 < R_int.length, H.adj x (pm R_int[0])) ∧
      (∀ i (hi : i + 1 < R_int.length), H.adj (R_int[i]'(by omega)) (pm R_int[i + 1])) ∧
      (∀ h : 0 < R_int.length, H.adj (R_int[R_int.length - 1]'(by omega)) y)

set_option maxHeartbeats 800000 in
/-- Minimality-switching induction step for McCuaig Lemma 50 (nonadjacent x, y). -/
private lemma threeFan_nonadj_ind {H : BipGraph U W} (x : U) (y : W) (hxy : ¬ H.adj x y) :
    ∀ N : ℕ, ∀ (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
      (P_int Q_int R_int : List U),
      P_int.length + Q_int.length + R_int.length = N →
      P_int.Nodup → Q_int.Nodup → R_int.Nodup →
      (∀ u ∈ P_int, u ≠ x ∧ u ≠ pm.symm y) →
      (∀ u ∈ Q_int, u ≠ x ∧ u ≠ pm.symm y) →
      (∀ u ∈ R_int, u ≠ x ∧ u ≠ pm.symm y) →
      (∀ u ∈ Q_int, u ∉ R_int) →
      (P_int = [] → H.adj (pm.symm y) (pm x)) →
      (∀ h : 0 < P_int.length, H.adj (pm.symm y) (pm P_int[0])) →
      (∀ i (hi : i + 1 < P_int.length), H.adj (P_int[i]'(by omega)) (pm P_int[i + 1])) →
      (∀ h : 0 < P_int.length, H.adj (P_int[P_int.length - 1]'(by omega)) (pm x)) →
      0 < Q_int.length →
      (∀ h : 0 < Q_int.length, H.adj x (pm Q_int[0])) →
      (∀ i (hi : i + 1 < Q_int.length), H.adj (Q_int[i]'(by omega)) (pm Q_int[i + 1])) →
      (∀ h : 0 < Q_int.length, H.adj (Q_int[Q_int.length - 1]'(by omega)) y) →
      0 < R_int.length →
      (∀ h : 0 < R_int.length, H.adj x (pm R_int[0])) →
      (∀ i (hi : i + 1 < R_int.length), H.adj (R_int[i]'(by omega)) (pm R_int[i + 1])) →
      (∀ h : 0 < R_int.length, H.adj (R_int[R_int.length - 1]'(by omega)) y) →
      Nonempty (WellFittedThreeFan H x y) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro pm hpm P_int Q_int R_int hN hPnd hQnd hRnd hPav hQav hRav hQR
      hP0 hPhd hPed hPlt hQpos hQhd hQed hQlt hRpos hRhd hRed hRlt
    have hpmx_ne : pm x ≠ y := fun h ↦ hxy (h ▸ hpm x)
    have hwx : pm.symm y ≠ x := fun h ↦ hpmx_ne (by rw [← h, pm.apply_symm_apply])
    by_cases hdisj : (∀ u ∈ P_int, u ∉ Q_int) ∧ (∀ u ∈ P_int, u ∉ R_int)
    · exact ⟨{
        pm := pm, hpm := hpm, P_int := P_int, Q_int := Q_int, R_int := R_int
        hP_nd := hPnd, hQ_nd := hQnd, hR_nd := hRnd
        hP_av := hPav, hQ_av := hQav, hR_av := hRav
        hPQ := hdisj.1, hPR := hdisj.2, hQR := hQR
        hP_spec := Or.inr ⟨hpmx_ne, hP0, hPhd, hPed, hPlt⟩
        hQ_spec := ⟨fun h ↦ by simp [h] at hQpos, hQhd, hQed, hQlt⟩
        hR_spec := ⟨fun h ↦ by simp [h] at hRpos, hRhd, hRed, hRlt⟩ }⟩
    · have hex_hit : ∃ i : Fin P_int.length, P_int[i.val] ∈ Q_int ∨ P_int[i.val] ∈ R_int := by
        by_contra hall; push Not at hall
        exact hdisj ⟨fun u hu hq ↦ by rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩; exact (hall ⟨i, hi⟩).1 hq,
          fun u hu hr ↦ by rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩; exact (hall ⟨i, hi⟩).2 hr⟩
      let hitSet : Finset (Fin P_int.length) := Finset.univ.filter (fun i ↦ P_int[i.val] ∈ Q_int ∨ P_int[i.val] ∈ R_int)
      have hhit_ne : hitSet.Nonempty := by rcases hex_hit with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let iF := hitSet.min' hhit_ne
      let i := iF.val
      have hi_lt : i < P_int.length := iF.isLt
      have hi_hit : P_int[i] ∈ Q_int ∨ P_int[i] ∈ R_int := (Finset.mem_filter.mp (Finset.min'_mem hitSet hhit_ne)).2
      have hi_min : ∀ r (hr : r < i), P_int[r]'(by omega) ∉ Q_int ∧ P_int[r]'(by omega) ∉ R_int := by
        intro r hr
        by_contra h
        have hmem : (⟨r, by omega⟩ : Fin P_int.length) ∈ hitSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩
        have hle := Finset.min'_le hitSet _ hmem
        exact absurd hle (not_le.mpr hr)
      have hstep_Q : ∀ (Q₁ R₁ : List U),
          P_int.length + Q₁.length + R₁.length = N →
          Q₁.Nodup → R₁.Nodup →
          (∀ u ∈ Q₁, u ≠ x ∧ u ≠ pm.symm y) →
          (∀ u ∈ R₁, u ≠ x ∧ u ≠ pm.symm y) →
          (∀ u ∈ Q₁, u ∉ R₁) →
          0 < Q₁.length →
          (∀ h : 0 < Q₁.length, H.adj x (pm Q₁[0])) →
          (∀ r (hr : r + 1 < Q₁.length), H.adj (Q₁[r]'(by omega)) (pm Q₁[r + 1])) →
          (∀ h : 0 < Q₁.length, H.adj (Q₁[Q₁.length - 1]'(by omega)) y) →
          0 < R₁.length →
          (∀ h : 0 < R₁.length, H.adj x (pm R₁[0])) →
          (∀ r (hr : r + 1 < R₁.length), H.adj (R₁[r]'(by omega)) (pm R₁[r + 1])) →
          (∀ h : 0 < R₁.length, H.adj (R₁[R₁.length - 1]'(by omega)) y) →
          P_int[i] ∈ Q₁ →
          (∀ r (hr : r < i), P_int[r]'(by omega) ∉ Q₁ ∧ P_int[r]'(by omega) ∉ R₁) →
          Nonempty (WellFittedThreeFan H x y) := by
        intro Q₁ R₁ hN1 hQ1nd hR1nd hQ1av hR1av hQ1R1 hQ1pos hQ1hd hQ1ed hQ1lt
          hR1pos hR1hd hR1ed hR1lt hPiQ hmin1
        let w := pm.symm y
        have hpm_w : pm w = y := pm.apply_symm_apply y
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hPiQ
        let mSet : Finset (Fin P_int.length) := Finset.univ.filter (fun m ↦ P_int[m.val] ∈ Q₁.drop j)
        have hm_ne : mSet.Nonempty := ⟨⟨i, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp [hj_eq]⟩⟩⟩
        let mF := mSet.max' hm_ne
        let m := mF.val
        have hm_lt : m < P_int.length := mF.isLt
        have hm_mem : P_int[m] ∈ Q₁.drop j := (Finset.mem_filter.mp (Finset.max'_mem mSet hm_ne)).2
        have him : i ≤ m := Finset.le_max' mSet ⟨i, hi_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp [hj_eq]⟩⟩)
        have hm_max : ∀ r (hr : r < P_int.length), m < r → P_int[r] ∉ Q₁.drop j := by
          intro r hr hmr hmem
          have hle := Finset.le_max' mSet ⟨r, hr⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          exact absurd hle (not_le.mpr hmr)
        obtain ⟨k0, hk0_lt, hk0_eq⟩ := List.getElem_of_mem hm_mem
        simp only [List.length_drop, List.getElem_drop] at hk0_lt hk0_eq
        let k := j + k0
        have hk_lt : k < Q₁.length := by omega
        have hjk : j ≤ k := by omega
        have hm_eq : Q₁[k] = P_int[m] := hk0_eq
        let C : List U := w :: (P_int.take i ++ Q₁.drop j)
        have hC_ne : C ≠ [] := List.cons_ne_nil _ _
        have hC_len : C.length = 1 + i + (Q₁.length - j) := by
          simp [C, Nat.min_eq_left (Nat.le_of_lt hi_lt)]; omega
        have hC_nd : C.Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, List.nodup_append.mpr ⟨hPnd.take, hQ1nd.drop, fun a ha b hb hab ↦ ?_⟩⟩
          · intro hwC; rw [List.mem_append] at hwC
            rcases hwC with h1 | h2
            · exact (hPav w (List.mem_of_mem_take h1)).2 rfl
            · exact (hQ1av w (List.mem_of_mem_drop h2)).2 rfl
          · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt)] at hr
            rw [List.getElem_take] at hab
            exact (hmin1 r hr).1 (hab ▸ List.mem_of_mem_drop hb)
        have hC_get : ∀ (r : ℕ) (hr : r < C.length),
            (r = 0 → C[r] = w) ∧
            (∀ (_ : 1 ≤ r) (_ : r ≤ i), C[r] = P_int[r - 1]'(by omega)) ∧
            (∀ (_ : i < r), C[r] = Q₁[j + r - i - 1]'(by omega)) := by
          intro r hr
          refine ⟨fun h0 ↦ by subst h0; rfl, fun h1 h2 ↦ ?_, fun h3 ↦ ?_⟩
          · have htake : (P_int.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi_lt)]
            have hr' : r - 1 < (P_int.take i).length := by omega
            have hClen' : C.length = (P_int.take i ++ Q₁.drop j).length + 1 := by simp [C]
            have : C[r] = (P_int.take i ++ Q₁.drop j)[r - 1]'(by omega) := by
              cases r with | zero => omega | succ r' => rfl
            rw [this, List.getElem_append_left hr', List.getElem_take]
          · have htake : (P_int.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi_lt)]
            have hClen' : C.length = (P_int.take i ++ Q₁.drop j).length + 1 := by simp [C]
            have : C[r] = (P_int.take i ++ Q₁.drop j)[r - 1]'(by omega) := by
              cases r with | zero => omega | succ r' => rfl
            rw [this, List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
        let π := listCycPerm C hC_nd hC_ne
        let pm' : U ≃ W := π.trans pm
        have hpm' : ∀ u, H.adj u (pm' u) := by
          intro u
          by_cases huC : u ∈ C
          · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem huC
            change H.adj C[r] (pm (π C[r]))
            rw [listCycPerm_getElem C hC_nd hC_ne r hr]
            by_cases hlast : r + 1 = C.length
            · have hmod0 : (r + 1) % C.length = 0 := by rw [hlast, Nat.mod_self]
              simp only [hmod0]
              rw [(hC_get 0 (by omega)).1 rfl, hpm_w, (hC_get r hr).2.2 (by omega)]
              convert hQ1lt hQ1pos using 2; omega
            · have hmodlt : (r + 1) % C.length = r + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmodlt]
              by_cases hr0 : r = 0
              · subst hr0; rw [(hC_get 0 hr).1 rfl]
                by_cases hi0 : i = 0
                · rw [(hC_get 1 (by omega)).2.2 (by omega)]
                  simp only [show j + 1 - i - 1 = j by omega, hj_eq]
                  simpa [hi0] using hPhd (by omega)
                · rw [(hC_get 1 (by omega)).2.1 (by omega) (by omega)]
                  exact hPhd (by omega)
              · by_cases hri : r < i
                · rw [(hC_get r hr).2.1 (by omega) (by omega), (hC_get (r + 1) (by omega)).2.1 (by omega) (by omega)]
                  simpa [show r - 1 + 1 = r by omega] using hPed (r - 1) (by omega)
                · by_cases hreq : r = i
                  · rw [(hC_get r hr).2.1 (by omega) (by omega), (hC_get (r + 1) (by omega)).2.2 (by omega)]
                    simp only [show j + (r + 1) - i - 1 = j by omega, hj_eq]
                    simpa [hreq, show i - 1 + 1 = i by omega] using hPed (i - 1) (by omega)
                  · rw [(hC_get r hr).2.2 (by omega), (hC_get (r + 1) (by omega)).2.2 (by omega)]
                    simpa [show j + r - i - 1 + 1 = j + (r + 1) - i - 1 by omega] using hQ1ed (j + r - i - 1) (by omega)
          · change H.adj u (pm (π u)); rw [listCycPerm_notMem C hC_nd hC_ne u huC]; exact hpm u
        let w' := Q₁[Q₁.length - 1]'(by omega)
        have hw'_eq : pm'.symm y = w' := by
          change π.symm (pm.symm y) = w'
          have h0 : pm.symm y = C[0]'(by omega) := rfl
          rw [h0, listCycPerm_symm_zero C hC_nd hC_ne]
          rw [(hC_get (C.length - 1) (by omega)).2.2 (by omega)]
          congr 1; omega
        have hpm'_notC : ∀ u, u ∉ C → pm' u = pm u := fun u hu ↦ by
          change pm (π u) = pm u; rw [listCycPerm_notMem C hC_nd hC_ne u hu]
        have hx_notC : x ∉ C := by
          intro h; rcases List.mem_cons.mp h with h1 | h2
          · exact hwx h1.symm
          · rw [List.mem_append] at h2
            rcases h2 with h2 | h2
            · exact (hPav x (List.mem_of_mem_take h2)).1 rfl
            · exact (hQ1av x (List.mem_of_mem_drop h2)).1 rfl
        have hR1_notC : ∀ u ∈ R₁, u ∉ C := by
          intro u hu hC; rcases List.mem_cons.mp hC with h1 | h2
          · exact (hR1av u hu).2 h1
          · rw [List.mem_append] at h2
            rcases h2 with h2 | h2
            · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h2
              simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt), List.getElem_take] at hr hu
              exact (hmin1 r hr).2 hu
            · exact hQ1R1 u (List.mem_of_mem_drop h2) hu
        let Q' : List U := Q₁.take j ++ (P_int.take i).reverse ++ [w]
        have hQ'_len : Q'.length = j + i + 1 := by
          simp only [Q', List.length_append, List.length_reverse, List.length_take, List.length_singleton,
            Nat.min_eq_left (Nat.le_of_lt hj_lt), Nat.min_eq_left (Nat.le_of_lt hi_lt)]
        have hQ'_get : ∀ (r : ℕ) (hr : r < Q'.length),
            (∀ (_ : r < j), Q'[r] = Q₁[r]'(by omega)) ∧
            (∀ (_ : j ≤ r) (_ : r < j + i), Q'[r] = P_int[j + i - 1 - r]'(by omega)) ∧
            (r = j + i → Q'[r] = w) := by
          intro r hr
          have hlen1 : (Q₁.take j).length = j := by simp [Nat.min_eq_left (Nat.le_of_lt hj_lt)]
          have hlen2 : (P_int.take i).reverse.length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi_lt)]
          have hlen12 : (Q₁.take j ++ (P_int.take i).reverse).length = j + i := by
            rw [List.length_append, hlen1, hlen2]
          refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take]
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_reverse, List.getElem_take]
            congr 1; simp [hlen1]; omega
          · rw [List.getElem_append_right (by omega)]
            simp only [hlen12, h1, Nat.sub_self, List.getElem_singleton]
        have hQ'_nd : Q'.Nodup := by
          rw [show Q' = (Q₁.take j ++ (P_int.take i).reverse) ++ [w] from rfl]
          refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hQ1nd.take, List.nodup_reverse.mpr hPnd.take, ?_⟩, List.nodup_singleton w, ?_⟩
          · intro a ha b hb hab
            rw [List.mem_reverse] at hb
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hb
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt)] at hr
            rw [List.getElem_take] at hab
            exact (hmin1 r hr).1 (hab ▸ List.mem_of_mem_take ha)
          · intro a ha b hb hab
            rw [List.mem_singleton.mp hb] at hab; subst hab
            rw [List.mem_append] at ha
            rcases ha with h1 | h2
            · exact (hQ1av w (List.mem_of_mem_take h1)).2 rfl
            · exact (hPav w (List.mem_of_mem_take (List.mem_reverse.mp h2))).2 rfl
        have hQ'_av : ∀ u ∈ Q', u ≠ x ∧ u ≠ pm'.symm y := by
          rw [hw'_eq]; intro u hu
          have hu_cases : u ∈ Q₁.take j ∨ u ∈ P_int.take i ∨ u = w := by
            rcases List.mem_append.mp hu with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inl (List.mem_reverse.mp h2))
            · exact Or.inr (Or.inr (List.mem_singleton.mp h3))
          rcases hu_cases with h1 | h2 | rfl
          · refine ⟨(hQ1av u (List.mem_of_mem_take h1)).1, fun heq ↦ ?_⟩
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h1
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_lt), List.getElem_take] at hr heq
            have := (List.Nodup.getElem_inj_iff hQ1nd).mp heq; omega
          · refine ⟨(hPav u (List.mem_of_mem_take h2)).1, fun heq ↦ ?_⟩
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h2
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt), List.getElem_take] at hr heq
            exact (hmin1 r hr).1 (heq ▸ List.getElem_mem (by omega))
          · exact ⟨hwx, fun heq ↦ (hQ1av w' (List.getElem_mem (by omega))).2 heq.symm⟩
        have hQ'_R1 : ∀ u ∈ Q', u ∉ R₁ := by
          intro u hu hR
          simp only [Q', List.mem_append, List.mem_reverse, List.mem_singleton] at hu
          rcases hu with (h1 | h2) | rfl
          · exact hQ1R1 u (List.mem_of_mem_take h1) hR
          · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h2
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt), List.getElem_take] at hr hR
            exact (hmin1 r hr).2 hR
          · exact (hR1av w hR).2 rfl
        have hQ1_take_notC : ∀ r (hr : r < j), Q₁[r]'(by omega) ∉ C := by
          intro r hr hC; rcases List.mem_cons.mp hC with h1 | h2
          · exact (hQ1av Q₁[r] (List.getElem_mem (by omega))).2 h1
          · rw [List.mem_append] at h2
            rcases h2 with h2 | h2
            · obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem h2
              simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt), List.getElem_take] at hs hs_eq
              exact (hmin1 s hs).1 (hs_eq ▸ List.getElem_mem (by omega))
            · obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem h2
              simp only [List.length_drop, List.getElem_drop] at hs hs_eq
              have := (List.Nodup.getElem_inj_iff hQ1nd).mp hs_eq; omega
        have hpm'_C_prev : ∀ (r : ℕ) (hr : r + 1 < C.length), pm' (C[r]'(by omega)) = pm (C[r + 1]'hr) := by
          intro r hr; change pm (π C[r]) = pm C[r + 1]
          rw [listCycPerm_getElem C hC_nd hC_ne r (by omega)]
          have hmodlt : (r + 1) % C.length = r + 1 := Nat.mod_eq_of_lt hr
          simp only [hmodlt]
        have hQ'_hd : ∀ h : 0 < Q'.length, H.adj x (pm' Q'[0]) := by
          intro _
          by_cases hj0 : 0 < j
          · rw [(hQ'_get 0 (by omega)).1 hj0, hpm'_notC _ (hQ1_take_notC 0 hj0)]; exact hQ1hd hQ1pos
          · have hjz : j = 0 := by omega
            by_cases hi0 : 0 < i
            · rw [(hQ'_get 0 (by omega)).2.1 (by omega) (by omega)]
              simp only [show j + i - 1 - 0 = i - 1 by omega]
              have heq : P_int[i - 1]'(by omega) = C[i]'(by omega) := ((hC_get i (by omega)).2.1 (by omega) le_rfl).symm
              rw [heq, hpm'_C_prev i (by omega), (hC_get (i + 1) (by omega)).2.2 (by omega)]
              simp only [show j + (i + 1) - i - 1 = 0 by omega]; exact hQ1hd hQ1pos
            · have hiz : i = 0 := by omega
              rw [(hQ'_get 0 (by omega)).2.2 (by omega)]
              have heq : w = C[0]'(by omega) := ((hC_get 0 (by omega)).1 rfl).symm
              rw [heq, hpm'_C_prev 0 (by omega), (hC_get 1 (by omega)).2.2 (by omega)]
              simp only [show j + 1 - i - 1 = 0 by omega]; exact hQ1hd hQ1pos
        have hQ'_ed : ∀ r (hr : r + 1 < Q'.length), H.adj (Q'[r]'(by omega)) (pm' Q'[r + 1]) := by
          intro r hr
          by_cases hr1 : r + 1 < j
          · rw [(hQ'_get r (by omega)).1 (by omega), (hQ'_get (r + 1) hr).1 hr1,
                hpm'_notC _ (hQ1_take_notC (r + 1) hr1)]
            exact hQ1ed r (by omega)
          · by_cases hreq : r + 1 = j
            · rw [(hQ'_get r (by omega)).1 (by omega)]
              by_cases hi0 : 0 < i
              · rw [(hQ'_get (r + 1) hr).2.1 (by omega) (by omega)]
                simp only [show j + i - 1 - (r + 1) = i - 1 by omega]
                have heq : P_int[i - 1]'(by omega) = C[i]'(by omega) := ((hC_get i (by omega)).2.1 (by omega) le_rfl).symm
                rw [heq, hpm'_C_prev i (by omega), (hC_get (i + 1) (by omega)).2.2 (by omega)]
                simp only [show j + (i + 1) - i - 1 = r + 1 by omega]; exact hQ1ed r (by omega)
              · rw [(hQ'_get (r + 1) hr).2.2 (by omega)]
                have heq : w = C[0]'(by omega) := ((hC_get 0 (by omega)).1 rfl).symm
                rw [heq, hpm'_C_prev 0 (by omega), (hC_get 1 (by omega)).2.2 (by omega)]
                simp only [show j + 1 - i - 1 = r + 1 by omega]; exact hQ1ed r (by omega)
            · by_cases hr2 : r + 1 < j + i
              · rw [(hQ'_get r (by omega)).2.1 (by omega) (by omega), (hQ'_get (r + 1) hr).2.1 (by omega) hr2]
                let s := j + i - 1 - (r + 1)
                have hs_eq : P_int[s]'(by omega) = C[s + 1]'(by omega) := ((hC_get (s + 1) (by omega)).2.1 (by omega) (by omega)).symm
                simp only [show j + i - 1 - (r + 1) = s from rfl]
                rw [hs_eq, hpm'_C_prev (s + 1) (by omega),
                    (hC_get (s + 2) (by omega)).2.1 (by omega) (by omega)]
                simp only [show s + 2 - 1 = j + i - 1 - r by omega]; exact hpm _
              · have hri : r + 1 = j + i := by omega
                rw [(hQ'_get r (by omega)).2.1 (by omega) (by omega), (hQ'_get (r + 1) hr).2.2 hri]
                simp only [show j + i - 1 - r = 0 by omega]
                have heq : w = C[0]'(by omega) := ((hC_get 0 (by omega)).1 rfl).symm
                rw [heq, hpm'_C_prev 0 (by omega), (hC_get 1 (by omega)).2.1 (by omega) (by omega)]
                exact hpm _
        have hQ'_lt : ∀ h : 0 < Q'.length, H.adj (Q'[Q'.length - 1]'(by omega)) y := by
          intro _; rw [(hQ'_get (Q'.length - 1) (by omega)).2.2 (by omega), ← hpm_w]; exact hpm w
        let P1 := (Q₁.drop k).dropLast.reverse
        let P2 := P_int.drop (m + 1)
        let P' := P1 ++ P2
        have hP1_len : P1.length = Q₁.length - 1 - k := by simp [P1]; omega
        have hP2_len : P2.length = P_int.length - (m + 1) := by simp [P2]
        have hP'_len : P'.length = (Q₁.length - 1 - k) + (P_int.length - (m + 1)) := by simp [P', hP1_len, hP2_len]
        have hP1_get : ∀ (r : ℕ) (hr : r < P1.length), P1[r] = Q₁[Q₁.length - 2 - r]'(by omega) := by
          intro r hr
          simp only [P1, List.getElem_reverse, List.getElem_dropLast, List.getElem_drop,
            List.length_dropLast, List.length_drop]
          congr 1; omega
        have hP2_get : ∀ (r : ℕ) (hr : r < P2.length), P2[r] = P_int[m + 1 + r]'(by omega) := by
          intro r hr; simp only [P2, List.getElem_drop]
        have hP2_notC : ∀ u ∈ P2, u ∉ C := by
          intro u hu hC
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hu
          rw [hP2_get r hr] at hC
          rcases List.mem_cons.mp hC with h1 | h2
          · exact (hPav _ (List.getElem_mem (by omega))).2 h1
          · rw [List.mem_append] at h2
            rcases h2 with h2 | h2
            · obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem h2
              simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt), List.getElem_take] at hs hs_eq
              have := (List.Nodup.getElem_inj_iff hPnd).mp hs_eq; omega
            · exact hm_max (m + 1 + r) (by omega) (by omega) h2
        have hP'_nd : P'.Nodup := by
          refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (hQ1nd.drop.sublist (List.dropLast_sublist _)), hPnd.drop, ?_⟩
          intro a ha b hb hab
          have ha' : a ∈ Q₁.drop k := List.mem_of_mem_dropLast (List.mem_reverse.mp ha)
          have haC : a ∈ C := List.mem_cons_of_mem w (List.mem_append_right _ (by
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha'
            simp only [List.length_drop, List.getElem_drop] at hr ⊢
            rw [List.mem_iff_getElem]
            exact ⟨k - j + r, by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩))
          exact hP2_notC b hb (hab ▸ haC)
        have hP'_av : ∀ u ∈ P', u ≠ x ∧ u ≠ pm'.symm y := by
          rw [hw'_eq]; intro u hu
          rw [List.mem_append] at hu
          rcases hu with h1 | h2
          · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h1
            rw [hP1_get r hr]
            refine ⟨(hQ1av _ (List.getElem_mem (by omega))).1, fun heq ↦ ?_⟩
            have := (List.Nodup.getElem_inj_iff hQ1nd).mp heq; omega
          · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h2
            rw [hP2_get r hr]
            refine ⟨(hPav _ (List.getElem_mem (by omega))).1, fun heq ↦ ?_⟩
            have hw'C : w' ∈ C := List.mem_cons_of_mem w (List.mem_append_right _ (by
              rw [List.mem_iff_getElem]
              refine ⟨Q₁.length - 1 - j, by simp; omega, ?_⟩
              simp only [List.getElem_drop, w']; congr 1; omega))
            exact hP2_notC (P_int[m + 1 + r]'(by omega)) (by rw [← hP2_get r hr]; exact List.getElem_mem hr)
              (heq.symm ▸ hw'C)
        have hQ1_C_step : ∀ (t : ℕ) (ht : j ≤ t) (ht2 : t + 1 < Q₁.length),
            pm' (Q₁[t]'(by omega)) = pm (Q₁[t + 1]'ht2) := by
          intro t ht ht2
          have heq : Q₁[t]'(by omega) = C[t - j + i + 1]'(by omega) := by
            rw [(hC_get (t - j + i + 1) (by omega)).2.2 (by omega)]; congr 1; omega
          rw [heq, hpm'_C_prev (t - j + i + 1) (by omega), (hC_get (t - j + i + 2) (by omega)).2.2 (by omega)]
          congr 2; omega
        have hP'_0 : P' = [] → H.adj (pm'.symm y) (pm' x) := by
          intro hnil
          have hlen0 : P'.length = 0 := by simp [hnil]
          have hk_end : k = Q₁.length - 1 := by omega
          have hm_end : m = P_int.length - 1 := by omega
          rw [hw'_eq, hpm'_notC x hx_notC]
          have : w' = P_int[P_int.length - 1]'(by omega) := by
            dsimp [w']; simp only [← hk_end, hm_eq, hm_end]
          rw [this]; exact hPlt (by omega)
        have hP'_hd : ∀ h : 0 < P'.length, H.adj (pm'.symm y) (pm' P'[0]) := by
          intro hpos; rw [hw'_eq]
          by_cases hP1pos : 0 < P1.length
          · rw [List.getElem_append_left hP1pos, hP1_get 0 hP1pos]
            simp only [Nat.sub_zero, hQ1_C_step (Q₁.length - 2) (by omega) (by omega)]
            simpa [w', show Q₁.length - 2 + 1 = Q₁.length - 1 by omega] using hpm w'
          · have hk_end : k = Q₁.length - 1 := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [show 0 - P1.length = 0 by omega, hP2_get 0 (by omega)]
            rw [hpm'_notC _ (hP2_notC _ (by rw [← hP2_get 0 (by omega)]; exact List.getElem_mem (by omega)))]
            have : w' = P_int[m]'(by omega) := by dsimp [w']; simp only [← hk_end, hm_eq]
            rw [this]; exact hPed m (by omega)
        have hP'_ed : ∀ r (hr : r + 1 < P'.length), H.adj (P'[r]'(by omega)) (pm' P'[r + 1]) := by
          intro r hr
          by_cases hr1 : r + 1 < P1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hr1,
                hP1_get r (by omega), hP1_get (r + 1) hr1,
                hQ1_C_step (Q₁.length - 2 - (r + 1)) (by omega) (by omega)]
            simpa [show Q₁.length - 2 - (r + 1) + 1 = Q₁.length - 2 - r by omega] using hpm _
          · by_cases hreq : r + 1 = P1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                  hP1_get r (by omega)]
              simp only [show r + 1 - P1.length = 0 by omega, hP2_get 0 (by omega)]
              rw [hpm'_notC _ (hP2_notC _ (by rw [← hP2_get 0 (by omega)]; exact List.getElem_mem (by omega)))]
              have : Q₁[Q₁.length - 2 - r]'(by omega) = P_int[m]'(by omega) := by
                simp only [show Q₁.length - 2 - r = k by omega, hm_eq]
              rw [this]; exact hPed m (by omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                  hP2_get (r - P1.length) (by omega), hP2_get (r + 1 - P1.length) (by omega),
                  hpm'_notC _ (hP2_notC _ (by rw [← hP2_get (r + 1 - P1.length) (by omega)]; exact List.getElem_mem (by omega)))]
              simpa [show m + 1 + (r - P1.length) + 1 = m + 1 + (r + 1 - P1.length) by omega]
                using hPed (m + 1 + (r - P1.length)) (by omega)
        have hP'_lt : ∀ h : 0 < P'.length, H.adj (P'[P'.length - 1]'(by omega)) (pm' x) := by
          intro hpos; rw [hpm'_notC x hx_notC]
          by_cases hP2pos : 0 < P2.length
          · rw [List.getElem_append_right (by omega), hP2_get (P'.length - 1 - P1.length) (by omega)]
            simpa [show m + 1 + (P'.length - 1 - P1.length) = P_int.length - 1 by omega] using hPlt (by omega)
          · have hm_end : m = P_int.length - 1 := by omega
            rw [List.getElem_append_left (by omega), hP1_get (P'.length - 1) (by omega)]
            have : Q₁[Q₁.length - 2 - (P'.length - 1)]'(by omega) = P_int[P_int.length - 1]'(by omega) := by
              simp only [show Q₁.length - 2 - (P'.length - 1) = k by omega, hm_eq, hm_end]
            rw [this]; exact hPlt (by omega)
        have hR1_av' : ∀ u ∈ R₁, u ≠ x ∧ u ≠ pm'.symm y := by
          rw [hw'_eq]; intro u hu
          exact ⟨(hR1av u hu).1, fun h ↦ hQ1R1 w' (List.getElem_mem (by omega)) (h ▸ hu)⟩
        have hN_lt : P'.length + Q'.length + R₁.length < N := by omega
        exact ih (P'.length + Q'.length + R₁.length) hN_lt pm' hpm' P' Q' R₁ rfl
          hP'_nd hQ'_nd hR1nd hP'_av hQ'_av hR1_av' hQ'_R1
          hP'_0 hP'_hd hP'_ed hP'_lt (by omega) hQ'_hd hQ'_ed hQ'_lt
          hR1pos (fun _ ↦ by rw [hpm'_notC _ (hR1_notC _ (List.getElem_mem hR1pos))]; exact hR1hd hR1pos)
          (fun r hr ↦ by rw [hpm'_notC _ (hR1_notC _ (List.getElem_mem hr))]; exact hR1ed r hr)
          hR1lt
      rcases hi_hit with hQ | hR
      · exact hstep_Q Q_int R_int hN hQnd hRnd hQav hRav hQR hQpos hQhd hQed hQlt hRpos hRhd hRed hRlt hQ hi_min
      · exact hstep_Q R_int Q_int (by omega) hRnd hQnd hRav hQav (fun u hu hq ↦ hQR u hq hu)
          hRpos hRhd hRed hRlt hQpos hQhd hQed hQlt hR (fun r hr ↦ ⟨(hi_min r hr).2, (hi_min r hr).1⟩)

/-- **McCuaig Lemma 50/51:** Every brace H (4 ≤ |U|) has a well-fitted (x, y)-3-fan
for any x : U, y : W (adjacent or nonadjacent). -/
theorem exists_wellFitted_threeFan {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (x : U) (y : W) :
    Nonempty (WellFittedThreeFan H x y) := by
  classical
  have hcard : Fintype.card U = Fintype.card W := hbr.1
  by_cases hxy : H.adj x y
  · let V := {u : U // u ≠ x}
    let W' := {w : W // w ≠ y}
    have hV : Fintype.card V = Fintype.card U - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hW' : Fintype.card W' = Fintype.card W - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    let t : V → Finset W' := fun u ↦ Finset.univ.filter (fun w : W' ↦ H.adj u.1 w.1)
    have hhall : ∀ S : Finset V, S.card ≤ (S.biUnion t).card := by
      intro S
      have hbi : S.biUnion t = Finset.univ.filter (fun w : W' ↦ ∃ u ∈ S, H.adj u.1 w.1) := by
        ext w; simp [t]
      rw [hbi]
      by_cases hSe : S.Nonempty
      · by_cases hSle : S.card + 2 ≤ Fintype.card U
        · have hbrS : S.card + 2 ≤ (nbrU H (S.image Subtype.val)).card := by
            have h := hbr.2 (S.image Subtype.val) (hSe.image _) (by rw [Finset.card_image_of_injective S Subtype.val_injective]; exact hSle)
            rw [Finset.card_image_of_injective S Subtype.val_injective] at h; exact h
          have hsub : nbrU H (S.image Subtype.val) ⊆ insert y ((Finset.univ.filter (fun w : W' ↦ ∃ u ∈ S, H.adj u.1 w.1)).image Subtype.val) := by
            intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
            rcases Finset.mem_image.mp hu with ⟨u', hu'S, rfl⟩
            by_cases hwy : w = y
            · subst hwy; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w, hwy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u', hu'S, huw⟩, rfl⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle; omega
        · have hSc : S.card ≤ Fintype.card V := Finset.card_le_univ S
          have hSeq : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
          subst hSeq
          have hfull : Finset.univ.filter (fun w : W' ↦ ∃ u ∈ (Finset.univ : Finset V), H.adj u.1 w.1) = Finset.univ := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hNw : 3 ≤ (nbrU H.dual {w.1}).card := (isBrace_dual hbr).2 {w.1} (Finset.singleton_nonempty _) (by simp; omega)
            rcases Finset.one_lt_card.mp (show 1 < (nbrU H.dual {w.1}).card by omega) with ⟨u₁, hu₁, u₂, hu₂, hne⟩
            have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
            simp only [Finset.mem_singleton, exists_eq_left, BipGraph.dual] at h1 h2
            by_cases hu1x : u₁ = x
            · exact ⟨⟨u₂, fun h ↦ hne (hu1x.trans h.symm)⟩, h2⟩
            · exact ⟨⟨u₁, hu1x⟩, h1⟩
          rw [hfull, Finset.card_univ, Finset.card_univ]; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSe, Finset.card_empty]; exact Nat.zero_le _
    rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall with ⟨f, hf_inj, hf_adj⟩
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by omega⟩
    let pm' : V ≃ W' := Equiv.ofBijective f hf_bij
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
    have hpm : ∀ u, H.adj u (pm u) := fun u ↦ by
      by_cases h : u = x
      · subst h; simpa [pm] using hxy
      · simp only [pm, Equiv.coe_fn_mk, dite_eq_right h]
        exact (Finset.mem_filter.mp (hf_adj ⟨u, h⟩)).2
    have hpmx : pm x = y := by simp [pm]
    let E : V → V → Prop := fun u v ↦ H.adj u.1 (pm v.1)
    let Src : V → Prop := fun v ↦ H.adj x (pm v.1)
    let T : V → Prop := fun v ↦ H.adj v.1 y
    have hno_cut : ∀ (z : V) (S : Finset V), z ∉ S → (∀ v, Src v → v ≠ z → v ∈ S) →
        (∀ u ∈ S, ∀ v, E u v → v ∈ S ∨ v = z) → (∀ v ∈ S, ¬ T v) → False := by
      intro z S hzS hSrc hCl hAv
      by_cases hSle : S.card + 3 ≤ Fintype.card U
      · let SU : Finset U := insert x (S.image Subtype.val)
        have hx_not : x ∉ S.image Subtype.val := by intro h; rcases Finset.mem_image.mp h with ⟨v, _, hv⟩; exact v.2 hv
        have hSU_card : SU.card = S.card + 1 := by rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injective _ Subtype.val_injective]
        have hbrS : SU.card + 2 ≤ (nbrU H SU).card := hbr.2 SU (Finset.insert_nonempty _ _) (by omega)
        have hsub : nbrU H SU ⊆ (S.image (fun v ↦ pm v.1)) ∪ {y, pm z.1} := by
          intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
          by_cases hwy : w = y
          · exact Finset.mem_union_right _ (by simp [hwy])
          · let v : V := ⟨pm.symm w, fun h ↦ hwy (by rw [← hpmx, ← h, pm.apply_symm_apply])⟩
            have hv_pm : pm v.1 = w := pm.apply_symm_apply w
            by_cases hvz : v = z
            · exact Finset.mem_union_right _ (by simp [← hv_pm, hvz])
            · apply Finset.mem_union_left
              have hvS : v ∈ S := by
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact hSrc v (by dsimp [Src]; rwa [hv_pm]) hvz
                · rcases Finset.mem_image.mp hu' with ⟨u', hu'S, rfl⟩
                  exact (hCl u' hu'S v (by dsimp [E]; rwa [hv_pm])).resolve_right hvz
              exact Finset.mem_image.mpr ⟨v, hvS, hv_pm⟩
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hle1 : (S.image (fun v ↦ pm v.1)).card ≤ S.card := Finset.card_image_le
        have hle2 : ({y, pm z.1} : Finset W).card ≤ 2 := Finset.card_le_two
        omega
      · have hSeq : S = Finset.univ.erase z := by
          apply Finset.eq_of_subset_of_card_le
          · intro v hv; exact Finset.mem_erase.mpr ⟨fun h ↦ hzS (h ▸ hv), Finset.mem_univ _⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
        have hNw : 3 ≤ (nbrU H.dual {y}).card := (isBrace_dual hbr).2 {y} (Finset.singleton_nonempty _) (by simp; omega)
        have hsub : nbrU H.dual {y} ⊆ ({x, z.1} : Finset U) := by
          intro u hu
          have huy : H.adj u y := by
            have := (Finset.mem_filter.mp hu).2
            simpa [BipGraph.dual] using this
          by_cases hux : u = x
          · simp [hux]
          · by_cases huz : u = z.1
            · simp [huz]
            · exfalso
              have hmem : (⟨u, hux⟩ : V) ∈ S := by rw [hSeq]; exact Finset.mem_erase.mpr ⟨fun h ↦ huz (congrArg Subtype.val h), Finset.mem_univ _⟩
              exact hAv ⟨u, hux⟩ hmem huy
        have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
    have hno_0cut : ∀ S : Finset V, (∀ v, Src v → v ∈ S) → (∀ u ∈ S, ∀ v, E u v → v ∈ S) → (∀ v ∈ S, ¬ T v) → False := by
      intro S hSrc hCl hAv
      by_cases hfull : S = Finset.univ
      · have hNw : 3 ≤ (nbrU H.dual {y}).card := (isBrace_dual hbr).2 {y} (Finset.singleton_nonempty _) (by simp; omega)
        have hsub : nbrU H.dual {y} ⊆ ({x} : Finset U) := by
          intro u hu
          have huy : H.adj u y := by simpa [BipGraph.dual] using (Finset.mem_filter.mp hu).2
          by_contra hux; exact hAv ⟨u, by simpa using hux⟩ (by rw [hfull]; exact Finset.mem_univ _) huy
        have hle : (nbrU H.dual {y}).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      · obtain ⟨z, hz⟩ : ∃ z : V, z ∉ S := by
          by_contra hall; push Not at hall; exact hfull (Finset.eq_univ_iff_forall.mpr hall)
        exact hno_cut z S hz (fun v hv _ ↦ hSrc v hv) (fun u hu v huv ↦ Or.inl (hCl u hu v huv)) hAv
    rcases exists_two_disjoint_dpaths_or_cut E Src T T with
      ⟨La, Lb, hane, hand, hahd, halt, haed, hbne, hbnd, hbhd, hblt, hbed, hdisj⟩ |
      ⟨S, hSrc, hCl, hAv⟩ | ⟨S, hSrc, hCl, hAv⟩ | ⟨z, S, hzS, hSrc, hCl, hAv⟩
    · refine ⟨{
        pm := pm, hpm := hpm
        P_int := [], Q_int := La.map Subtype.val, R_int := Lb.map Subtype.val
        hP_nd := List.nodup_nil, hQ_nd := hand.map Subtype.val_injective, hR_nd := hbnd.map Subtype.val_injective
        hP_av := fun _ h ↦ (nomatch h)
        hQ_av := fun u hu ↦ by
          rcases List.mem_map.mp hu with ⟨v, _, rfl⟩
          exact ⟨v.2, fun h ↦ v.2 (h.trans (by rw [← hpmx, pm.symm_apply_apply]))⟩
        hR_av := fun u hu ↦ by
          rcases List.mem_map.mp hu with ⟨v, _, rfl⟩
          exact ⟨v.2, fun h ↦ v.2 (h.trans (by rw [← hpmx, pm.symm_apply_apply]))⟩
        hPQ := fun _ h ↦ (nomatch h), hPR := fun _ h ↦ (nomatch h)
        hQR := fun u hu1 hu2 ↦ by
          rcases List.mem_map.mp hu1 with ⟨v1, hv1, rfl⟩
          rcases List.mem_map.mp hu2 with ⟨v2, hv2, heq⟩
          exact hdisj v1 hv1 (Subtype.ext heq.symm ▸ hv2)
        hP_spec := Or.inl ⟨hpmx, rfl⟩
        hQ_spec := ⟨fun _ ↦ hxy,
          fun _ ↦ by simpa [List.head_eq_getElem_zero hane] using hahd hane,
          fun i hi ↦ by simp only [List.getElem_map]; exact haed i (by simpa using hi),
          fun _ ↦ by simp only [List.length_map, List.getElem_map]; simpa [List.getLast_eq_getElem hane] using halt hane⟩
        hR_spec := ⟨fun _ ↦ hxy,
          fun _ ↦ by simpa [List.head_eq_getElem_zero hbne] using hbhd hbne,
          fun i hi ↦ by simp only [List.getElem_map]; exact hbed i (by simpa using hi),
          fun _ ↦ by simp only [List.length_map, List.getElem_map]; simpa [List.getLast_eq_getElem hbne] using hblt hbne⟩ }⟩
    · exact False.elim (hno_0cut S hSrc hCl hAv)
    · exact False.elim (hno_0cut S hSrc hCl hAv)
    · exact False.elim (hno_cut z S hzS hSrc hCl (fun v hv ↦ (hAv v hv).1))
  · let t0 : U → Finset W := fun u ↦ Finset.univ.filter (fun w : W ↦ H.adj u w)
    have hhall0 : ∀ S : Finset U, S.card ≤ (S.biUnion t0).card := by
      intro S
      have hbi : S.biUnion t0 = nbrU H S := by ext w; simp [t0, nbrU]
      rw [hbi]
      by_cases hSe : S.Nonempty
      · by_cases hSle : S.card + 2 ≤ Fintype.card U
        · have h1 : S.card + 2 ≤ (nbrU H S).card := hbr.2 S hSe hSle; omega
        · by_cases hfull : S = Finset.univ
          · subst hfull
            have hallW : nbrU H Finset.univ = Finset.univ := by
              ext w; simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have hNw : 3 ≤ (nbrU H.dual {w}).card := (isBrace_dual hbr).2 {w} (Finset.singleton_nonempty _) (by simp; omega)
              rcases Finset.card_pos.mp (by omega : 0 < (nbrU H.dual {w}).card) with ⟨u, hu⟩
              exact ⟨u, by simpa [BipGraph.dual] using (Finset.mem_filter.mp hu).2⟩
            rw [hallW, Finset.card_univ, Finset.card_univ]; omega
          · have hSc : S.card ≤ Fintype.card U := Finset.card_le_univ S
            have hSlt : S.card < Fintype.card U := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
            have hS1 : S.card = Fintype.card U - 1 := by omega
            obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, u₀ ∉ S := by
              by_contra h; push Not at h; exact hfull (Finset.eq_univ_iff_forall.mpr h)
            have hallW : nbrU H S = Finset.univ := by
              ext w; simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have hNw : 3 ≤ (nbrU H.dual {w}).card := (isBrace_dual hbr).2 {w} (Finset.singleton_nonempty _) (by simp; omega)
              rcases Finset.one_lt_card.mp (by omega : 1 < (nbrU H.dual {w}).card) with ⟨u₁, hu₁, u₂, hu₂, hne⟩
              have h1 : H.adj u₁ w := by simpa [BipGraph.dual] using (Finset.mem_filter.mp hu₁).2
              have h2 : H.adj u₂ w := by simpa [BipGraph.dual] using (Finset.mem_filter.mp hu₂).2
              have hSeq : S = Finset.univ.erase u₀ := by
                apply Finset.eq_of_subset_of_card_le
                · intro u hu; exact Finset.mem_erase.mpr ⟨fun h ↦ hu₀ (h ▸ hu), Finset.mem_univ _⟩
                · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
              by_cases h10 : u₁ = u₀
              · exact ⟨u₂, by rw [hSeq]; exact Finset.mem_erase.mpr ⟨fun h ↦ hne (h10.trans h.symm), Finset.mem_univ _⟩, h2⟩
              · exact ⟨u₁, by rw [hSeq]; exact Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩, h1⟩
            rw [hallW, Finset.card_univ]; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSe, Finset.card_empty]; exact Nat.zero_le _
    rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t0).mp hhall0 with ⟨f0, hf0_inj, hf0_adj⟩
    let pm : U ≃ W := Equiv.ofBijective f0 ((Fintype.bijective_iff_injective_and_card f0).mpr ⟨hf0_inj, hcard⟩)
    have hpm : ∀ u, H.adj u (pm u) := fun u ↦ (Finset.mem_filter.mp (hf0_adj u)).2
    have hpmx_ne : pm x ≠ y := fun h ↦ hxy (h ▸ hpm x)
    let w := pm.symm y
    have hwx : w ≠ x := fun h ↦ hpmx_ne (by rw [← h, pm.apply_symm_apply])
    have hpm_w : pm w = y := pm.apply_symm_apply y
    obtain ⟨P, hPh, hPl⟩ := exists_dirPath_of_strictHall (strictHall_of_isBrace hbr h4) pm hpm w x
    have hP_len2 : 2 ≤ P.verts.length := by
      by_contra hlt
      have h1 : P.verts.length = 1 := by have := List.length_pos_of_ne_nil P.hne; omega
      have ha : P.verts[0]'(by omega) = w := by simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
      have hb : P.verts[0]'(by omega) = x := by
        have := hPl; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [h1] using this
      exact hwx (ha.symm.trans hb)
    let P_int : List U := P.verts.tail.dropLast
    have hP_int_len : P_int.length = P.verts.length - 2 := by simp only [P_int, List.length_dropLast, List.length_tail]; omega
    have hP_int_get : ∀ r (hr : r < P_int.length), P_int[r] = P.verts[r + 1]'(by omega) := by
      intro r hr; simp [P_int, List.getElem_dropLast, List.getElem_tail]
    let V := {u : U // u ≠ x ∧ u ≠ w}
    let E : V → V → Prop := fun u v ↦ H.adj u.1 (pm v.1)
    let Src : V → Prop := fun v ↦ H.adj x (pm v.1)
    let T : V → Prop := fun v ↦ H.adj v.1 y
    have hno_cut : ∀ (z : V) (S : Finset V), z ∉ S → (∀ v, Src v → v ≠ z → v ∈ S) →
        (∀ u ∈ S, ∀ v, E u v → v ∈ S ∨ v = z) → (∀ v ∈ S, ¬ T v) → False := by
      intro z S hzS hSrc hCl hAv
      let SU : Finset U := insert x (S.image Subtype.val)
      have hx_not : x ∉ S.image Subtype.val := by intro h; rcases Finset.mem_image.mp h with ⟨v, _, hv⟩; exact v.2.1 hv
      have hSU_card : SU.card = S.card + 1 := by rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injective _ Subtype.val_injective]
      have hV_card : Fintype.card V = Fintype.card U - 2 := by
        have h1 : Fintype.card V = (Finset.univ.filter (fun u : U ↦ u ≠ x ∧ u ≠ w)).card := Fintype.card_subtype _
        have h2 : Finset.univ.filter (fun u : U ↦ u ≠ x ∧ u ≠ w) = (Finset.univ.erase x).erase w := by
          ext u; simp [and_comm]
        rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      have hS_lt : S.card < Fintype.card V := by
        have hne_u : S ≠ Finset.univ := fun h ↦ hzS (h ▸ Finset.mem_univ z)
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
        simpa [Finset.card_univ] using this
      have hbrS : SU.card + 2 ≤ (nbrU H SU).card := hbr.2 SU (Finset.insert_nonempty _ _) (by omega)
      have hsub : nbrU H SU ⊆ (S.image (fun v ↦ pm v.1)) ∪ {pm x, pm z.1} := by
        intro wb hwb; rcases (Finset.mem_filter.mp hwb).2 with ⟨u, hu, huw⟩
        by_cases hwx' : wb = pm x
        · exact Finset.mem_union_right _ (by simp [hwx'])
        · by_cases hwy' : wb = y
          · subst hwy'; exfalso
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hxy huw
            · rcases Finset.mem_image.mp hu' with ⟨u', hu'S, rfl⟩; exact hAv u' hu'S huw
          · let v : V := ⟨pm.symm wb, fun h ↦ hwx' (by rw [← h, pm.apply_symm_apply]),
              fun h ↦ hwy' (by rw [← hpm_w, ← h, pm.apply_symm_apply])⟩
            have hv_pm : pm v.1 = wb := pm.apply_symm_apply wb
            by_cases hvz : v = z
            · exact Finset.mem_union_right _ (by simp [← hv_pm, hvz])
            · apply Finset.mem_union_left
              have hvS : v ∈ S := by
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact hSrc v (by dsimp [Src]; rwa [hv_pm]) hvz
                · rcases Finset.mem_image.mp hu' with ⟨u', hu'S, rfl⟩
                  exact (hCl u' hu'S v (by dsimp [E]; rwa [hv_pm])).resolve_right hvz
              exact Finset.mem_image.mpr ⟨v, hvS, hv_pm⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hle1 : (S.image (fun v ↦ pm v.1)).card ≤ S.card := Finset.card_image_le
      have hle2 : ({pm x, pm z.1} : Finset W).card ≤ 2 := Finset.card_le_two
      omega
    have hno_0cut : ∀ S : Finset V, (∀ v, Src v → v ∈ S) → (∀ u ∈ S, ∀ v, E u v → v ∈ S) → (∀ v ∈ S, ¬ T v) → False := by
      intro S hSrc hCl hAv
      by_cases hfull : S = Finset.univ
      · have hNw : 3 ≤ (nbrU H.dual {y}).card := (isBrace_dual hbr).2 {y} (Finset.singleton_nonempty _) (by simp; omega)
        have hsub : nbrU H.dual {y} ⊆ ({x, w} : Finset U) := by
          intro u hu
          have huy : H.adj u y := by simpa [BipGraph.dual] using (Finset.mem_filter.mp hu).2
          by_cases hux : u = x
          · simp [hux]
          · by_cases huw : u = w
            · simp [huw]
            · exfalso; exact hAv ⟨u, hux, huw⟩ (by rw [hfull]; exact Finset.mem_univ _) huy
        have hle := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      · obtain ⟨z, hz⟩ : ∃ z : V, z ∉ S := by
          by_contra hall; push Not at hall; exact hfull (Finset.eq_univ_iff_forall.mpr hall)
        exact hno_cut z S hz (fun v hv _ ↦ hSrc v hv) (fun u hu v huv ↦ Or.inl (hCl u hu v huv)) hAv
    rcases exists_two_disjoint_dpaths_or_cut E Src T T with
      ⟨La, Lb, hane, hand, hahd, halt, haed, hbne, hbnd, hbhd, hblt, hbed, hdisj⟩ |
      ⟨S, hSrc, hCl, hAv⟩ | ⟨S, hSrc, hCl, hAv⟩ | ⟨z, S, hzS, hSrc, hCl, hAv⟩
    · exact threeFan_nonadj_ind x y hxy (P_int.length + (La.map Subtype.val).length + (Lb.map Subtype.val).length) pm hpm
        P_int (La.map Subtype.val) (Lb.map Subtype.val) rfl
        (P.hnodup.tail.sublist (List.dropLast_sublist _)) (hand.map Subtype.val_injective) (hbnd.map Subtype.val_injective)
        (fun u hu ↦ by
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hu
          rw [hP_int_get r hr]
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
          · have hlast : P.verts[P.verts.length - 1]'(by omega) = x := by
              have := hPl; rw [DirPath.last, List.getLast_eq_getElem] at this; exact this
            have := (List.Nodup.getElem_inj_iff P.hnodup).mp (heq.trans hlast.symm); omega
          · have hfirst : P.verts[0]'(by omega) = w := by
              simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
            have := (List.Nodup.getElem_inj_iff P.hnodup).mp (heq.trans hfirst.symm); omega)
        (fun u hu ↦ by rcases List.mem_map.mp hu with ⟨v, _, rfl⟩; exact v.2)
        (fun u hu ↦ by rcases List.mem_map.mp hu with ⟨v, _, rfl⟩; exact v.2)
        (fun u hu1 hu2 ↦ by
          rcases List.mem_map.mp hu1 with ⟨v1, hv1, rfl⟩
          rcases List.mem_map.mp hu2 with ⟨v2, hv2, heq⟩
          exact hdisj v1 hv1 (Subtype.ext heq.symm ▸ hv2))
        (fun hnil ↦ by
          have hlen0 : P_int.length = 0 := by simp [hnil]
          have hlen2 : P.verts.length = 2 := by omega
          have h0 : P.verts[0]'(by omega) = w := by simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
          have h1 : P.verts[1]'(by omega) = x := by
            have := hPl; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [hlen2] using this
          simpa [h0, h1] using P.hstep 0 (by omega))
        (fun hpos ↦ by
          rw [hP_int_get 0 hpos]
          have h0 : P.verts[0]'(by omega) = w := by simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
          simpa [h0] using P.hstep 0 (by omega))
        (fun r hr ↦ by rw [hP_int_get r (by omega), hP_int_get (r + 1) hr]; exact P.hstep (r + 1) (by omega))
        (fun hpos ↦ by
          rw [hP_int_get (P_int.length - 1) (by omega)]
          have hlast : P.verts[P.verts.length - 1]'(by omega) = x := by
            have := hPl; rw [DirPath.last, List.getLast_eq_getElem] at this; exact this
          have := P.hstep (P.verts.length - 2) (by omega)
          simpa [show P.verts.length - 2 + 1 = P.verts.length - 1 by omega,
                 show P_int.length - 1 + 1 = P.verts.length - 2 by omega, hlast] using this)
        (by simp [List.length_pos_of_ne_nil hane])
        (fun _ ↦ by simp only [List.getElem_map]; simpa [List.head_eq_getElem_zero hane] using hahd hane)
        (fun r hr ↦ by simp only [List.getElem_map]; exact haed r (by simpa using hr))
        (fun _ ↦ by simp only [List.length_map, List.getElem_map]; simpa [List.getLast_eq_getElem hane] using halt hane)
        (by simp [List.length_pos_of_ne_nil hbne])
        (fun _ ↦ by simp only [List.getElem_map]; simpa [List.head_eq_getElem_zero hbne] using hbhd hbne)
        (fun r hr ↦ by simp only [List.getElem_map]; exact hbed r (by simpa using hr))
        (fun _ ↦ by simp only [List.length_map, List.getElem_map]; simpa [List.getLast_eq_getElem hbne] using hblt hbne)
    · exact False.elim (hno_0cut S hSrc hCl hAv)
    · exact False.elim (hno_0cut S hSrc hCl hAv)
    · exact False.elim (hno_cut z S hzS hSrc hCl (fun v hv ↦ (hAv v hv).1))

/-- **Jordan Curve Separation for any ZMod 2 cycle in a SphereBipMap:** -/
theorem sphereBipMap_cycle_separates {H : BipGraph U W} (M : SphereBipMap H)
    (hconn : IsBipConnected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (xC : SphereMap.Edge H → ZMod 2) (hxC : xC ∈ CycleSpace H) :
    ∃ S : M.F → ZMod 2,
      faceBdryMap M S = xC ∧
      (∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d))) ∧
      (∀ (B : Set (U ⊕ W)),
        (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B) →
        ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H B v₁ v₂ →
        ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ →
        S (M.faceOf d₁) = S (M.faceOf d₂)) := by
  have hmem : xC ∈ LinearMap.range (faceBdryMap M) := by
    rw [range_faceBdryMap_eq_cycleSpace M hconn]; exact hxC
  rcases hmem with ⟨S, hS⟩
  have hrev : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d)) := by
    intro d hd
    have he := congrFun hS d.edge
    rw [hd] at he
    change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 0 at he
    have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    cases hb : d.1.2 with
    | false =>
      have h1 : (⟨(d.1.1, false), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
      have h2' : (⟨(d.1.1, true), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
      rw [h1, h2'] at he; exact h2 _ _ he
    | true =>
      have h1 : (⟨(d.1.1, true), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
      have h2' : (⟨(d.1.1, false), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
      rw [h1, h2'] at he; exact (h2 _ _ he).symm
  refine ⟨S, hS, hrev, fun B hB ↦ ?_⟩
  have htail_avoid : ∀ {v : U ⊕ W}, v ∉ B → ∀ d₁ d₂ : Dart H,
      d₁.tail = v → d₂.tail = v → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro v hv d₁ d₂ h1 h2
    have hσ : ∀ d : Dart H, d.tail = v → S (M.faceOf (M.σ d)) = S (M.faceOf d) := by
      intro d hd
      have hzero : xC d.edge = 0 := by
        by_contra hne; exact hv (hd ▸ hB d hne)
      have hφ : M.σ d = M.φ (Dart.rev d) := by
        change M.σ d = M.σ (Dart.rev (Dart.rev d)); rw [Dart.rev_rev]
      rw [hφ, M.faceOf_φ, ← hrev d hzero]
    have hσ_iter : ∀ k (d : Dart H), d.tail = v → S (M.faceOf ((M.σ^[k]) d)) = S (M.faceOf d) := by
      intro k; induction k with
      | zero => intro d _; rfl
      | succ k ih =>
        intro d hd
        have htk : ((M.σ^[k]) d).tail = v := by
          clear ih; induction k with
          | zero => exact hd
          | succ k ihk => rw [Function.iterate_succ_apply', M.tail_σ, ihk]
        rw [Function.iterate_succ_apply', hσ _ htk, ih d hd]
    rcases M.σ_trans d₁ d₂ (h1.trans h2.symm) with ⟨k, rfl⟩
    exact (hσ_iter k d₁ h1).symm
  intro v₁ v₂ hr
  induction hr with
  | refl hv =>
    intro d₁ d₂ h1 h2; exact htail_avoid hv d₁ d₂ h1 h2
  | @stepU u w hr hadj hw ih =>
    intro d₁ d₂ h1 h2
    let duw : Dart H := ⟨((u, w), false), hadj⟩
    have hdu : duw.tail = Sum.inl u := rfl
    have hdw : (Dart.rev duw).tail = Sum.inr w := rfl
    have hzero : xC duw.edge = 0 := by
      by_contra hne
      have : (Dart.rev duw).edge = duw.edge := rfl
      exact hw (hdw ▸ hB (Dart.rev duw) (by rwa [this]))
    calc S (M.faceOf d₁) = S (M.faceOf duw) := ih d₁ duw h1 hdu
      _ = S (M.faceOf (Dart.rev duw)) := hrev duw hzero
      _ = S (M.faceOf d₂) := htail_avoid hw (Dart.rev duw) d₂ hdw h2
  | @stepW u w hr hadj hu ih =>
    intro d₁ d₂ h1 h2
    let dwu : Dart H := ⟨((u, w), true), hadj⟩
    have hdw : dwu.tail = Sum.inr w := rfl
    have hdu : (Dart.rev dwu).tail = Sum.inl u := rfl
    have hzero : xC dwu.edge = 0 := by
      by_contra hne
      have : (Dart.rev dwu).edge = dwu.edge := rfl
      exact hu (hdu ▸ hB (Dart.rev dwu) (by rwa [this]))
    calc S (M.faceOf d₁) = S (M.faceOf dwu) := ih d₁ dwu h1 hdw
      _ = S (M.faceOf (Dart.rev dwu)) := hrev dwu hzero
      _ = S (M.faceOf d₂) := htail_avoid hu (Dart.rev dwu) d₂ hdu h2


/-! ### Chunk 3: Wiring Case 3 (Separable + Two-Shared + O2) → Case B → hbicW_strong_of_o2 -/

/-- Helper: cyclic arc correspondence between Fin m and inCyclicArc M'.σ. -/
private lemma inFinArc_to_inCyclicArc {H : BipGraph U W} (M' : SphereBipMap H)
    {d_v1 : Dart H} {m : ℕ} (_hm : 3 ≤ m)
    (hσ_per : (M'.σ^[m]) d_v1 = d_v1)
    (hσ_min : ∀ r, 0 < r → r < m → (M'.σ^[r]) d_v1 ≠ d_v1)
    (a b r : Fin m) (_hab : a ≠ b) (harc : inFinArc m a b r) :
    inCyclicArc M'.σ ((M'.σ^[a.val]) d_v1) ((M'.σ^[b.val]) d_v1) ((M'.σ^[r.val]) d_v1) := by
  have hmod_ne : ∀ x y : ℕ, x < m → y < m → x ≠ y → (M'.σ^[x]) d_v1 ≠ (M'.σ^[y]) d_v1 := by
    intro x y hx hy hne heq
    wlog hlt : x < y generalizing x y
    · exact this y x hy hx hne.symm heq.symm (by omega)
    have h1 : (M'.σ^[x]) ((M'.σ^[y - x]) d_v1) = (M'.σ^[x]) d_v1 := by
      rw [← Function.iterate_add_apply, show x + (y - x) = y by omega]; exact heq.symm
    exact hσ_min (y - x) (by omega) (by omega) ((M'.σ ^ x).injective h1)
  rcases harc with ⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩
  · refine ⟨r.val - a.val, by rw [← Function.iterate_add_apply, show r.val - a.val + a.val = r.val by omega], fun i hi heq ↦ ?_⟩
    rw [← Function.iterate_add_apply] at heq
    exact hmod_ne (i + a.val) b.val (by omega) b.isLt (by omega) heq
  · refine ⟨r.val - a.val, by rw [← Function.iterate_add_apply, show r.val - a.val + a.val = r.val by omega], fun i hi heq ↦ ?_⟩
    rw [← Function.iterate_add_apply] at heq
    exact hmod_ne (i + a.val) b.val (by omega) b.isLt (by omega) heq
  · refine ⟨m - a.val + r.val, ?_, fun i hi heq ↦ ?_⟩
    · rw [← Function.iterate_add_apply, show m - a.val + r.val + a.val = r.val + m by omega,
          Function.iterate_add_apply, hσ_per]
    · rw [← Function.iterate_add_apply] at heq
      by_cases hlt : i + a.val < m
      · exact hmod_ne (i + a.val) b.val hlt b.isLt (by omega) heq
      · rw [show i + a.val = (i + a.val - m) + m by omega, Function.iterate_add_apply, hσ_per] at heq
        exact hmod_ne (i + a.val - m) b.val (by omega) b.isLt (by omega) heq

/-- **Case 3 reduction to Subcase 3b-(O2):**
If H = bicontractW (G - u₀w₀) w₀ u₁ u₂ admits a SphereBipMap M' in which v₁ and v₀ share NO face,
then either False follows immediately from Subcase 3a (separable) or Subcase 3b-(O1) (two shared neighbors),
or we land in Subcase 3b-(O2) (4 strictly alternating darts around v₁ in M'). -/
theorem hbicW_caseB_not_cofacing_of_o2
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hnot_cof : ∀ d₁ d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      M'.faceOf d₁ = M'.faceOf d₀ →
      d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩ →
      d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ → False)
    (hO2 : ∀ (u₁' u₂' : U) (hdeg' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
      (hHbr' : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').IsBrace)
      (M'' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (_hnc : ∀ d₁ d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'),
        M''.faceOf d₁ = M''.faceOf d₀ →
        d₁.tail = Sum.inl ⟨u₁', hdeg'.1⟩ →
        d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg').2⟩ → False)
      (d_v1 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (_hd1 : d_v1.tail = Sum.inl ⟨u₁', hdeg'.1⟩)
      (m : ℕ) (_hm : 4 ≤ m)
      (_hper : (M''.σ^[m]) d_v1 = d_v1)
      (_hmin : ∀ r, 0 < r → r < m → (M''.σ^[r]) d_v1 ≠ d_v1)
      (a b c d : Fin m), a.val < b.val → b.val < c.val → c.val < d.val →
      G.adj u₁' ((M''.σ^[a.val]) d_v1).1.1.2.1 →
      G.adj u₂' ((M''.σ^[b.val]) d_v1).1.1.2.1 →
      G.adj u₁' ((M''.σ^[c.val]) d_v1).1.1.2.1 →
      G.adj u₂' ((M''.σ^[d.val]) d_v1).1.1.2.1 → False) :
    False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hu01 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu02 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  have hu12 : u₁ ≠ u₂ := hdeg.1
  have h4_H : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  have hdeg_v1 : 3 ≤ (nbrU H {v₁}).card := hHbr.2 {v₁} (Finset.singleton_nonempty _) (by simp; omega)
  rcases Finset.card_pos.mp (by omega : 0 < (nbrU H {v₁}).card) with ⟨w_init, hw_init⟩
  have hadj_init : H.adj v₁ w_init := by simpa [nbrU] using (Finset.mem_filter.mp hw_init).2
  let d_v1 : Dart H := ⟨((v₁, w_init), false), hadj_init⟩
  have hd1_tail : d_v1.tail = Sum.inl v₁ := rfl
  let orbSet : Finset ℕ := (Finset.Icc 1 (Fintype.card (Dart H))).filter (fun k ↦ (M'.σ^[k]) d_v1 = d_v1)
  have horb_ne : orbSet.Nonempty := by
    have hfin : ∃ k, 0 < k ∧ k ≤ Fintype.card (Dart H) ∧ (M'.σ^[k]) d_v1 = d_v1 := by
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (Fintype.card (Dart H) + 1) ↦ (M'.σ^[k.val]) d_v1) (by dsimp [H]; simp)
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm heq.symm (by omega)
      refine ⟨j.val - i.val, by omega, by omega, ?_⟩
      apply (M'.σ ^ i.val).injective
      change (M'.σ^[i.val]) ((M'.σ^[j.val - i.val]) d_v1) = (M'.σ^[i.val]) d_v1
      rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]; exact heq.symm
    rcases hfin with ⟨k, hk0, hkle, hkeq⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, hkle⟩, hkeq⟩⟩
  let m := orbSet.min' horb_ne
  have hm_mem := Finset.mem_filter.mp (Finset.min'_mem orbSet horb_ne)
  have hm_pos : 0 < m := (Finset.mem_Icc.mp hm_mem.1).1
  have hσ_per : (M'.σ^[m]) d_v1 = d_v1 := hm_mem.2
  have hσ_min : ∀ r, 0 < r → r < m → (M'.σ^[r]) d_v1 ≠ d_v1 := by
    intro r hr0 hrm heq
    have hmem : r ∈ orbSet := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr0, by have := (Finset.mem_Icc.mp hm_mem.1).2; omega⟩, heq⟩
    exact absurd (Finset.min'_le orbSet r hmem) (not_le.mpr hrm)
  have hσ_surj : ∀ d : Dart H, d.tail = Sum.inl v₁ → ∃ r < m, (M'.σ^[r]) d_v1 = d := by
    intro d hd
    rcases M'.σ_trans d_v1 d (hd1_tail.trans hd.symm) with ⟨k, rfl⟩
    refine ⟨k % m, Nat.mod_lt k hm_pos, ?_⟩
    have hdiv : ∀ q r, (M'.σ^[r + m * q]) d_v1 = (M'.σ^[r]) d_v1 := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r; rw [show r + m * (q + 1) = (r + m * q) + m by ring, Function.iterate_add_apply, hσ_per, ih]
    rw [← hdiv (k / m) (k % m), Nat.mod_add_div]
  have hσ_tail : ∀ r, ((M'.σ^[r]) d_v1).tail = Sum.inl v₁ := fun r ↦ by
    induction r with | zero => exact hd1_tail | succ r ih => rw [Function.iterate_succ_apply', M'.tail_σ, ih]
  have hσ_dir : ∀ r, ((M'.σ^[r]) d_v1).dir = false := fun r ↦ by
    have ht := hσ_tail r
    rcases hd : (M'.σ^[r]) d_v1 with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
  let d_r : Fin m → Dart H := fun r ↦ (M'.σ^[r.val]) d_v1
  have hd_inj : Function.Injective (fun r : Fin m ↦ (d_r r).1.1.2) := by
    intro r₁ r₂ heq
    by_contra hne
    have hd_eq : d_r r₁ = d_r r₂ := by
      have h1 : (d_r r₁).tail = Sum.inl v₁ := hσ_tail r₁.val
      have h2 : (d_r r₂).tail = Sum.inl v₁ := hσ_tail r₂.val
      have hd1 : (d_r r₁).dir = false := hσ_dir r₁.val
      have hd2 : (d_r r₂).dir = false := hσ_dir r₂.val
      apply Subtype.ext; apply Prod.ext
      · apply Prod.ext
        · rcases x1 : (d_r r₁).1 with ⟨⟨u1', w1'⟩, b1⟩
          rcases x2 : (d_r r₂).1 with ⟨⟨u2', w2'⟩, b2⟩
          simp only [Dart.dir, x1, x2] at hd1 hd2; subst hd1; subst hd2
          simp only [Dart.tail, x1, x2, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at h1 h2
          exact h1.trans h2.symm
        · exact heq
      · exact hd1.trans hd2.symm
    have hlt_or : r₁.val < r₂.val ∨ r₂.val < r₁.val := by
      have : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have h1 : (M'.σ^[r₁.val]) ((M'.σ^[r₂.val - r₁.val]) d_v1) = (M'.σ^[r₁.val]) d_v1 := by
        rw [← Function.iterate_add_apply, show r₁.val + (r₂.val - r₁.val) = r₂.val by omega]; exact hd_eq.symm
      exact hσ_min (r₂.val - r₁.val) (by omega) (by omega) ((M'.σ ^ r₁.val).injective h1)
    · have h1 : (M'.σ^[r₂.val]) ((M'.σ^[r₁.val - r₂.val]) d_v1) = (M'.σ^[r₂.val]) d_v1 := by
        rw [← Function.iterate_add_apply, show r₂.val + (r₁.val - r₂.val) = r₁.val by omega]; exact hd_eq
      exact hσ_min (r₁.val - r₂.val) (by omega) (by omega) ((M'.σ ^ r₂.val).injective h1)
  have hm : 3 ≤ m := by
    have hsub : nbrU H {v₁} ⊆ Finset.univ.image (fun r : Fin m ↦ (d_r r).1.1.2) := by
      intro w hw
      have hadj_w : H.adj v₁ w := by simpa [nbrU] using (Finset.mem_filter.mp hw).2
      let dw : Dart H := ⟨((v₁, w), false), hadj_w⟩
      obtain ⟨r, hr, hreq⟩ := hσ_surj dw rfl
      exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, by dsimp [d_r]; rw [hreq]⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  let A₁ : Fin m → Prop := fun r ↦ G.adj u₁ (d_r r).1.1.2.1
  let A₂ : Fin m → Prop := fun r ↦ G.adj u₂ (d_r r).1.1.2.1
  have hcov : ∀ r : Fin m, A₁ r ∨ A₂ r := fun r ↦ by
    have ht : (d_r r).tail = Sum.inl v₁ := hσ_tail r.val
    have hdir : (d_r r).dir = false := hσ_dir r.val
    dsimp only [A₁, A₂]
    generalize hd : d_r r = dr at ht hdir ⊢
    rcases dr with ⟨⟨⟨u', w'⟩, b⟩, ha'⟩
    dsimp [Dart.dir] at hdir; subst hdir
    simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at ht; subst ht
    simp only [H, bicontractW, v₁, ↓reduceIte] at ha'
    rcases ha' with h1 | h2
    · exact Or.inl h1.1
    · exact Or.inr h2.1
  have hcard_u : ∀ (u' : U), (u' = u₁ ∨ u' = u₂) →
      2 ≤ (Finset.univ.filter (fun r : Fin m ↦ G.adj u' (d_r r).1.1.2.1)).card := by
    intro u' hu'
    have hNu : 3 ≤ (nbrU G {u'}).card := hGbr.2 {u'} (Finset.singleton_nonempty _) (by simp; omega)
    have hsub : (nbrU G {u'}).erase w₀ ⊆ (Finset.univ.filter (fun r : Fin m ↦ G.adj u' (d_r r).1.1.2.1)).image (fun r ↦ (d_r r).1.1.2.1) := by
      intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hw0, hwN⟩
      have hadj_w : G.adj u' w := by simpa [nbrU] using (Finset.mem_filter.mp hwN).2
      have hH_w : H.adj v₁ ⟨w, hw0⟩ := by
        simp only [H, bicontractW, v₁, ↓reduceIte]
        rcases hu' with rfl | rfl
        · exact Or.inl ⟨hadj_w, fun h ↦ hw0 h.2⟩
        · exact Or.inr ⟨hadj_w, fun h ↦ hw0 h.2⟩
      obtain ⟨r, hr, hreq⟩ := hσ_surj ⟨((v₁, ⟨w, hw0⟩), false), hH_w⟩ rfl
      refine Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp [d_r]; rw [hreq]; exact hadj_w
      · dsimp [d_r]; rw [hreq]
    have hle1 := Finset.pred_card_le_card_erase (s := nbrU G {u'}) (a := w₀)
    have hle2 := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  have hc1 : 2 ≤ (Finset.univ.filter A₁).card := hcard_u u₁ (Or.inl rfl)
  have hc2 : 2 ≤ (Finset.univ.filter A₂).card := hcard_u u₂ (Or.inr rfl)
  have hsep_helper : ∀ (u₁' u₂' : U) (hdeg' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
      (M'' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (hnc' : ∀ d₁ d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'),
        M''.faceOf d₁ = M''.faceOf d₀ →
        d₁.tail = Sum.inl ⟨u₁', hdeg'.1⟩ →
        d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg').2⟩ → False)
      (dv1 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (hdv1 : dv1.tail = Sum.inl ⟨u₁', hdeg'.1⟩)
      (hper' : (M''.σ^[m]) dv1 = dv1)
      (hmin' : ∀ r, 0 < r → r < m → (M''.σ^[r]) dv1 ≠ dv1)
      (hsurj' : ∀ d, d.tail = Sum.inl ⟨u₁', hdeg'.1⟩ → ∃ r < m, (M''.σ^[r]) dv1 = d)
      (a b : Fin m) (hab : a ≠ b)
      (h2_arc : ∀ r : Fin m, inFinArc m a b r ↔ G.adj u₂' ((M''.σ^[r.val]) dv1).1.1.2.1)
      (h1_arc : ∀ r : Fin m, G.adj u₁' ((M''.σ^[r.val]) dv1).1.1.2.1 →
        r ≠ prevFin m (by omega) b → ¬ inFinArc m a b r), False := by
    intro u₁' u₂' hdeg' M'' hnc' dv1 hdv1 hper' hmin' hsurj' a b hab h2_arc h1_arc
    let H' := bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'
    let da := (M''.σ^[a.val]) dv1
    let db := (M''.σ^[b.val]) dv1
    have htail_iter : ∀ r, ((M''.σ^[r]) dv1).tail = Sum.inl ⟨u₁', hdeg'.1⟩ := fun r ↦ by
      induction r with | zero => exact hdv1 | succ r ih => rw [Function.iterate_succ_apply', M''.tail_σ, ih]
    have hda_tail : da.tail = Sum.inl ⟨u₁', hdeg'.1⟩ := htail_iter a.val
    have hdb_tail : db.tail = Sum.inl ⟨u₁', hdeg'.1⟩ := htail_iter b.val
    have hdab_ne : da ≠ db := by
      intro heq
      have hlt_or : a.val < b.val ∨ b.val < a.val := by
        have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h); omega
      rcases hlt_or with hlt | hlt
      · have h1 : (M''.σ^[a.val]) ((M''.σ^[b.val - a.val]) dv1) = (M''.σ^[a.val]) dv1 := by
          rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega]; exact heq.symm
        exact hmin' (b.val - a.val) (by omega) (by omega) ((M''.σ ^ a.val).injective h1)
      · have h1 : (M''.σ^[b.val]) ((M''.σ^[a.val - b.val]) dv1) = (M''.σ^[b.val]) dv1 := by
          rw [← Function.iterate_add_apply, show b.val + (a.val - b.val) = a.val by omega]; exact heq
        exact hmin' (a.val - b.val) (by omega) (by omega) ((M''.σ ^ b.val).injective h1)
    have hprev_eq : M''.σ.symm db = (M''.σ^[(prevFin m (by omega) b).val]) dv1 := by
      apply M''.σ.injective; rw [Equiv.apply_symm_apply]
      dsimp only [db, prevFin]
      rw [← Function.iterate_succ_apply' M''.σ, Nat.succ_eq_add_one]
      by_cases hb0 : b.val = 0
      · have h1 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hb0, h1, show m - 1 + 1 = m by omega, hper']; rfl
      · have h1 : (b.val + m - 1) % m = b.val - 1 := by
          rw [show b.val + m - 1 = (b.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show b.val - 1 + 1 = b.val by omega]
    have hprev_in : inFinArc m a b (prevFin m (by omega) b) := by
      dsimp only [inFinArc, prevFin]
      by_cases hb0 : b.val = 0
      · have h1 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        right; refine ⟨by omega, Or.inl (by rw [hb0, h1]; omega)⟩
      · have h1 : (b.val + m - 1) % m = b.val - 1 := by
          rw [show b.val + m - 1 = (b.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        by_cases hlt : a.val < b.val
        · left; omega
        · right; refine ⟨by omega, Or.inr (by omega)⟩
    have hwk_u2 : G.adj u₂' (M''.σ.symm db).1.1.2.1 := by rw [hprev_eq]; exact (h2_arc _).mp hprev_in
    have hnot_arc : ∀ r : Fin m, ¬ inFinArc m a b r → inFinArc m b a r := by
      intro r hna; dsimp only [inFinArc] at hna ⊢
      have hne_val : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      by_cases hlt : a.val < b.val
      · right; refine ⟨hlt, ?_⟩
        by_cases h1 : b.val ≤ r.val
        · exact Or.inl h1
        · exact Or.inr (by by_contra hge; exact hna (Or.inl ⟨hlt, by omega, by omega⟩))
      · left; refine ⟨by omega, ?_, ?_⟩ <;> by_contra h <;> exact hna (Or.inr ⟨by omega, by omega⟩)
    exact hbicW_caseB_not_cofacing_sep h5 hGbr hpf hadj hdeg' M'' hnc' da db hda_tail hdb_tail hdab_ne hwk_u2
      (fun w hw h2 ↦ by
        have ha : H'.adj ⟨u₁', hdeg'.1⟩ ⟨w, hw⟩ := by
          simp only [H', bicontractW, ↓reduceIte]
          exact Or.inr ⟨h2, fun h ↦ hw h.2⟩
        let dw : Dart H' := ⟨((⟨u₁', hdeg'.1⟩, ⟨w, hw⟩), false), ha⟩
        obtain ⟨r, hr, hreq⟩ := hsurj' dw rfl
        refine ⟨ha, ?_⟩
        have h2r : G.adj u₂' ((M''.σ^[r]) dv1).1.1.2.1 := by rw [hreq]; exact h2
        simpa [da, db, hreq] using inFinArc_to_inCyclicArc M'' hm hper' hmin' a b ⟨r, hr⟩ hab ((h2_arc ⟨r, hr⟩).mpr h2r))
      (fun w hw h1 hne_wk ↦ by
        have ha : H'.adj ⟨u₁', hdeg'.1⟩ ⟨w, hw⟩ := by
          simp only [H', bicontractW, ↓reduceIte]
          exact Or.inl ⟨h1, fun h ↦ hw h.2⟩
        let dw : Dart H' := ⟨((⟨u₁', hdeg'.1⟩, ⟨w, hw⟩), false), ha⟩
        obtain ⟨r, hr, hreq⟩ := hsurj' dw rfl
        refine ⟨ha, ?_⟩
        have h1r : G.adj u₁' ((M''.σ^[r]) dv1).1.1.2.1 := by rw [hreq]; exact h1
        have hr_ne : (⟨r, hr⟩ : Fin m) ≠ prevFin m (by omega) b := fun heq ↦ hne_wk (by
          rw [hprev_eq, ← heq]; exact congrArg (fun d : Dart H' ↦ d.1.1.2.1) hreq.symm)
        simpa [da, db, hreq] using inFinArc_to_inCyclicArc M'' hm hper' hmin' b a ⟨r, hr⟩ hab.symm
          (hnot_arc ⟨r, hr⟩ (h1_arc ⟨r, hr⟩ h1r hr_ne)))
  have hdeg_sw : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
    ⟨hu12.symm, fun u ↦ by rw [hdeg.2 u, or_comm]⟩
  let H_sw := bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁
  let e_sw : BipGraph.Iso H H_sw := {
    eU := {
      toFun := fun x ↦ if hx : x.1 = u₁ then ⟨u₂, hdeg_sw.1⟩ else ⟨x.1, hx⟩
      invFun := fun y ↦ if hy : y.1 = u₂ then ⟨u₁, hu12⟩ else ⟨y.1, hy⟩
      left_inv := fun ⟨x, hx⟩ ↦ by by_cases h : x = u₁ <;> simp [h, hx, hu12.symm]
      right_inv := fun ⟨y, hy⟩ ↦ by by_cases h : y = u₂ <;> simp [h, hy, hu12]
    }
    eW := Equiv.refl _
    map_adj := fun ⟨x, hx⟩ ⟨w, hw⟩ ↦ by
      by_cases h : x = u₁
      · simp only [h, ↓reduceDIte, Equiv.coe_fn_mk, Equiv.refl_apply, H, H_sw, bicontractW, ↓reduceIte]
        exact or_comm
      · simp only [h, ↓reduceDIte, Equiv.coe_fn_mk, Equiv.refl_apply, H, H_sw, bicontractW, ↓reduceIte, hx]
  }
  have hHbr_sw : H_sw.IsBrace := isBrace_of_iso e_sw hHbr
  let M_sw : SphereBipMap H_sw := M'.ofIso e_sw
  let mapDart_sw : Dart H → Dart H_sw := fun d ↦
    ⟨((e_sw.eU d.1.1.1, e_sw.eW d.1.1.2), d.1.2), (e_sw.map_adj d.1.1.1 d.1.1.2).mpr d.2⟩
  have hmap_σ : ∀ r, (M_sw.σ^[r]) (mapDart_sw d_v1) = mapDart_sw ((M'.σ^[r]) d_v1) := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      apply Subtype.ext; dsimp [M_sw, SphereBipMap.ofIso, mapDart_sw]; simp
  have hmap_w : ∀ d, (mapDart_sw d).1.1.2.1 = d.1.1.2.1 := fun _ ↦ rfl
  have hsw_dv1_tail : (mapDart_sw d_v1).tail = Sum.inl ⟨u₂, hdeg_sw.1⟩ := by
    simp [mapDart_sw, d_v1, Dart.tail, e_sw, v₁]
  have hsw_per : (M_sw.σ^[m]) (mapDart_sw d_v1) = mapDart_sw d_v1 := by rw [hmap_σ, hσ_per]
  have hsw_min : ∀ r, 0 < r → r < m → (M_sw.σ^[r]) (mapDart_sw d_v1) ≠ mapDart_sw d_v1 := by
    intro r hr0 hrm h; rw [hmap_σ] at h
    apply hσ_min r hr0 hrm
    apply Subtype.ext; apply Prod.ext
    · exact Prod.ext (e_sw.eU.injective (congrArg (fun x ↦ x.1.1.1) h)) (congrArg (fun x ↦ x.1.1.2) h)
    · exact congrArg (fun x ↦ x.1.2) h
  have hsw_surj : ∀ d, d.tail = Sum.inl ⟨u₂, hdeg_sw.1⟩ → ∃ r < m, (M_sw.σ^[r]) (mapDart_sw d_v1) = d := by
    intro d hd
    let d' : Dart H := ⟨((e_sw.eU.symm d.1.1.1, e_sw.eW.symm d.1.1.2), d.1.2),
      (e_sw.map_adj (e_sw.eU.symm d.1.1.1) (e_sw.eW.symm d.1.1.2)).mp (by simpa using d.2)⟩
    have hd'_tail : d'.tail = Sum.inl v₁ := by
      rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at hd; cases b <;> simp [Dart.tail] at hd
      subst hd; simp [d', hd0, Dart.tail, e_sw, v₁]
    obtain ⟨r, hr_lt, hr_eq⟩ := hσ_surj d' hd'_tail
    refine ⟨r, hr_lt, ?_⟩
    rw [hmap_σ, hr_eq]; apply Subtype.ext; simp [mapDart_sw, d']
  have hsw_not_cof : ∀ d₁ d₀ : Dart H_sw, M_sw.faceOf d₁ = M_sw.faceOf d₀ →
      d₁.tail = Sum.inl ⟨u₂, hdeg_sw.1⟩ →
      d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg_sw).2⟩ → False := by
    intro d₁ d₀ hf ht hh
    let d₁' : Dart H := ⟨((e_sw.eU.symm d₁.1.1.1, e_sw.eW.symm d₁.1.1.2), d₁.1.2),
      (e_sw.map_adj _ _).mp (by simpa using d₁.2)⟩
    let d₀' : Dart H := ⟨((e_sw.eU.symm d₀.1.1.1, e_sw.eW.symm d₀.1.1.2), d₀.1.2),
      (e_sw.map_adj _ _).mp (by simpa using d₀.2)⟩
    apply hnot_cof d₁' d₀'
    · simpa [M_sw, SphereBipMap.ofIso, d₁', d₀'] using hf
    · rcases hd1 : d₁ with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd1] at ht; cases b <;> simp [Dart.tail] at ht
      subst ht; simp [d₁', hd1, Dart.tail, e_sw, v₁]
    · rcases hd0 : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at hh; cases b <;> simp [Dart.head] at hh
      subst hh; simp [d₀', hd0, Dart.head, e_sw, hu01, hu02]
  rcases cyclic_sep_dichotomy hm A₁ A₂ hcov hc1 hc2 with
    ⟨a, b, hab, h2, h1⟩ | ⟨a, b, hab, h2, h1⟩ | ⟨a, b, hab, h1, h2⟩ |
    ⟨s₁, s₂, hs12, h11, h21, h12, h22⟩ | ⟨a, b, c, d, hab, hbc, hcd, halt⟩
  · exact hsep_helper u₁ u₂ hdeg M' hnot_cof d_v1 hd1_tail hσ_per hσ_min hσ_surj a b hab h2
      (fun r h1r _ ↦ (h1 r).mpr h1r)
  · exact hsep_helper u₁ u₂ hdeg M' hnot_cof d_v1 hd1_tail hσ_per hσ_min hσ_surj a b hab h2
      (fun r h1r hrne ↦ ((h1 r).mpr h1r).resolve_right hrne)
  · exact hsep_helper u₂ u₁ hdeg_sw M_sw hsw_not_cof (mapDart_sw d_v1) hsw_dv1_tail hsw_per hsw_min hsw_surj a b hab
      (fun r ↦ by rw [hmap_σ, hmap_w]; exact h1 r)
      (fun r h2r hrne ↦ by rw [hmap_σ, hmap_w] at h2r; exact ((h2 r).mpr h2r).resolve_right hrne)
  · exact hbicW_caseB_not_cofacing_two_shared h5 hGbr hpf hadj hdeg
      (d_r s₁).1.1.2.2 (d_r s₂).1.1.2.2 (fun heq ↦ hs12 (hd_inj (Subtype.ext heq)))
      h11 h21 h12 h22
  · have hm4 : 4 ≤ m := by omega
    rcases halt with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · exact hO2 u₁ u₂ hdeg hHbr M' hnot_cof d_v1 hd1_tail m hm4 hσ_per hσ_min a b c d hab hbc hcd ha hb hc hd
    · exact hO2 u₂ u₁ hdeg_sw hHbr_sw M_sw hsw_not_cof (mapDart_sw d_v1) hsw_dv1_tail m hm4 hsw_per hsw_min a b c d hab hbc hcd
        (by rw [hmap_σ, hmap_w]; exact ha) (by rw [hmap_σ, hmap_w]; exact hb)
        (by rw [hmap_σ, hmap_w]; exact hc) (by rw [hmap_σ, hmap_w]; exact hd)

/-- **Full wiring of hbicW_strong modulo Subcase 3b-(O2):**
Combines Case A (hbicW_caseA), Case 4 (hbicW_caseB_cofacing), and Case 3 (hbicW_caseB_not_cofacing_of_o2)
to match the exact hbicW parameter of strongPfaffianRetractLiftingStep_of_bicW_and_bicBoth! -/
theorem hbicW_strong_of_o2
    {G : BipGraph U W} (u₀ u₁ u₂ : U) (w₀ : W)
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (_hnoH : ¬ HasMatchingMinor MathLean.Erdos151.C4.HeawoodGraph.toBipGraph G)
    (_hnp : ¬ IsMcCuaigPrimitiveBrace G)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (hHD : StrongPfaffianDichotomyAt (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hO2 : ∀ (u₁' u₂' : U) (hdeg' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
      (hHbr' : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').IsBrace)
      (M'' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (_hnc : ∀ d₁ d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'),
        M''.faceOf d₁ = M''.faceOf d₀ →
        d₁.tail = Sum.inl ⟨u₁', hdeg'.1⟩ →
        d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg').2⟩ → False)
      (d_v1 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (_hd1 : d_v1.tail = Sum.inl ⟨u₁', hdeg'.1⟩)
      (m : ℕ) (_hm : 4 ≤ m)
      (_hper : (M''.σ^[m]) d_v1 = d_v1)
      (_hmin : ∀ r, 0 < r → r < m → (M''.σ^[r]) d_v1 ≠ d_v1)
      (a b c d : Fin m), a.val < b.val → b.val < c.val → c.val < d.val →
      G.adj u₁' ((M''.σ^[a.val]) d_v1).1.1.2.1 →
      G.adj u₂' ((M''.σ^[b.val]) d_v1).1.1.2.1 →
      G.adj u₁' ((M''.σ^[c.val]) d_v1).1.1.2.1 →
      G.adj u₂' ((M''.σ^[d.val]) d_v1).1.1.2.1 → False) :
    StrongPfaffianDichotomyAt G := by
  classical
  rcases hHD with ⟨⟨M'⟩⟩ | ⟨T, hm1, hm2, hm3⟩
  · left
    by_cases hcof : ∃ d_v1 d_v0 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
        M'.faceOf d_v0 = M'.faceOf d_v1 ∧
        d_v1.tail = Sum.inl ⟨u₁, hdeg.1⟩ ∧
        d_v0.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
    · rcases hcof with ⟨d_v1, d_v0, hface, hd1, hd0⟩
      exact hbicW_caseB_cofacing h5 hGbr hpf hHbr hadj hdeg M' d_v1 d_v0 hd1 hface hd0
    · exact False.elim (hbicW_caseB_not_cofacing_of_o2 h5 hGbr hpf hHbr hadj hdeg M'
        (fun d₁ d₀ hf ht hh ↦ hcof ⟨d₁, d₀, hf.symm, ht, hh⟩) hO2)
  · right
    exact hbicW_caseA hGbr h5 hpf hadj hdeg hHbr T hm1 hm2 hm3

end Case3O2

end MathLean.Erdos151.D5.BicWCaseB

-- === Merged from hbicw_case3_o2_close.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

section Case3O2Close

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Chunk 1: ThreeFan helpers & `exists_wellFitted_threeFan_with_v0` -/

def cycPermList {α : Type*} [DecidableEq α] (C : List α) (hnd : C.Nodup) (hne : C ≠ []) :
    Equiv.Perm α :=
  let n := C.length
  have hn : 0 < n := List.length_pos_of_ne_nil hne
  { toFun := fun a ↦
      if a ∈ C then C[(C.idxOf a + 1) % n]'(Nat.mod_lt _ hn) else a
    invFun := fun a ↦
      if a ∈ C then C[(C.idxOf a + n - 1) % n]'(Nat.mod_lt _ hn) else a
    left_inv := fun a ↦ by
      by_cases h : a ∈ C
      · have hi : C.idxOf a < n := List.idxOf_lt_length_of_mem h
        have hmem : C[(C.idxOf a + 1) % n]'(Nat.mod_lt _ hn) ∈ C := List.getElem_mem _
        simp only [h, hmem, ↓reduceIte]
        have hidx : C.idxOf (C[(C.idxOf a + 1) % n]'(Nat.mod_lt _ hn)) = (C.idxOf a + 1) % n :=
          List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ hn)
        have hmod : ((C.idxOf a + 1) % n + n - 1) % n = C.idxOf a := by
          by_cases hlt : C.idxOf a + 1 < n
          · rw [Nat.mod_eq_of_lt hlt, show C.idxOf a + 1 + n - 1 = C.idxOf a + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have heq : C.idxOf a + 1 = n := by omega
            rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
        have heq_idx : (C.idxOf (C[(C.idxOf a + 1) % n]'(Nat.mod_lt _ hn)) + n - 1) % n = C.idxOf a := by
          rw [hidx, hmod]
        simp only [heq_idx, List.getElem_idxOf]
      · simp only [h, ↓reduceIte]
    right_inv := fun a ↦ by
      by_cases h : a ∈ C
      · have hi : C.idxOf a < n := List.idxOf_lt_length_of_mem h
        have hmem : C[(C.idxOf a + n - 1) % n]'(Nat.mod_lt _ hn) ∈ C := List.getElem_mem _
        simp only [h, hmem, ↓reduceIte]
        have hidx : C.idxOf (C[(C.idxOf a + n - 1) % n]'(Nat.mod_lt _ hn)) = (C.idxOf a + n - 1) % n :=
          List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ hn)
        have hmod : ((C.idxOf a + n - 1) % n + 1) % n = C.idxOf a := by
          by_cases h0 : C.idxOf a = 0
          · have h1 : (0 + n - 1) % n = n - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [h0, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
          · have h1 : (C.idxOf a + n - 1) % n = C.idxOf a - 1 := by
              rw [show C.idxOf a + n - 1 = (C.idxOf a - 1) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
            rw [h1, show C.idxOf a - 1 + 1 = C.idxOf a by omega, Nat.mod_eq_of_lt hi]
        have heq_idx : (C.idxOf (C[(C.idxOf a + n - 1) % n]'(Nat.mod_lt _ hn)) + 1) % n = C.idxOf a := by
          rw [hidx, hmod]
        simp only [heq_idx, List.getElem_idxOf]
      · simp only [h, ↓reduceIte] }

lemma cycPermList_getElem {α : Type*} [DecidableEq α] (C : List α) (hnd : C.Nodup) (hne : C ≠ [])
    (r : ℕ) (hr : r < C.length) :
    cycPermList C hnd hne C[r] = C[(r + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) := by
  change (if C[r] ∈ C then C[(C.idxOf C[r] + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) else C[r]) = _
  simp only [List.getElem_mem hr, ↓reduceIte, List.Nodup.idxOf_getElem hnd r hr]

lemma cycPermList_notMem {α : Type*} [DecidableEq α] (C : List α) (hnd : C.Nodup) (hne : C ≠ [])
    (a : α) (ha : a ∉ C) : cycPermList C hnd hne a = a := by
  change (if a ∈ C then _ else a) = a
  simp only [ha, ↓reduceIte]

lemma getElem_eq_of_eq {α : Type*} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (h : i = j) : L[i]'hi = L[j]'hj := by subst h; rfl

/-- Swap Q and R in a WellFittedThreeFan. -/
def WellFittedThreeFan.swapQR {H : BipGraph U W} {x : U} {y : W} (K : WellFittedThreeFan H x y) :
    WellFittedThreeFan H x y where
  pm := K.pm
  hpm := K.hpm
  P_int := K.P_int
  Q_int := K.R_int
  R_int := K.Q_int
  hP_nd := K.hP_nd
  hQ_nd := K.hR_nd
  hR_nd := K.hQ_nd
  hP_av := K.hP_av
  hQ_av := K.hR_av
  hR_av := K.hQ_av
  hPQ := K.hPR
  hPR := K.hPQ
  hQR := fun u hu hq ↦ K.hQR u hq hu
  hP_spec := K.hP_spec
  hQ_spec := K.hR_spec
  hR_spec := K.hQ_spec

/-- Shift pm along the alternating cycle P ∪ Q, swapping the roles of P and Q while preserving R. -/
def WellFittedThreeFan.swapPQ {H : BipGraph U W} {x : U} {y : W} (K : WellFittedThreeFan H x y) :
    WellFittedThreeFan H x y := by
  classical
  by_cases hxy : K.pm x = y
  · by_cases hQ0 : K.Q_int = []
    · exact K
    · let C : List U := x :: K.Q_int
      have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨fun h ↦ (K.hQ_av x h).1 rfl, K.hQ_nd⟩
      have hC_ne : C ≠ [] := List.cons_ne_nil _ _
      let σ := cycPermList C hC_nd hC_ne
      let pm' : U ≃ W := σ.trans K.pm
      have hQpos : 0 < K.Q_int.length := List.length_pos_of_ne_nil hQ0
      have hC_len : C.length = K.Q_int.length + 1 := by simp [C]
      have hpm'_adj : ∀ u, H.adj u (pm' u) := by
        intro u
        by_cases hu : u ∈ C
        · rcases List.mem_iff_getElem.mp hu with ⟨idx, hi, rfl⟩
          change H.adj C[idx] (K.pm (σ C[idx]))
          rw [cycPermList_getElem C hC_nd hC_ne idx hi]
          by_cases h0 : idx = 0
          · rw [getElem_eq_of_eq C hi (by omega) h0,
                getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 1 < C.length) (by rw [h0]; exact Nat.mod_eq_of_lt (by omega))]
            simpa [C] using K.hQ_spec.2.1 hQpos
          · by_cases hlast : idx = K.Q_int.length
            · rw [getElem_eq_of_eq C hi (by omega) hlast,
                  getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length) (by rw [hlast, ← hC_len, Nat.mod_self])]
              have hlast_eq : C[K.Q_int.length]'(by omega) = K.Q_int[K.Q_int.length - 1]'(by omega) := by
                have := getElem_eq_of_eq C (by omega : K.Q_int.length < C.length) (by omega : (K.Q_int.length - 1) + 1 < C.length) (by omega)
                simpa [C] using this
              rw [hlast_eq]; simpa [C, hxy] using K.hQ_spec.2.2.2 hQpos
            · rw [getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : idx + 1 < C.length) (Nat.mod_eq_of_lt (by omega))]
              have h1 : C[idx]'hi = K.Q_int[idx - 1]'(by omega) := by
                have := getElem_eq_of_eq C hi (by omega : (idx - 1) + 1 < C.length) (by omega)
                simpa [C] using this
              have h2 : C[idx + 1]'(by omega) = K.Q_int[idx]'(by omega) := by simp [C]
              rw [h1, h2]
              have hst := K.hQ_spec.2.2.1 (idx - 1) (by omega)
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx)] using hst
        · change H.adj u (K.pm (σ u))
          rw [cycPermList_notMem C hC_nd hC_ne u hu]; exact K.hpm u
      have hC_last : C[K.Q_int.length]'(by omega) = K.Q_int[K.Q_int.length - 1]'(by omega) := by
        have := getElem_eq_of_eq C (by omega : K.Q_int.length < C.length) (by omega : (K.Q_int.length - 1) + 1 < C.length) (by omega)
        simpa [C] using this
      have hpm'_last : pm' (K.Q_int[K.Q_int.length - 1]'(by omega)) = y := by
        rw [← hC_last]; change K.pm (σ (C[K.Q_int.length]'(by omega))) = y
        rw [cycPermList_getElem C hC_nd hC_ne K.Q_int.length (by omega),
            getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length) (by rw [← hC_len, Nat.mod_self])]
        simpa [C] using hxy
      have hpm'_symm_y : pm'.symm y = K.Q_int[K.Q_int.length - 1]'(by omega) :=
        pm'.injective (by rw [Equiv.apply_symm_apply, hpm'_last])
      have hpm'_x : pm' x = K.pm (K.Q_int[0]'hQpos) := by
        have h0 : pm' (C[0]'(by omega)) = K.pm (K.Q_int[0]'hQpos) := by
          change K.pm (σ (C[0]'(by omega))) = _
          rw [cycPermList_getElem C hC_nd hC_ne 0 (by omega),
              getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 1 < C.length) (Nat.mod_eq_of_lt (by omega))]
          rfl
        exact h0
      have hpm'_x_ne : pm' x ≠ y := by
        intro h; rw [hpm'_x] at h
        exact (K.hQ_av _ (List.getElem_mem hQpos)).1 (K.pm.injective (h.trans hxy.symm))
      have hpm'_Q : ∀ i (hi : i + 1 < K.Q_int.length),
          pm' (K.Q_int[i]'(by omega)) = K.pm (K.Q_int[i + 1]'hi) := by
        intro i hi
        have h1 : C[i + 1]'(by omega) = K.Q_int[i]'(by omega) := rfl
        rw [← h1]; change K.pm (σ (C[i + 1]'(by omega))) = _
        rw [cycPermList_getElem C hC_nd hC_ne (i + 1) (by omega),
            getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : i + 2 < C.length) (Nat.mod_eq_of_lt (by omega))]
        rfl
      have hpm'_R : ∀ u ∈ K.R_int, pm' u = K.pm u := fun u hu ↦ by
        have hnotC : u ∉ C := by
          simp only [C, List.mem_cons, not_or]
          exact ⟨(K.hR_av u hu).1, fun h ↦ K.hQR u h hu⟩
        change K.pm (σ u) = K.pm u
        rw [cycPermList_notMem C hC_nd hC_ne u hnotC]
      let P'_int := K.Q_int.dropLast.reverse
      refine
        { pm := pm'
          hpm := hpm'_adj
          P_int := P'_int
          Q_int := []
          R_int := K.R_int
          hP_nd := List.nodup_reverse.mpr (K.hQ_nd.sublist (List.dropLast_sublist _))
          hQ_nd := List.nodup_nil
          hR_nd := K.hR_nd
          hP_av := fun u hu ↦ by
            have huQ : u ∈ K.Q_int := (List.dropLast_sublist _).subset (List.mem_reverse.mp hu)
            refine ⟨(K.hQ_av u huQ).1, ?_⟩
            rw [hpm'_symm_y]
            rcases List.mem_iff_getElem.mp (List.mem_reverse.mp hu) with ⟨i, hi, rfl⟩
            rw [List.length_dropLast] at hi; rw [List.getElem_dropLast]
            intro heq; have := (List.Nodup.getElem_inj_iff K.hQ_nd).mp heq; omega
          hQ_av := fun _ h ↦ nomatch h
          hR_av := fun u hu ↦ ⟨(K.hR_av u hu).1, by
            rw [hpm'_symm_y]; intro h; exact K.hQR u (h ▸ List.getElem_mem _) hu⟩
          hPQ := fun _ _ h ↦ nomatch h
          hPR := fun u hu hr ↦ K.hQR u ((List.dropLast_sublist _).subset (List.mem_reverse.mp hu)) hr
          hQR := fun _ h ↦ nomatch h
          hP_spec := Or.inr ⟨hpm'_x_ne, ?_, ?_, ?_, ?_⟩
          hQ_spec := ⟨fun _ ↦ hxy ▸ K.hpm x, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
          hR_spec := ⟨K.hR_spec.1,
            fun h ↦ by rw [hpm'_R _ (List.getElem_mem h)]; exact K.hR_spec.2.1 h,
            fun i hi ↦ by rw [hpm'_R _ (List.getElem_mem hi)]; exact K.hR_spec.2.2.1 i hi,
            K.hR_spec.2.2.2⟩ }
      · intro hnil
        have hlen1 : K.Q_int.length = 1 := by
          have : P'_int.length = 0 := by simp [hnil]
          simp [P'_int] at this; omega
        rw [hpm'_symm_y, hpm'_x, getElem_eq_of_eq K.Q_int (by omega) hQpos (by omega)]; exact K.hpm _
      · intro hpos
        have hlenP : P'_int.length = K.Q_int.length - 1 := by simp [P'_int]
        have hget0 : P'_int[0]'hpos = K.Q_int[K.Q_int.length - 2]'(by omega) := by
          simp [P'_int, List.getElem_reverse, List.getElem_dropLast]; congr 1
        rw [hpm'_symm_y, hget0, hpm'_Q (K.Q_int.length - 2) (by omega),
            getElem_eq_of_eq K.Q_int (by omega) (by omega) (by omega : K.Q_int.length - 1 = K.Q_int.length - 2 + 1)]
        exact K.hpm _
      · intro i hi
        have hlenP : P'_int.length = K.Q_int.length - 1 := by simp [P'_int]
        have hgi : P'_int[i]'(by omega) = K.Q_int[K.Q_int.length - 2 - i]'(by omega) := by
          simp [P'_int, List.getElem_reverse, List.getElem_dropLast]; congr 1
        have hgi1 : P'_int[i + 1]'hi = K.Q_int[K.Q_int.length - 3 - i]'(by omega) := by
          simp [P'_int, List.getElem_reverse, List.getElem_dropLast]; congr 1; omega
        rw [hgi, hgi1, hpm'_Q (K.Q_int.length - 3 - i) (by omega),
            getElem_eq_of_eq K.Q_int (by omega) (by omega) (by omega : K.Q_int.length - 2 - i = K.Q_int.length - 3 - i + 1)]
        exact K.hpm _
      · intro hpos
        have hlenP : P'_int.length = K.Q_int.length - 1 := by simp [P'_int]
        have hgl : P'_int[P'_int.length - 1]'(by omega) = K.Q_int[0]'hQpos := by
          simp [P'_int, List.getElem_reverse, List.getElem_dropLast]
        rw [hgl, hpm'_x]; exact K.hpm _
  · have hPspec := K.hP_spec.resolve_left (fun h ↦ hxy h.1)
    have hxy_u : K.pm.symm y ≠ x := fun h ↦ hxy (by calc K.pm x = K.pm (K.pm.symm y) := congrArg K.pm h.symm
      _ = y := Equiv.apply_symm_apply _ _)
    let C : List U := (K.pm.symm y :: K.P_int) ++ (x :: K.Q_int)
    have hC_nd : C.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP_av _ h).2 rfl, K.hP_nd⟩,
        List.nodup_cons.mpr ⟨fun h ↦ (K.hQ_av _ h).1 rfl, K.hQ_nd⟩, ?_⟩
      intro a ha b hb heq; subst heq
      rcases List.mem_cons.mp ha with rfl | haP <;> rcases List.mem_cons.mp hb with h | hbQ
      · exact hxy_u h
      · exact (K.hQ_av _ hbQ).2 rfl
      · exact (K.hP_av _ haP).1 h
      · exact K.hPQ _ haP hbQ
    have hC_ne : C ≠ [] := by simp [C]
    let σ := cycPermList C hC_nd hC_ne
    let pm' : U ≃ W := σ.trans K.pm
    let k := K.P_int.length
    let l := K.Q_int.length
    have hC_len : C.length = k + l + 2 := by simp [C, k, l]; omega
    have hC_get0 : C[0]'(by omega) = K.pm.symm y := by simp [C]
    have hC_getP : ∀ i (hi : i < k), C[i + 1]'(by omega) = K.P_int[i]'hi := by
      intro i hi
      have hlt : i + 1 < (K.pm.symm y :: K.P_int).length := by simp [k]; omega
      rw [show C[i + 1]'(by omega) = (K.pm.symm y :: K.P_int)[i + 1]'hlt from List.getElem_append_left hlt]; rfl
    have hC_getx : C[k + 1]'(by omega) = x := by
      have hge : (K.pm.symm y :: K.P_int).length ≤ k + 1 := by simp [k]
      dsimp only [C]; rw [List.getElem_append_right hge]
      simp [k]
    have hC_getQ : ∀ j (hj : j < l), C[k + 2 + j]'(by omega) = K.Q_int[j]'hj := by
      intro j hj
      have hge : (K.pm.symm y :: K.P_int).length ≤ k + 2 + j := by simp [k]; omega
      dsimp only [C]; rw [List.getElem_append_right hge]
      have hsub : k + 2 + j - (K.P_int.length + 1) = j + 1 := by omega
      simp [hsub]
    have hpm'_adj : ∀ u, H.adj u (pm' u) := by
      intro u
      by_cases hu : u ∈ C
      · rcases List.mem_iff_getElem.mp hu with ⟨idx, hi, rfl⟩
        change H.adj C[idx] (K.pm (σ C[idx]))
        rw [cycPermList_getElem C hC_nd hC_ne idx hi]
        by_cases h0 : idx = 0
        · rw [getElem_eq_of_eq C hi (by omega) h0, hC_get0,
              getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 1 < C.length) (by rw [h0]; exact Nat.mod_eq_of_lt (by omega))]
          by_cases hk0 : k = 0
          · rw [getElem_eq_of_eq C (by omega : 1 < C.length) (by omega : k + 1 < C.length) (by omega), hC_getx]
            exact hPspec.2.1 (List.eq_nil_of_length_eq_zero hk0)
          · rw [hC_getP 0 (by omega)]; exact hPspec.2.2.1 (by omega)
        · by_cases hP : idx ≤ k
          · rw [getElem_eq_of_eq C hi (by omega : (idx - 1) + 1 < C.length) (by omega),
                hC_getP (idx - 1) (by omega),
                getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : idx + 1 < C.length) (Nat.mod_eq_of_lt (by omega))]
            by_cases hlast : idx = k
            · rw [getElem_eq_of_eq C (by omega : idx + 1 < C.length) (by omega : k + 1 < C.length) (by omega), hC_getx,
                  getElem_eq_of_eq K.P_int (by omega) (by omega) (by omega : idx - 1 = k - 1)]
              exact hPspec.2.2.2.2 (by omega)
            · rw [hC_getP idx (by omega)]
              have hst := hPspec.2.2.2.1 (idx - 1) (by omega)
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx)] using hst
          · by_cases hx : idx = k + 1
            · rw [getElem_eq_of_eq C hi (by omega : k + 1 < C.length) hx, hC_getx]
              by_cases hl0 : l = 0
              · rw [getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length) (by rw [hx, show k + 1 + 1 = C.length by omega, Nat.mod_self]),
                    hC_get0, Equiv.apply_symm_apply]
                exact K.hQ_spec.1 (List.eq_nil_of_length_eq_zero hl0)
              · rw [getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : k + 2 + 0 < C.length) (by rw [hx]; exact Nat.mod_eq_of_lt (by omega)),
                    hC_getQ 0 (by omega)]
                exact K.hQ_spec.2.1 (by omega)
            · have hj : idx - (k + 2) < l := by omega
              rw [getElem_eq_of_eq C hi (by omega : k + 2 + (idx - (k + 2)) < C.length) (by omega),
                  hC_getQ (idx - (k + 2)) hj]
              by_cases hlast : idx = k + l + 1
              · rw [getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length) (by rw [hlast, show k + l + 1 + 1 = C.length by omega, Nat.mod_self]),
                    hC_get0, Equiv.apply_symm_apply,
                    getElem_eq_of_eq K.Q_int hj (by omega) (by omega : idx - (k + 2) = l - 1)]
                exact K.hQ_spec.2.2.2 (by omega)
              · rw [getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : k + 2 + (idx - (k + 2) + 1) < C.length)
                      (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
                    hC_getQ (idx - (k + 2) + 1) (by omega)]
                exact K.hQ_spec.2.2.1 (idx - (k + 2)) (by omega)
      · change H.adj u (K.pm (σ u))
        rw [cycPermList_notMem C hC_nd hC_ne u hu]; exact K.hpm u
    have hpm'_R : ∀ u ∈ K.R_int, pm' u = K.pm u := fun u hu ↦ by
      have hnotC : u ∉ C := by
        simp only [C, List.mem_append, List.mem_cons, not_or]
        exact ⟨⟨(K.hR_av u hu).2, fun h ↦ K.hPR u h hu⟩, ⟨(K.hR_av u hu).1, fun h ↦ K.hQR u h hu⟩⟩
      change K.pm (σ u) = K.pm u
      rw [cycPermList_notMem C hC_nd hC_ne u hnotC]
    have hpm'_P0 : pm' (K.pm.symm y) = if h : 0 < k then K.pm (K.P_int[0]'h) else K.pm x := by
      rw [← hC_get0]; change K.pm (σ (C[0]'(by omega))) = _
      rw [cycPermList_getElem C hC_nd hC_ne 0 (by omega),
          getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 1 < C.length) (Nat.mod_eq_of_lt (by omega))]
      split_ifs with hk
      · rw [hC_getP 0 hk]
      · rw [getElem_eq_of_eq C (by omega : 1 < C.length) (by omega : k + 1 < C.length) (by omega), hC_getx]
    have hpm'_Pi : ∀ i (hi : i < k), pm' (K.P_int[i]'hi) =
        if h : i + 1 < k then K.pm (K.P_int[i + 1]'h) else K.pm x := by
      intro i hi
      rw [← hC_getP i hi]; change K.pm (σ (C[i + 1]'(by omega))) = _
      rw [cycPermList_getElem C hC_nd hC_ne (i + 1) (by omega),
          getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : i + 2 < C.length) (Nat.mod_eq_of_lt (by omega))]
      split_ifs with h1
      · rw [hC_getP (i + 1) h1]
      · rw [getElem_eq_of_eq C (by omega : i + 2 < C.length) (by omega : k + 1 < C.length) (by omega), hC_getx]
    let Q'_int : List U := K.P_int.reverse ++ [K.pm.symm y]
    have hQ'_len : Q'_int.length = k + 1 := by simp [Q'_int, k]
    have hQ'_nd : Q'_int.Nodup := by
      rw [List.nodup_append]
      exact ⟨List.nodup_reverse.mpr K.hP_nd, List.nodup_singleton _,
        fun a ha b hb heq ↦ by
          rw [List.mem_singleton] at hb; subst hb; subst heq
          exact (K.hP_av _ (List.mem_reverse.mp ha)).2 rfl⟩
    have hQ'_spec : (Q'_int = [] → H.adj x y) ∧
        (∀ h : 0 < Q'_int.length, H.adj x (pm' (Q'_int[0]'h))) ∧
        (∀ i (hi : i + 1 < Q'_int.length), H.adj (Q'_int[i]'(by omega)) (pm' (Q'_int[i + 1]'hi))) ∧
        (∀ h : 0 < Q'_int.length, H.adj (Q'_int[Q'_int.length - 1]'(by omega)) y) := by
      refine ⟨fun h ↦ by simp [Q'_int] at h, ?_, ?_, ?_⟩
      · intro h
        by_cases hk : 0 < k
        · have h0 : Q'_int[0]'h = K.P_int[k - 1]'(by omega) := by
            dsimp only [Q'_int]; rw [List.getElem_append_left (by simp [k]; omega : 0 < K.P_int.reverse.length), List.getElem_reverse]
            simp [k]
          rw [h0, hpm'_Pi (k - 1) (by omega), dif_neg (by omega)]; exact K.hpm x
        · have hk0 : k = 0 := by omega
          have h0 : Q'_int[0]'h = K.pm.symm y := by
            have hPnil : K.P_int = [] := List.eq_nil_of_length_eq_zero hk0
            simp [Q'_int, hPnil]
          rw [h0, hpm'_P0, dif_neg hk]; exact K.hpm x
      · intro i hi
        by_cases hlast : i + 1 = k
        · have hgi : Q'_int[i]'(by omega) = K.P_int[0]'(by omega) := by
            simp [Q'_int, List.getElem_append_left (by simp [k]; omega : i < K.P_int.reverse.length),
                  List.getElem_reverse]; congr 1; omega
          have hgi1 : Q'_int[i + 1]'hi = K.pm.symm y := by
            dsimp only [Q'_int]; rw [List.getElem_append_right (by simp [k]; omega)]
            have hsub : i + 1 - K.P_int.reverse.length = 0 := by simp [k]; omega
            simp [hsub]
          rw [hgi, hgi1, hpm'_P0, dif_pos (by omega)]; exact K.hpm _
        · have hgi : Q'_int[i]'(by omega) = K.P_int[k - 1 - i]'(by omega) := by
            simp [Q'_int, List.getElem_append_left (by simp [k]; omega : i < K.P_int.reverse.length),
                  List.getElem_reverse, k]
          have hgi1 : Q'_int[i + 1]'hi = K.P_int[k - 2 - i]'(by omega) := by
            simp [Q'_int, List.getElem_append_left (by simp [k]; omega : i + 1 < K.P_int.reverse.length),
                  List.getElem_reverse]; congr 1; omega
          rw [hgi, hgi1, hpm'_Pi (k - 2 - i) (by omega), dif_pos (by omega),
              getElem_eq_of_eq K.P_int (by omega) (by omega) (by omega : k - 1 - i = k - 2 - i + 1)]
          exact K.hpm _
      · intro h
        have hl : Q'_int[Q'_int.length - 1]'(by omega) = K.pm.symm y := by simp [Q'_int]
        rw [hl]; simpa using K.hpm (K.pm.symm y)
    by_cases hl0 : l = 0
    · have hpm'_x : pm' x = y := by
        rw [← hC_getx]; change K.pm (σ (C[k + 1]'(by omega))) = y
        rw [cycPermList_getElem C hC_nd hC_ne (k + 1) (by omega),
            getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length) (by rw [show k + 1 + 1 = C.length by omega, Nat.mod_self]),
            hC_get0, Equiv.apply_symm_apply]
      have hpm'_symm_y : pm'.symm y = x := pm'.injective (by rw [Equiv.apply_symm_apply, hpm'_x])
      refine
        { pm := pm'
          hpm := hpm'_adj
          P_int := []
          Q_int := Q'_int
          R_int := K.R_int
          hP_nd := List.nodup_nil
          hQ_nd := hQ'_nd
          hR_nd := K.hR_nd
          hP_av := fun _ h ↦ nomatch h
          hQ_av := fun u hu ↦ by
            rw [hpm'_symm_y]; refine ⟨?_, ?_⟩ <;> {
              rcases List.mem_append.mp hu with h1 | h2
              · exact (K.hP_av u (List.mem_reverse.mp h1)).1
              · rw [List.mem_singleton] at h2; subst h2; exact hxy_u }
          hR_av := fun u hu ↦ by rw [hpm'_symm_y]; exact ⟨(K.hR_av u hu).1, (K.hR_av u hu).1⟩
          hPQ := fun _ h ↦ nomatch h
          hPR := fun _ h ↦ nomatch h
          hQR := fun u hu hr ↦ by
            rcases List.mem_append.mp hu with h1 | h2
            · exact K.hPR u (List.mem_reverse.mp h1) hr
            · rw [List.mem_singleton] at h2; subst h2; exact (K.hR_av _ hr).2 rfl
          hP_spec := Or.inl ⟨hpm'_x, rfl⟩
          hQ_spec := hQ'_spec
          hR_spec := ⟨K.hR_spec.1,
            fun h ↦ by rw [hpm'_R _ (List.getElem_mem h)]; exact K.hR_spec.2.1 h,
            fun i hi ↦ by rw [hpm'_R _ (List.getElem_mem hi)]; exact K.hR_spec.2.2.1 i hi,
            K.hR_spec.2.2.2⟩ }
    · have hlpos : 0 < l := by omega
      have hpm'_last : pm' (K.Q_int[l - 1]'(by omega)) = y := by
        rw [← hC_getQ (l - 1) (by omega)]; change K.pm (σ (C[k + 2 + (l - 1)]'(by omega))) = y
        rw [cycPermList_getElem C hC_nd hC_ne (k + 2 + (l - 1)) (by omega),
            getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length) (by rw [show k + 2 + (l - 1) + 1 = C.length by omega, Nat.mod_self]),
            hC_get0, Equiv.apply_symm_apply]
      have hpm'_symm_y : pm'.symm y = K.Q_int[l - 1]'(by omega) :=
        pm'.injective (by rw [Equiv.apply_symm_apply, hpm'_last])
      have hpm'_x : pm' x = K.pm (K.Q_int[0]'hlpos) := by
        have h0 : pm' (C[k + 1]'(by omega)) = K.pm (K.Q_int[0]'hlpos) := by
          change K.pm (σ (C[k + 1]'(by omega))) = _
          rw [cycPermList_getElem C hC_nd hC_ne (k + 1) (by omega),
              getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : k + 2 + 0 < C.length) (Nat.mod_eq_of_lt (by omega)),
              hC_getQ 0 hlpos]
        rwa [hC_getx] at h0
      have hpm'_x_ne : pm' x ≠ y := by
        rw [hpm'_x]; intro h
        exact (K.hQ_av _ (List.getElem_mem hlpos)).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm))
      have hpm'_Q : ∀ j (hj : j + 1 < l), pm' (K.Q_int[j]'(by omega)) = K.pm (K.Q_int[j + 1]'hj) := by
        intro j hj
        rw [← hC_getQ j (by omega)]; change K.pm (σ (C[k + 2 + j]'(by omega))) = _
        rw [cycPermList_getElem C hC_nd hC_ne (k + 2 + j) (by omega),
            getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : k + 2 + (j + 1) < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            hC_getQ (j + 1) hj]
      let P'_int := K.Q_int.dropLast.reverse
      refine
        { pm := pm'
          hpm := hpm'_adj
          P_int := P'_int
          Q_int := Q'_int
          R_int := K.R_int
          hP_nd := List.nodup_reverse.mpr (K.hQ_nd.sublist (List.dropLast_sublist _))
          hQ_nd := hQ'_nd
          hR_nd := K.hR_nd
          hP_av := fun u hu ↦ by
            have huQ : u ∈ K.Q_int := (List.dropLast_sublist _).subset (List.mem_reverse.mp hu)
            refine ⟨(K.hQ_av u huQ).1, ?_⟩
            rw [hpm'_symm_y]
            rcases List.mem_iff_getElem.mp (List.mem_reverse.mp hu) with ⟨i, hi, rfl⟩
            rw [List.length_dropLast] at hi; rw [List.getElem_dropLast]
            intro heq; have := (List.Nodup.getElem_inj_iff K.hQ_nd).mp heq; omega
          hQ_av := fun u hu ↦ by
            rw [hpm'_symm_y]
            rcases List.mem_append.mp hu with h1 | h2
            · exact ⟨(K.hP_av u (List.mem_reverse.mp h1)).1, fun h ↦ K.hPQ u (List.mem_reverse.mp h1) (h ▸ List.getElem_mem _)⟩
            · rw [List.mem_singleton] at h2; subst h2
              exact ⟨hxy_u, fun h ↦ (K.hQ_av _ (List.getElem_mem _)).2 h.symm⟩
          hR_av := fun u hu ↦ ⟨(K.hR_av u hu).1, by
            rw [hpm'_symm_y]; intro h; exact K.hQR u (h ▸ List.getElem_mem _) hu⟩
          hPQ := fun u hu hq ↦ by
            have huQ : u ∈ K.Q_int := (List.dropLast_sublist _).subset (List.mem_reverse.mp hu)
            rcases List.mem_append.mp hq with h1 | h2
            · exact K.hPQ u (List.mem_reverse.mp h1) huQ
            · rw [List.mem_singleton] at h2; subst h2; exact (K.hQ_av _ huQ).2 rfl
          hPR := fun u hu hr ↦ K.hQR u ((List.dropLast_sublist _).subset (List.mem_reverse.mp hu)) hr
          hQR := fun u hu hr ↦ by
            rcases List.mem_append.mp hu with h1 | h2
            · exact K.hPR u (List.mem_reverse.mp h1) hr
            · rw [List.mem_singleton] at h2; subst h2; exact (K.hR_av _ hr).2 rfl
          hP_spec := Or.inr ⟨hpm'_x_ne, ?_, ?_, ?_, ?_⟩
          hQ_spec := hQ'_spec
          hR_spec := ⟨K.hR_spec.1,
            fun h ↦ by rw [hpm'_R _ (List.getElem_mem h)]; exact K.hR_spec.2.1 h,
            fun i hi ↦ by rw [hpm'_R _ (List.getElem_mem hi)]; exact K.hR_spec.2.2.1 i hi,
            K.hR_spec.2.2.2⟩ }
      · intro hnil
        have hlen1 : l = 1 := by
          have : P'_int.length = 0 := by simp [hnil]
          simp [P'_int] at this; omega
        rw [hpm'_symm_y, hpm'_x, getElem_eq_of_eq K.Q_int (by omega) hlpos (by omega)]; exact K.hpm _
      · intro hpos
        have hlenP : P'_int.length = l - 1 := by simp [P'_int, l]
        have hget0 : P'_int[0]'hpos = K.Q_int[l - 2]'(by omega) := by
          simp [P'_int, List.getElem_reverse, List.getElem_dropLast]; congr 1
        rw [hpm'_symm_y, hget0, hpm'_Q (l - 2) (by omega),
            getElem_eq_of_eq K.Q_int (by omega) (by omega) (by omega : l - 1 = l - 2 + 1)]
        exact K.hpm _
      · intro i hi
        have hlenP : P'_int.length = l - 1 := by simp [P'_int, l]
        have hgi : P'_int[i]'(by omega) = K.Q_int[l - 2 - i]'(by omega) := by
          simp [P'_int, List.getElem_reverse, List.getElem_dropLast]; congr 1
        have hgi1 : P'_int[i + 1]'hi = K.Q_int[l - 3 - i]'(by omega) := by
          simp [P'_int, List.getElem_reverse, List.getElem_dropLast]; congr 1; omega
        rw [hgi, hgi1, hpm'_Q (l - 3 - i) (by omega),
            getElem_eq_of_eq K.Q_int (by omega) (by omega) (by omega : l - 2 - i = l - 3 - i + 1)]
        exact K.hpm _
      · intro hpos
        have hlenP : P'_int.length = l - 1 := by simp [P'_int, l]
        have hgl : P'_int[P'_int.length - 1]'(by omega) = K.Q_int[0]'hlpos := by
          simp [P'_int, List.getElem_reverse, List.getElem_dropLast, l]
        rw [hgl, hpm'_x]; exact K.hpm _

/-- When Q_int ≠ [], swapPQ sets pm'.symm y = Q_int[Q_int.length - 1]. -/
lemma WellFittedThreeFan.swapPQ_symm_y {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedThreeFan H x y) (hQ : 0 < K.Q_int.length) :
    K.swapPQ.pm.symm y = K.Q_int[K.Q_int.length - 1]'(by omega) := by
  classical
  have hQ0 : K.Q_int ≠ [] := List.ne_nil_of_length_pos hQ
  by_cases hxy : K.pm x = y
  · dsimp only [WellFittedThreeFan.swapPQ]
    rw [dif_pos hxy, dif_neg hQ0]
    let C : List U := x :: K.Q_int
    have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨fun h ↦ (K.hQ_av x h).1 rfl, K.hQ_nd⟩
    have hC_ne : C ≠ [] := List.cons_ne_nil _ _
    have hC_len : C.length = K.Q_int.length + 1 := by simp [C]
    apply (Equiv.trans (cycPermList C hC_nd hC_ne) K.pm).injective
    rw [Equiv.apply_symm_apply]
    have hC_last : C[K.Q_int.length]'(by omega) = K.Q_int[K.Q_int.length - 1]'(by omega) := by
      have := getElem_eq_of_eq C (by omega : K.Q_int.length < C.length) (by omega : (K.Q_int.length - 1) + 1 < C.length) (by omega)
      simpa [C] using this
    rw [← hC_last]
    change y = K.pm (cycPermList C hC_nd hC_ne (C[K.Q_int.length]'(by omega)))
    rw [cycPermList_getElem C hC_nd hC_ne K.Q_int.length (by omega),
        getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length) (by rw [← hC_len, Nat.mod_self])]
    simpa [C] using hxy.symm
  · dsimp only [WellFittedThreeFan.swapPQ]
    rw [dif_neg hxy, dif_neg (by omega : K.Q_int.length ≠ 0)]
    let C : List U := (K.pm.symm y :: K.P_int) ++ (x :: K.Q_int)
    have hxy_u : K.pm.symm y ≠ x := fun h ↦ hxy (by calc K.pm x = K.pm (K.pm.symm y) := congrArg K.pm h.symm
      _ = y := Equiv.apply_symm_apply _ _)
    have hC_nd : C.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP_av _ h).2 rfl, K.hP_nd⟩,
        List.nodup_cons.mpr ⟨fun h ↦ (K.hQ_av _ h).1 rfl, K.hQ_nd⟩, ?_⟩
      intro a ha b hb heq; subst heq
      rcases List.mem_cons.mp ha with rfl | haP <;> rcases List.mem_cons.mp hb with h | hbQ
      · exact hxy_u h
      · exact (K.hQ_av _ hbQ).2 rfl
      · exact (K.hP_av _ haP).1 h
      · exact K.hPQ _ haP hbQ
    have hC_ne : C ≠ [] := by simp [C]
    have hC_len : C.length = K.P_int.length + K.Q_int.length + 2 := by simp [C]; omega
    apply (Equiv.trans (cycPermList C hC_nd hC_ne) K.pm).injective
    rw [Equiv.apply_symm_apply]
    have hC_last : C[K.P_int.length + 2 + (K.Q_int.length - 1)]'(by omega) = K.Q_int[K.Q_int.length - 1]'(by omega) := by
      dsimp only [C]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : K.P_int.length + 2 + (K.Q_int.length - 1) - (K.P_int.length + 1) = (K.Q_int.length - 1) + 1 := by omega
      simp [hsub]
    rw [← hC_last]
    change y = K.pm (cycPermList C hC_nd hC_ne (C[K.P_int.length + 2 + (K.Q_int.length - 1)]'(by omega)))
    rw [cycPermList_getElem C hC_nd hC_ne _ (by omega),
        getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length)
          (by rw [show K.P_int.length + 2 + (K.Q_int.length - 1) + 1 = C.length by omega, Nat.mod_self])]
    simp [C]

/-- **McCuaig Lemma 52 (Step 1):** Given a brace H (4 ≤ |U|), v₁ ≠ v₀ ∈ U, and y ∈ W with H.adj v₀ y,
there exists a WellFittedThreeFan H v₁ y with K.pm v₀ = y! -/
theorem exists_wellFitted_threeFan_with_v0 {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (v₁ v₀ : U) (hv : v₁ ≠ v₀) (y : W) (hvy : H.adj v₀ y) :
    ∃ K : WellFittedThreeFan H v₁ y, K.pm v₀ = y := by
  classical
  -- Helper: given K with v₀ ∈ K.Q_int, truncate Q at v₀ and apply swapPQ → pm' v₀ = y!
  have hfromQ : ∀ K : WellFittedThreeFan H v₁ y, v₀ ∈ K.Q_int →
      ∃ K' : WellFittedThreeFan H v₁ y, K'.pm v₀ = y := by
    intro K hvQ
    let idx := K.Q_int.idxOf v₀
    have hidx : idx < K.Q_int.length := List.idxOf_lt_length_of_mem hvQ
    have hget_idx : K.Q_int[idx]'hidx = v₀ := List.getElem_idxOf hidx
    let Q' : List U := K.Q_int.take (idx + 1)
    have hQ'_len : Q'.length = idx + 1 := List.length_take_of_le (by omega)
    have hQ'_sub : ∀ u ∈ Q', u ∈ K.Q_int := fun u hu ↦ List.mem_of_mem_take hu
    have hQ'_get : ∀ i (hi : i < Q'.length), Q'[i]'hi = K.Q_int[i]'(by omega) := fun i hi ↦
      List.getElem_take
    let K1 : WellFittedThreeFan H v₁ y :=
      { pm := K.pm, hpm := K.hpm, P_int := K.P_int, Q_int := Q', R_int := K.R_int
        hP_nd := K.hP_nd, hQ_nd := K.hQ_nd.take, hR_nd := K.hR_nd
        hP_av := K.hP_av, hQ_av := fun u hu ↦ K.hQ_av u (hQ'_sub u hu), hR_av := K.hR_av
        hPQ := fun u hp hq ↦ K.hPQ u hp (hQ'_sub u hq), hPR := K.hPR
        hQR := fun u hq hr ↦ K.hQR u (hQ'_sub u hq) hr
        hP_spec := K.hP_spec
        hQ_spec := ⟨(fun h ↦ by exfalso; have : Q'.length = 0 := (by rw [h]; rfl); omega),
          fun h ↦ by rw [hQ'_get 0 h]; exact K.hQ_spec.2.1 (by omega),
          fun i hi ↦ by rw [hQ'_get i (by omega), hQ'_get (i + 1) hi]; exact K.hQ_spec.2.2.1 i (by omega),
          fun h ↦ by
            rw [hQ'_get (Q'.length - 1) (by omega),
                getElem_eq_of_eq K.Q_int (by omega) hidx (by omega), hget_idx]
            exact hvy⟩
        hR_spec := K.hR_spec }
    refine ⟨K1.swapPQ, ?_⟩
    have hsym := K1.swapPQ_symm_y (by show 0 < Q'.length; omega)
    have hlast : K1.Q_int[K1.Q_int.length - 1]'(by show Q'.length - 1 < Q'.length; omega) = v₀ := by
      show Q'[Q'.length - 1]'(by omega) = v₀
      rw [hQ'_get (Q'.length - 1) (by omega), getElem_eq_of_eq K.Q_int (by omega) hidx (by omega), hget_idx]
    rw [hlast] at hsym
    calc K1.swapPQ.pm v₀ = K1.swapPQ.pm (K1.swapPQ.pm.symm y) := congrArg K1.swapPQ.pm hsym.symm
      _ = y := Equiv.apply_symm_apply _ _
  -- Start with exists_wellFitted_threeFan
  obtain ⟨K⟩ := exists_wellFitted_threeFan hbr h4 v₁ y
  by_cases h0 : K.pm v₀ = y
  · exact ⟨K, h0⟩
  by_cases hQ : v₀ ∈ K.Q_int
  · exact hfromQ K hQ
  by_cases hR : v₀ ∈ K.R_int
  · exact hfromQ K.swapQR hR
  by_cases hP : v₀ ∈ K.P_int
  · -- swapPQ puts K.P_int.reverse ++ [K.pm.symm y] into Q'_int!
    have hxy : K.pm v₁ ≠ y := by
      intro h
      rcases K.hP_spec with ⟨_, hnil⟩ | ⟨hne, _⟩
      · rw [hnil] at hP; exact nomatch hP
      · exact hne h
    have hvQ' : v₀ ∈ K.swapPQ.Q_int := by
      dsimp only [WellFittedThreeFan.swapPQ]
      rw [dif_neg hxy]
      split_ifs <;> exact List.mem_append.mpr (Or.inl (List.mem_reverse.mpr hP))
    exact hfromQ K.swapPQ hvQ'
  · -- v₀ ∉ {v₁, K.pm.symm y} ∪ P_int ∪ Q_int ∪ R_int!
    have hv_ne_symm : v₀ ≠ K.pm.symm y := fun h ↦ h0 (by rw [h, Equiv.apply_symm_apply])
    -- Find a DirPath in D(H, K.pm) avoiding K.pm.symm y from v₁ to v₀!
    -- Wait: if K.pm v₁ = y then K.pm.symm y = v₁, so instead use D(H, K.pm) directly from v₁ to v₀!
    -- Actually, if we avoid K.pm.symm y only when K.pm v₁ ≠ y, or even simpler:
    -- First ensure K.pm v₁ ≠ y (if K.pm v₁ = y and Q_int ≠ [] then swapPQ makes pm' v₁ ≠ y;
    -- if both Q_int = [] and R_int = [], wait: K.pm v₁ = y already has H.adj v₁ y, so take ANY DirPath from v₁ to v₀ in D(H, K.pm)!
    -- Because K.pm.symm y = v₁ is the START of the path, so its last vertex in K_U is v₁ or in P/Q/R, NEVER a separate pm.symm y!)
    let pm := K.pm
    -- Find a DirPath in H - {pm.symm y, y} if pm v₁ ≠ y, else in H!
    have hdir : ∃ (L : List U) (hL_ne : L ≠ []), L.Nodup ∧ L[0]'(List.length_pos_of_ne_nil hL_ne) = v₁ ∧
        L[L.length - 1]'(by have := List.length_pos_of_ne_nil hL_ne; omega) = v₀ ∧
        (∀ i (hi : i + 1 < L.length), H.adj (L[i]'(by omega)) (pm (L[i + 1]'hi))) ∧
        (pm v₁ ≠ y → pm.symm y ∉ L) := by
      by_cases hxy : pm v₁ = y
      · -- D(H, pm) is strongly connected via exists_dirPath_of_strictHall!
        have hSH := strictHall_of_isBrace hbr h4
        obtain ⟨P, hPh, hPl⟩ := exists_dirPath_of_strictHall hSH pm K.hpm v₁ v₀
        exact ⟨P.verts, P.hne, P.hnodup,
          by rw [← List.head_eq_getElem_zero]; exact hPh,
          by rw [← List.getLast_eq_getElem]; exact hPl,
          P.hstep, fun h ↦ False.elim (h hxy)⟩
      · -- Delete {pm.symm y, y}: strict Hall still holds on U' = {u // u ≠ pm.symm y}, W' = {w // w ≠ y}!
        let U' := {u : U // u ≠ pm.symm y}
        let W' := {w : W // w ≠ y}
        let H' : BipGraph U' W' := { adj := fun u w ↦ H.adj u.1 w.1, decAdj := fun u w ↦ H.decAdj u.1 w.1 }
        let pm' : U' ≃ W' :=
          { toFun := fun u ↦ ⟨pm u.1, fun h ↦ u.2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm))⟩
            invFun := fun w ↦ ⟨pm.symm w.1, fun h ↦ w.2 (by rw [← Equiv.apply_symm_apply pm w.1, h, Equiv.apply_symm_apply])⟩
            left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (pm.symm_apply_apply u)
            right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (pm.apply_symm_apply w) }
        have hpm' : ∀ u : U', H'.adj u (pm' u) := fun u ↦ K.hpm u.1
        have hSH' : ∀ S : Finset U', S.Nonempty → S.card < Fintype.card U' → S.card < (nbrU H' S).card := by
          intro S hSne hSlt
          have hcardU' : Fintype.card U' = Fintype.card U - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          let SU : Finset U := S.image Subtype.val
          have hSU_card : SU.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
          have hbrS : SU.card + 2 ≤ (nbrU H SU).card := hbr.2 SU (hSne.image _) (by omega)
          have hsub : nbrU H SU ⊆ insert y ((nbrU H' S).image Subtype.val) := by
            intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
            rcases Finset.mem_image.mp hu with ⟨u', hu'S, rfl⟩
            by_cases hwy : w = y
            · subst hwy; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w, hwy⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, u', hu'S, huw⟩, rfl⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle; omega
        have hv1_ne : v₁ ≠ pm.symm y := fun h ↦ hxy (by rw [h, Equiv.apply_symm_apply])
        have hSH'_W : ∀ T : Finset W', T.Nonempty → T.card < Fintype.card W' → T.card < (nbrU H'.dual T).card := by
          intro T hTne hTlt
          have hcardW' : Fintype.card W' = Fintype.card W - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          let TW : Finset W := T.image Subtype.val
          have hTW_card : TW.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
          have hbrT : TW.card + 2 ≤ (nbrU H.dual TW).card := (isBrace_dual hbr).2 TW (hTne.image _) (by omega)
          have hsub : nbrU H.dual TW ⊆ insert (pm.symm y) ((nbrU H'.dual T).image Subtype.val) := by
            intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨w, hw, hwu⟩
            rcases Finset.mem_image.mp hw with ⟨w', hw'T, rfl⟩
            by_cases hus : u = pm.symm y
            · subst hus; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨u, hus⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', hw'T, hwu⟩, rfl⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle; omega
        have hSH'_str : StrictHall H' := ⟨by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
              Fintype.card_subtype_compl, Fintype.card_subtype_eq, hbr.1], hSH', hSH'_W⟩
        obtain ⟨P, hPh, hPl⟩ := exists_dirPath_of_strictHall (K := H') hSH'_str pm' hpm' ⟨v₁, hv1_ne⟩ ⟨v₀, hv_ne_symm⟩
        refine ⟨P.verts.map Subtype.val, fun h ↦ P.hne (List.map_eq_nil_iff.mp h), P.hnodup.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
        · simp only [List.getElem_map]
          have h0 : P.verts[0]'(List.length_pos_of_ne_nil P.hne) = ⟨v₁, hv1_ne⟩ := by
            rw [← List.head_eq_getElem_zero]; exact hPh
          exact congrArg Subtype.val h0
        · simp only [List.length_map, List.getElem_map]
          have hl : P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil P.hne; omega) = ⟨v₀, hv_ne_symm⟩ := by
            rw [← List.getLast_eq_getElem]; exact hPl
          exact congrArg Subtype.val hl
        · intro i hi; simp only [List.length_map] at hi
          simp only [List.getElem_map]; exact P.hstep i hi
        · intro _ hmem; rcases List.mem_map.mp hmem with ⟨u, _, hu⟩; exact u.2 hu
    rcases hdir with ⟨L, hL_ne, hL_nd, hL0, hLlast, hLstep, hL_no_sy⟩
    -- Take the LAST index k of L in K_U = {v₁} ∪ P_int ∪ Q_int ∪ R_int!
    let inKU : U → Prop := fun u ↦ u = v₁ ∨ u ∈ K.P_int ∨ u ∈ K.Q_int ∨ u ∈ K.R_int
    let S_idx := (Finset.range L.length).filter (fun i ↦ ∃ hi : i < L.length, inKU (L[i]'hi))
    have h0_mem : 0 ∈ S_idx := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil hL_ne), List.length_pos_of_ne_nil hL_ne, Or.inl hL0⟩
    let k := S_idx.max' ⟨0, h0_mem⟩
    have hk_mem : k ∈ S_idx := Finset.max'_mem S_idx ⟨0, h0_mem⟩
    have hk_lt : k < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hk_inKU : inKU (L[k]'hk_lt) := (Finset.mem_filter.mp hk_mem).2.2
    have hk_last : k < L.length - 1 := by
      by_contra hge
      have hkeq : k = L.length - 1 := by omega
      have hLk : L[k]'hk_lt = v₀ := by rw [getElem_eq_of_eq L hk_lt (by omega) hkeq, hLlast]
      rw [hLk] at hk_inKU
      rcases hk_inKU with h1 | h2 | h3 | h4
      · exact hv h1.symm
      · exact hP h2
      · exact hQ h3
      · exact hR h4
    let tailL : List U := L.drop (k + 1)
    have ht_len : tailL.length = L.length - (k + 1) := List.length_drop
    have ht_pos : 0 < tailL.length := by omega
    have ht_get : ∀ i (hi : i < tailL.length), tailL[i]'hi = L[k + 1 + i]'(by omega) := fun i hi ↦ List.getElem_drop
    have ht_nd : tailL.Nodup := hL_nd.sublist (List.drop_sublist _ _)
    have ht_notKU : ∀ u ∈ tailL, ¬ inKU u := by
      intro u hu hku
      rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
      rw [ht_get i hi] at hku
      have hmem : k + 1 + i ∈ S_idx := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, hku⟩
      have hle := Finset.le_max' S_idx (k + 1 + i) hmem
      omega
    have ht_ne_sy : ∀ u ∈ tailL, u ≠ pm.symm y := by
      intro u hu heq
      by_cases hxy : pm v₁ = y
      · have : pm.symm y = v₁ := pm.injective (by rw [Equiv.apply_symm_apply, hxy])
        exact ht_notKU u hu (Or.inl (heq.trans this))
      · exact hL_no_sy hxy (heq ▸ List.mem_of_mem_drop hu)
    have ht_last : tailL[tailL.length - 1]'(by omega) = v₀ := by
      rw [ht_get (tailL.length - 1) (by omega)]
      have hidx_eq : k + 1 + (tailL.length - 1) = L.length - 1 := by omega
      rw [getElem_eq_of_eq L (by omega) (by have := List.length_pos_of_ne_nil hL_ne; omega) hidx_eq, hLlast]
    have ht_v0 : v₀ ∈ tailL := ht_last ▸ List.getElem_mem (by omega)
    -- Helper: splice tailL onto an unmatched path (Q_int) at z ∈ {v₁} ∪ Q_int!
    have hspliceQ : ∀ K' : WellFittedThreeFan H v₁ y, K'.pm = pm →
        (∀ u ∈ tailL, u ≠ v₁ ∧ u ≠ pm.symm y ∧ u ∉ K'.P_int ∧ u ∉ K'.Q_int ∧ u ∉ K'.R_int) →
        (L[k]'hk_lt = v₁ ∨ L[k]'hk_lt ∈ K'.Q_int) →
        ∃ K'' : WellFittedThreeFan H v₁ y, K''.pm v₀ = y := by
      intro K' hpm_eq ht_av hzQ
      rcases hzQ with hz1 | hzQ
      · -- Replace Q_int with tailL!
        let K1 : WellFittedThreeFan H v₁ y :=
          { pm := K'.pm, hpm := K'.hpm, P_int := K'.P_int, Q_int := tailL, R_int := K'.R_int
            hP_nd := K'.hP_nd, hQ_nd := ht_nd, hR_nd := K'.hR_nd
            hP_av := K'.hP_av
            hQ_av := fun u hu ↦ ⟨(ht_av u hu).1, hpm_eq ▸ (ht_av u hu).2.1⟩
            hR_av := K'.hR_av
            hPQ := fun u hp ht ↦ (ht_av u ht).2.2.1 hp
            hPR := K'.hPR
            hQR := fun u ht hr ↦ (ht_av u ht).2.2.2.2 hr
            hP_spec := K'.hP_spec
            hQ_spec := ⟨(fun h ↦ by exfalso; have : tailL.length = 0 := (by rw [h]; rfl); omega),
              fun h ↦ by
                rw [ht_get 0 h, hpm_eq]
                have hst := hLstep k (by omega)
                rw [hz1] at hst; simpa using hst,
              fun i hi ↦ by
                rw [ht_get i (by omega), ht_get (i + 1) hi, hpm_eq]
                simpa [Nat.add_assoc] using hLstep (k + 1 + i) (by omega),
              fun h ↦ by rw [ht_last]; exact hvy⟩
            hR_spec := K'.hR_spec }
        exact hfromQ K1 ht_v0
      · -- Replace Q_int with Q_int.take (idx + 1) ++ tailL!
        let idx := K'.Q_int.idxOf (L[k]'hk_lt)
        have hidx : idx < K'.Q_int.length := List.idxOf_lt_length_of_mem hzQ
        have hget_idx : K'.Q_int[idx]'hidx = L[k]'hk_lt := List.getElem_idxOf hidx
        let pref := K'.Q_int.take (idx + 1)
        let Q' := pref ++ tailL
        have hpref_len : pref.length = idx + 1 := List.length_take_of_le (by omega)
        have hQ'_len : Q'.length = pref.length + tailL.length := List.length_append
        have hQ'_nd : Q'.Nodup := List.nodup_append.mpr
          ⟨K'.hQ_nd.take, ht_nd, fun a ha b hb heq ↦ by subst heq; exact (ht_av a hb).2.2.2.1 (List.mem_of_mem_take ha)⟩
        let K1 : WellFittedThreeFan H v₁ y :=
          { pm := K'.pm, hpm := K'.hpm, P_int := K'.P_int, Q_int := Q', R_int := K'.R_int
            hP_nd := K'.hP_nd, hQ_nd := hQ'_nd, hR_nd := K'.hR_nd
            hP_av := K'.hP_av
            hQ_av := fun u hu ↦ by
              rcases List.mem_append.mp hu with h1 | h2
              · exact K'.hQ_av u (List.mem_of_mem_take h1)
              · exact ⟨(ht_av u h2).1, hpm_eq ▸ (ht_av u h2).2.1⟩
            hR_av := K'.hR_av
            hPQ := fun u hp hq ↦ by
              rcases List.mem_append.mp hq with h1 | h2
              · exact K'.hPQ u hp (List.mem_of_mem_take h1)
              · exact (ht_av u h2).2.2.1 hp
            hPR := K'.hPR
            hQR := fun u hq hr ↦ by
              rcases List.mem_append.mp hq with h1 | h2
              · exact K'.hQR u (List.mem_of_mem_take h1) hr
              · exact (ht_av u h2).2.2.2.2 hr
            hP_spec := K'.hP_spec
            hQ_spec := ⟨(fun h ↦ by exfalso; have : Q'.length = 0 := (by rw [h]; rfl); omega),
              fun h ↦ by
                dsimp only [Q']; rw [List.getElem_append_left (by omega : 0 < pref.length)]
                dsimp only [pref]; rw [List.getElem_take]; exact K'.hQ_spec.2.1 (by omega),
              fun i hi ↦ by
                by_cases h1 : i + 1 < pref.length
                · dsimp only [Q']
                  rw [List.getElem_append_left (by omega : i < pref.length), List.getElem_append_left h1]
                  dsimp only [pref]; rw [List.getElem_take, List.getElem_take]
                  exact K'.hQ_spec.2.2.1 i (by omega)
                · by_cases h2 : i < pref.length
                  · have hi_eq : i = idx := by omega
                    dsimp only [Q']
                    rw [List.getElem_append_left h2, List.getElem_append_right (by omega : pref.length ≤ i + 1)]
                    rw [getElem_eq_of_eq tailL (by omega) ht_pos (by omega : i + 1 - pref.length = 0), ht_get 0 ht_pos]
                    dsimp only [pref]; rw [List.getElem_take, getElem_eq_of_eq K'.Q_int (by omega) hidx hi_eq, hget_idx, hpm_eq]
                    simpa using hLstep k (by omega)
                  · have h1' : i - pref.length < tailL.length := by rw [hQ'_len] at hi; omega
                    have h2' : i + 1 - pref.length < tailL.length := by rw [hQ'_len] at hi; omega
                    dsimp only [Q']
                    rw [List.getElem_append_right (by omega : pref.length ≤ i),
                        List.getElem_append_right (by omega : pref.length ≤ i + 1),
                        ht_get (i - pref.length) h1', ht_get (i + 1 - pref.length) h2', hpm_eq]
                    have hsub : k + 1 + (i + 1 - pref.length) = (k + 1 + (i - pref.length)) + 1 := by omega
                    rw [getElem_eq_of_eq L (by omega) (by omega) hsub]
                    exact hLstep (k + 1 + (i - pref.length)) (by omega),
              fun h ↦ by
                dsimp only [Q']
                rw [List.getElem_append_right (by omega : pref.length ≤ Q'.length - 1)]
                rw [getElem_eq_of_eq tailL (by omega) (by omega) (by omega : Q'.length - 1 - pref.length = tailL.length - 1), ht_last]
                exact hvy⟩
            hR_spec := K'.hR_spec }
        exact hfromQ K1 (List.mem_append.mpr (Or.inr ht_v0))
    have ht_av_K : ∀ u ∈ tailL, u ≠ v₁ ∧ u ≠ pm.symm y ∧ u ∉ K.P_int ∧ u ∉ K.Q_int ∧ u ∉ K.R_int :=
      fun u hu ↦ ⟨fun h ↦ ht_notKU u hu (Or.inl h), ht_ne_sy u hu,
        fun h ↦ ht_notKU u hu (Or.inr (Or.inl h)),
        fun h ↦ ht_notKU u hu (Or.inr (Or.inr (Or.inl h))),
        fun h ↦ ht_notKU u hu (Or.inr (Or.inr (Or.inr h)))⟩
    rcases hk_inKU with hz1 | hzP | hzQ | hzR
    · exact hspliceQ K rfl ht_av_K (Or.inl hz1)
    · -- z ∈ K.P_int: shift pm along C_alt = [pm.symm y] ++ P_int.take (idx + 1) ++ tailL!
      have hxy : pm v₁ ≠ y := by
        intro h; rcases K.hP_spec with ⟨_, hnil⟩ | ⟨hne, _⟩
        · rw [hnil] at hzP; exact nomatch hzP
        · exact hne h
      have hPspec := K.hP_spec.resolve_left (fun h ↦ hxy h.1)
      let idx := K.P_int.idxOf (L[k]'hk_lt)
      have hidx : idx < K.P_int.length := List.idxOf_lt_length_of_mem hzP
      have hget_idx : K.P_int[idx]'hidx = L[k]'hk_lt := List.getElem_idxOf hidx
      let Ppref := K.P_int.take (idx + 1)
      let Psuf := K.P_int.drop (idx + 1)
      have hPpref_len : Ppref.length = idx + 1 := List.length_take_of_le (by omega)
      have hPsuf_len : Psuf.length = K.P_int.length - (idx + 1) := List.length_drop
      let C : List U := (pm.symm y :: Ppref) ++ tailL
      have hC_nd : C.Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP_av _ (List.mem_of_mem_take h)).2 rfl, K.hP_nd.take⟩, ht_nd, ?_⟩
        intro a ha b hb heq; subst heq
        rcases List.mem_cons.mp ha with rfl | haP
        · exact (ht_av_K _ hb).2.1 rfl
        · exact (ht_av_K _ hb).2.2.1 (List.mem_of_mem_take haP)
      have hC_ne : C ≠ [] := by simp [C]
      let σ := cycPermList C hC_nd hC_ne
      let pm' : U ≃ W := σ.trans pm
      have hC_len : C.length = idx + 2 + tailL.length := by simp [C, hPpref_len]; omega
      have hC_get0 : C[0]'(by omega) = pm.symm y := by simp [C]
      have hC_getP : ∀ i (hi : i ≤ idx), C[i + 1]'(by omega) = K.P_int[i]'(by omega) := by
        intro i hi
        dsimp only [C]; rw [List.getElem_append_left (by simp [hPpref_len]; omega)]
        exact List.getElem_take
      have hC_getT : ∀ j (hj : j < tailL.length), C[idx + 2 + j]'(by omega) = tailL[j]'hj := by
        intro j hj
        dsimp only [C]; rw [List.getElem_append_right (by simp [hPpref_len])]
        exact getElem_eq_of_eq tailL (by simp [hPpref_len]; omega) hj (by simp [hPpref_len])
      have hpm'_adj : ∀ u, H.adj u (pm' u) := by
        intro u
        by_cases hu : u ∈ C
        · rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
          change H.adj C[i] (pm (σ C[i]))
          rw [cycPermList_getElem C hC_nd hC_ne i hi]
          by_cases h0 : i = 0
          · rw [getElem_eq_of_eq C hi (by omega) h0, hC_get0,
                getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 + 1 < C.length) (by rw [h0]; exact Nat.mod_eq_of_lt (by omega)),
                hC_getP 0 (by omega)]
            exact hPspec.2.2.1 (by omega)
          · by_cases hP1 : i ≤ idx
            · rw [getElem_eq_of_eq C hi (by omega : (i - 1) + 1 < C.length) (by omega), hC_getP (i - 1) (by omega),
                  getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : i + 1 < C.length) (Nat.mod_eq_of_lt (by omega)),
                  hC_getP i (by omega)]
              have hst := hPspec.2.2.2.1 (i - 1) (by omega)
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hst
            · by_cases hi_idx : i = idx + 1
              · rw [getElem_eq_of_eq C hi (by omega : idx + 1 < C.length) hi_idx, hC_getP idx (le_refl _), hget_idx,
                    getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : idx + 2 + 0 < C.length) (by rw [hi_idx]; exact Nat.mod_eq_of_lt (by omega)),
                    hC_getT 0 ht_pos, ht_get 0 ht_pos]
                simpa using hLstep k (by omega)
              · have hj : i - (idx + 2) < tailL.length := by omega
                rw [getElem_eq_of_eq C hi (by omega : idx + 2 + (i - (idx + 2)) < C.length) (by omega), hC_getT (i - (idx + 2)) hj]
                by_cases hlast : i = idx + 1 + tailL.length
                · rw [getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length)
                        (by rw [hlast, show idx + 1 + tailL.length + 1 = C.length by omega, Nat.mod_self]),
                      hC_get0, Equiv.apply_symm_apply,
                      getElem_eq_of_eq tailL hj (by omega) (by omega : i - (idx + 2) = tailL.length - 1), ht_last]
                  exact hvy
                · rw [getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : idx + 2 + (i - (idx + 2) + 1) < C.length)
                        (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
                      hC_getT (i - (idx + 2) + 1) (by omega), ht_get _ (by omega), ht_get _ (by omega)]
                  have hsub : k + 1 + (i - (idx + 2) + 1) = (k + 1 + (i - (idx + 2))) + 1 := by omega
                  rw [getElem_eq_of_eq L (by omega) (by omega) hsub]
                  exact hLstep (k + 1 + (i - (idx + 2))) (by omega)
        · change H.adj u (pm (σ u)); rw [cycPermList_notMem C hC_nd hC_ne u hu]; exact K.hpm u
      have hpm'_v0 : pm' v₀ = y := by
        have h1 : C[idx + 2 + (tailL.length - 1)]'(by omega) = v₀ := by
          rw [hC_getT (tailL.length - 1) (by omega), ht_last]
        rw [← h1]; change pm (σ (C[idx + 2 + (tailL.length - 1)]'(by omega))) = y
        rw [cycPermList_getElem C hC_nd hC_ne _ (by omega),
            getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : 0 < C.length)
              (by rw [show idx + 2 + (tailL.length - 1) + 1 = C.length by omega, Nat.mod_self]),
            hC_get0, Equiv.apply_symm_apply]
      have hpm'_symm_y : pm'.symm y = v₀ := pm'.injective (by rw [Equiv.apply_symm_apply, hpm'_v0])
      have hnotC_of : ∀ u, u ≠ pm.symm y → u ∉ Ppref → u ∉ tailL → pm' u = pm u := fun u h1 h2 h3 ↦ by
        have hnotC : u ∉ C := by
          simp only [C, List.mem_append, List.mem_cons, not_or]; exact ⟨⟨h1, h2⟩, h3⟩
        change pm (σ u) = pm u; rw [cycPermList_notMem C hC_nd hC_ne u hnotC]
      have hpm'_v1 : pm' v₁ = pm v₁ := hnotC_of v₁
        (fun h ↦ hxy (by rw [h, Equiv.apply_symm_apply]))
        (fun h ↦ (K.hP_av v₁ (List.mem_of_mem_take h)).1 rfl)
        (fun h ↦ (ht_av_K v₁ h).1 rfl)
      have hpm'_v1_ne : pm' v₁ ≠ y := by rw [hpm'_v1]; exact hxy
      have hpm'_Q : ∀ u ∈ K.Q_int, pm' u = pm u := fun u hu ↦ hnotC_of u
        (K.hQ_av u hu).2 (fun h ↦ K.hPQ u (List.mem_of_mem_take h) hu) (fun h ↦ (ht_av_K u h).2.2.2.1 hu)
      have hpm'_R : ∀ u ∈ K.R_int, pm' u = pm u := fun u hu ↦ hnotC_of u
        (K.hR_av u hu).2 (fun h ↦ K.hPR u (List.mem_of_mem_take h) hu) (fun h ↦ (ht_av_K u h).2.2.2.2 hu)
      have hpm'_Psuf : ∀ u ∈ Psuf, pm' u = pm u := fun u hu ↦ by
        rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
        rw [List.getElem_drop]
        refine hnotC_of _ (K.hP_av _ (List.getElem_mem _)).2 ?_ (fun h ↦ (ht_av_K _ h).2.2.1 (List.getElem_mem _))
        intro hmem
        rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
        rw [List.getElem_take] at heq
        have := (List.Nodup.getElem_inj_iff K.hP_nd).mp heq
        omega
      have hpm'_z : pm' (K.P_int[idx]'hidx) = pm (tailL[0]'ht_pos) := by
        rw [← hC_getP idx (le_refl _)]; change pm (σ (C[idx + 1]'(by omega))) = _
        rw [cycPermList_getElem C hC_nd hC_ne (idx + 1) (by omega),
            getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : idx + 2 + 0 < C.length) (Nat.mod_eq_of_lt (by omega)),
            hC_getT 0 ht_pos]
      have hpm'_T : ∀ j (hj : j + 1 < tailL.length), pm' (tailL[j]'(by omega)) = pm (tailL[j + 1]'hj) := by
        intro j hj
        rw [← hC_getT j (by omega)]; change pm (σ (C[idx + 2 + j]'(by omega))) = _
        rw [cycPermList_getElem C hC_nd hC_ne (idx + 2 + j) (by omega),
            getElem_eq_of_eq C (Nat.mod_lt _ (by omega)) (by omega : idx + 2 + (j + 1) < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            hC_getT (j + 1) hj]
      -- Build P'_int = tailL.dropLast.reverse ++ [K.P_int[idx]] ++ Psuf!
      let P'_int : List U := (tailL.dropLast.reverse ++ [K.P_int[idx]'hidx]) ++ Psuf
      have hTdl_len : tailL.dropLast.reverse.length = tailL.length - 1 := by simp
      have hP'_len : P'_int.length = tailL.length + Psuf.length := by simp [P'_int, hTdl_len]; omega
      have hP'_nd : P'_int.Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨List.nodup_reverse.mpr (ht_nd.sublist (List.dropLast_sublist _)), List.nodup_singleton _,
          fun a ha b hb heq ↦ by
            rw [List.mem_singleton] at hb; subst hb; subst heq
            exact (ht_av_K _ ((List.dropLast_sublist _).subset (List.mem_reverse.mp ha))).2.2.1 (List.getElem_mem hidx)⟩,
          K.hP_nd.sublist (List.drop_sublist _ _), ?_⟩
        intro a ha b hb heq; subst heq
        rcases List.mem_append.mp ha with h1 | h2
        · exact (ht_av_K a ((List.dropLast_sublist _).subset (List.mem_reverse.mp h1))).2.2.1 (List.mem_of_mem_drop hb)
        · rw [List.mem_singleton] at h2; subst h2
          rcases List.mem_iff_getElem.mp hb with ⟨j, hj, heq⟩
          rw [List.getElem_drop] at heq
          have := (List.Nodup.getElem_inj_iff K.hP_nd).mp heq; omega
      have hP'_getT : ∀ i (hi : i < tailL.length - 1), P'_int[i]'(by omega) = tailL[tailL.length - 2 - i]'(by omega) := by
        intro i hi
        dsimp only [P'_int]
        rw [List.getElem_append_left (by simp [hTdl_len]; omega),
            List.getElem_append_left (by simp [hTdl_len]; omega),
            List.getElem_reverse, List.getElem_dropLast]
        congr 1; simp; omega
      have hP'_getz : P'_int[tailL.length - 1]'(by omega) = K.P_int[idx]'hidx := by
        dsimp only [P'_int]
        rw [List.getElem_append_left (by simp [hTdl_len]),
            List.getElem_append_right (by simp [hTdl_len])]
        have hsub : tailL.length - 1 - tailL.dropLast.reverse.length = 0 := by simp [hTdl_len]
        exact getElem_eq_of_eq [K.P_int[idx]'hidx] (by simp [hTdl_len]) (by simp) hsub
      have hP'_getS : ∀ j (hj : j < Psuf.length), P'_int[tailL.length + j]'(by omega) = K.P_int[idx + 1 + j]'(by omega) := by
        intro j hj
        dsimp only [P'_int]
        rw [List.getElem_append_right (by simp [hTdl_len]; omega)]
        have hsub : tailL.length + j - (tailL.length - 1 + 1) = j := by omega
        simp [Psuf, hsub]
      refine ⟨
        { pm := pm', hpm := hpm'_adj, P_int := P'_int, Q_int := K.Q_int, R_int := K.R_int
          hP_nd := hP'_nd, hQ_nd := K.hQ_nd, hR_nd := K.hR_nd
          hP_av := fun u hu ↦ by
            rw [hpm'_symm_y]
            rcases List.mem_append.mp hu with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · have huT := (List.dropLast_sublist _).subset (List.mem_reverse.mp h1a)
                refine ⟨(ht_av_K u huT).1, ?_⟩
                rcases List.mem_iff_getElem.mp (List.mem_reverse.mp h1a) with ⟨i, hi, rfl⟩
                rw [List.length_dropLast] at hi; rw [List.getElem_dropLast]
                intro heq; rw [← ht_last] at heq
                have := (List.Nodup.getElem_inj_iff ht_nd).mp heq; omega
              · rw [List.mem_singleton] at h1b; subst h1b
                exact ⟨(K.hP_av _ (List.getElem_mem hidx)).1, fun h ↦ hP (h ▸ List.getElem_mem hidx)⟩
            · exact ⟨(K.hP_av u (List.mem_of_mem_drop h2)).1, fun h ↦ hP (h ▸ List.mem_of_mem_drop h2)⟩
          hQ_av := fun u hu ↦ ⟨(K.hQ_av u hu).1, by rw [hpm'_symm_y]; exact fun h ↦ hQ (h ▸ hu)⟩
          hR_av := fun u hu ↦ ⟨(K.hR_av u hu).1, by rw [hpm'_symm_y]; exact fun h ↦ hR (h ▸ hu)⟩
          hPQ := fun u hp hq ↦ by
            rcases List.mem_append.mp hp with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact (ht_av_K u ((List.dropLast_sublist _).subset (List.mem_reverse.mp h1a))).2.2.2.1 hq
              · rw [List.mem_singleton] at h1b; subst h1b; exact K.hPQ _ (List.getElem_mem hidx) hq
            · exact K.hPQ u (List.mem_of_mem_drop h2) hq
          hPR := fun u hp hr ↦ by
            rcases List.mem_append.mp hp with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact (ht_av_K u ((List.dropLast_sublist _).subset (List.mem_reverse.mp h1a))).2.2.2.2 hr
              · rw [List.mem_singleton] at h1b; subst h1b; exact K.hPR _ (List.getElem_mem hidx) hr
            · exact K.hPR u (List.mem_of_mem_drop h2) hr
          hQR := K.hQR
          hP_spec := Or.inr ⟨hpm'_v1_ne, (fun h ↦ by exfalso; have : P'_int.length = 0 := (by rw [h]; rfl); omega), ?_, ?_, ?_⟩
          hQ_spec := ⟨K.hQ_spec.1,
          fun h ↦ by rw [hpm'_Q _ (List.getElem_mem h)]; exact K.hQ_spec.2.1 h,
          fun i hi ↦ by rw [hpm'_Q _ (List.getElem_mem hi)]; exact K.hQ_spec.2.2.1 i hi,
            K.hQ_spec.2.2.2⟩
          hR_spec := ⟨K.hR_spec.1,
          fun h ↦ by rw [hpm'_R _ (List.getElem_mem h)]; exact K.hR_spec.2.1 h,
          fun i hi ↦ by rw [hpm'_R _ (List.getElem_mem hi)]; exact K.hR_spec.2.2.1 i hi,
            K.hR_spec.2.2.2⟩ }, hpm'_v0⟩
      · intro hpos
        rw [hpm'_symm_y]
        by_cases ht1 : tailL.length = 1
        · rw [getElem_eq_of_eq P'_int hpos (by omega : tailL.length - 1 < P'_int.length) (by omega),
              hP'_getz, hpm'_z, getElem_eq_of_eq tailL ht_pos (by omega : tailL.length - 1 < tailL.length) (by omega), ht_last]
          exact K.hpm v₀
        · rw [hP'_getT 0 (by omega), getElem_eq_of_eq tailL (by omega) (by omega : tailL.length - 2 < tailL.length) (by omega), hpm'_T (tailL.length - 2) (by omega),
              getElem_eq_of_eq tailL (by omega) (by omega : tailL.length - 1 < tailL.length) (by omega), ht_last]
          exact K.hpm v₀
      · intro i hi
        by_cases h1 : i + 1 < tailL.length - 1
        · rw [hP'_getT i (by omega), hP'_getT (i + 1) h1, hpm'_T (tailL.length - 2 - (i + 1)) (by omega),
              getElem_eq_of_eq tailL (by omega) (by omega) (by omega : tailL.length - 2 - i = tailL.length - 2 - (i + 1) + 1)]
          exact K.hpm _
        · by_cases h2 : i + 1 = tailL.length - 1
          · rw [hP'_getT i (by omega), getElem_eq_of_eq P'_int hi (by omega : tailL.length - 1 < P'_int.length) h2,
                hP'_getz, hpm'_z, getElem_eq_of_eq tailL (by omega) ht_pos (by omega : tailL.length - 2 - i = 0)]
            exact K.hpm _
          · by_cases h3 : i = tailL.length - 1
            · rw [getElem_eq_of_eq P'_int (by omega) (by omega : tailL.length - 1 < P'_int.length) h3, hP'_getz,
                  getElem_eq_of_eq P'_int hi (by omega : tailL.length + 0 < P'_int.length) (by omega),
                  hP'_getS 0 (by omega), hpm'_Psuf _ (by
                    have : K.P_int[idx + 1 + 0]'(by omega) = Psuf[0]'(by omega) := by simp [Psuf, List.getElem_drop]
                    rw [this]; exact List.getElem_mem _)]
              simpa using hPspec.2.2.2.1 idx (by omega)
            · have hj : i - tailL.length < Psuf.length := by omega
              rw [getElem_eq_of_eq P'_int (by omega) (by omega : tailL.length + (i - tailL.length) < P'_int.length) (by omega),
                  hP'_getS (i - tailL.length) hj,
                  getElem_eq_of_eq P'_int hi (by omega : tailL.length + (i - tailL.length + 1) < P'_int.length) (by omega),
                  hP'_getS (i - tailL.length + 1) (by omega), hpm'_Psuf _ (by
                    have : K.P_int[idx + 1 + (i - tailL.length + 1)]'(by omega) = Psuf[i - tailL.length + 1]'(by omega) := by
                      simp [Psuf, List.getElem_drop]
                    rw [this]; exact List.getElem_mem _)]
              have hst := hPspec.2.2.2.1 (idx + 1 + (i - tailL.length)) (by omega)
              simpa [Nat.add_assoc] using hst
      · intro hpos
        rw [hpm'_v1]
        by_cases hS0 : Psuf.length = 0
        · rw [getElem_eq_of_eq P'_int (by omega) (by omega : tailL.length - 1 < P'_int.length) (by omega),
              hP'_getz, getElem_eq_of_eq K.P_int hidx (by omega : K.P_int.length - 1 < K.P_int.length) (by omega)]
          exact hPspec.2.2.2.2 (by omega)
        · rw [getElem_eq_of_eq P'_int (by omega) (by omega : tailL.length + (Psuf.length - 1) < P'_int.length) (by omega),
              hP'_getS (Psuf.length - 1) (by omega),
              getElem_eq_of_eq K.P_int (by omega) (by omega : K.P_int.length - 1 < K.P_int.length) (by omega)]
          exact hPspec.2.2.2.2 (by omega)
    · exact hspliceQ K rfl ht_av_K (Or.inr hzQ)
    · exact hspliceQ K.swapQR rfl (fun u hu ↦ ⟨(ht_av_K u hu).1, (ht_av_K u hu).2.1,
        (ht_av_K u hu).2.2.1, (ht_av_K u hu).2.2.2.2, (ht_av_K u hu).2.2.2.1⟩) (Or.inr hzR)
/-! ### Chunk 2: Unified K_{3,3} AltChain Contradiction & Hall-only Lemma 44 -/

/-- **Unified K_{3,3} contradiction from 9 pairwise-disjoint AltChains:**
Given a PM pmG of G mapping {fU 0, fU 1, fU 2} into {fW 0, fW 1, fW 2}, and 9 pairwise-disjoint
AltChains from fU i to fW j avoiding {fU 0, fU 1, fU 2}, G is NOT Pfaffian!
Covers H32a, H32d, and H32c in one unified theorem. -/
theorem not_pfaffian_of_nine_altChains {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (fU : Fin 3 → U) (fW : Fin 3 → W)
    (hfU_inj : Function.Injective fU) (hfW_inj : Function.Injective fW)
    (hpm_branch : ∀ i : Fin 3, pmG (fU i) ∈ Set.range fW)
    (Ls : Fin 3 → Fin 3 → List U)
    (hch : ∀ i j : Fin 3, AltChain G pmG (fU i) (fW j) (Ls i j))
    (hav : ∀ (i j : Fin 3) (u : U), u ∈ Ls i j → u ∉ Set.range fU)
    (hdisj : ∀ (i₁ j₁ i₂ j₂ : Fin 3), (i₁, j₁) ≠ (i₂, j₂) → ∀ u ∈ Ls i₁ j₁, u ∉ Ls i₂ j₂) :
    False := by
  classical
  let ιU : Fin 3 ↪ U := ⟨fU, hfU_inj⟩
  let ιW : Fin 3 ↪ W := ⟨fW, hfW_inj⟩
  have hpm_out : ∀ u : U, u ∉ Set.range ιU → pmG u ∉ Set.range ιW := by
    intro u hu hmem
    let g : Fin 3 → Fin 3 := fun i ↦ (hpm_branch i).choose
    have hg_spec : ∀ i : Fin 3, fW (g i) = pmG (fU i) := fun i ↦ (hpm_branch i).choose_spec
    have hg_inj : Function.Injective g := fun a b h ↦
      hfU_inj (pmG.injective ((hg_spec a).symm.trans ((congrArg fW h).trans (hg_spec b))))
    have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
    rcases hmem with ⟨j, hj⟩
    rcases hg_surj j with ⟨i, rfl⟩
    exact hu ⟨i, pmG.injective ((hg_spec i).symm.trans hj)⟩
  let fRest : {u : U // u ∉ Set.range ιU} → {w : W // w ∉ Set.range ιW} :=
    fun u ↦ ⟨pmG u.1, hpm_out u.1 u.2⟩
  have hfRest_inj : Function.Injective fRest := fun a b h ↦
    Subtype.ext (pmG.injective (congrArg Subtype.val h))
  have hcard_eq : Fintype.card {u : U // u ∉ Set.range ιU} = Fintype.card {w : W // w ∉ Set.range ιW} := by
    have hU3 : Fintype.card {u : U // u ∈ Set.range ιU} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιU ιU.injective).symm, Fintype.card_fin]
    have hW3 : Fintype.card {w : W // w ∈ Set.range ιW} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιW ιW.injective).symm, Fintype.card_fin]
    have hU := Fintype.card_subtype_compl (fun u : U ↦ u ∈ Set.range ιU)
    have hW := Fintype.card_subtype_compl (fun w : W ↦ w ∈ Set.range ιW)
    have hUW : Fintype.card U = Fintype.card W := Fintype.card_congr pmG
    omega
  let M_rest : {u : U // u ∉ Set.range ιU} ≃ {w : W // w ∉ Set.range ιW} :=
    Equiv.ofBijective fRest ((Fintype.bijective_iff_injective_and_card fRest).mpr ⟨hfRest_inj, hcard_eq⟩)
  let K₀ : BipGraph (Fin 3) (Fin 3) := { adj := fun _ _ ↦ False, decAdj := inferInstance }
  let cs : ConformalSubgraph K₀ G :=
    { ιU := ιU
      ιW := ιW
      map_adj := fun _ _ h ↦ False.elim h
      M_rest := M_rest
      M_rest_adj := fun u ↦ hpmG u.1 }
  exact not_pfaffian_of_k33_minor (hasMatchingMinor_k33_of_nine_altPaths K₀ cs
    (fun i j ↦
      (hch i j).toAltPath cs i j pmG (Ls i j) (hav i j) (fun _ _ ↦ rfl))
    (by
      intro i₁ j₁ i₂ j₂ hne a b heq
      have hval : (Ls i₁ j₁)[a.val]'a.isLt = (Ls i₂ j₂)[b.val]'b.isLt := congrArg Subtype.val heq
      exact hdisj i₁ j₁ i₂ j₂ hne _ (List.getElem_mem a.isLt) (hval ▸ List.getElem_mem b.isLt))) hpf

set_option maxHeartbeats 400000 in
/-- **Hall-only McCuaig Lemma 44 (no v₁-dart on Side s):**
In a planar brace H (4 ≤ |U|), given a pm-alternating cycle C through v₁ = uC 0 and v₀ = uC t
where v₁ and v₀ are not cofacial, and a 2-coloring S of M.F from sphereBipMap_cycle_separates
for C, if v₁ has NO dart outside C on Side s, then there exists a pm-alternating ear path
strictly on Side s separating v₁ and v₀ (connecting Arc A and Arc B)! -/
theorem lemma44_of_no_v1_dart {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    [Nonempty (U ⊕ W)] [Nonempty M.F]
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht1 : 1 ≤ t) (htn : t < n)
    (hnc : ∀ d₁ d₀ : Dart H, M.faceOf d₁ = M.faceOf d₀ →
      d₁.tail = Sum.inl (uC ⟨0, by omega⟩) → d₀.head = Sum.inl (uC ⟨t, by omega⟩) → False)
    (xC : Edge H → ZMod 2)
    (hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
      ∃ r : Fin n, (d.1.1 = (uC r, wC r)) ∨ (d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)))
    (S : M.F → ZMod 2)
    (hS_rev : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d)))
    (hS_flip : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf d) ≠ S (M.faceOf (Dart.rev d)))
    (hS_avoid : ∀ (B : Set (U ⊕ W)), (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B) →
      ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H B v₁ v₂ →
      ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ → S (M.faceOf d₁) = S (M.faceOf d₂))
    (s : ZMod 2)
    (hno_v1 : ∀ d : Dart H, d.tail = Sum.inl (uC ⟨0, by omega⟩) → xC d.edge = 0 → S (M.faceOf d) ≠ s) :
    (∃ (i j : Fin n) (L : List U), 1 ≤ i.val ∧ i.val < t ∧ (t < j.val ∨ j.val = 0) ∧
      AltChain H pm (uC i) (wC j) L ∧ (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) ∧
      (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) ∧
      (L = [] → ∃ d : Dart H, d.1.1 = (uC i, wC j) ∧ S (M.faceOf d) = s)) ∨
    (∃ (i j : Fin n) (L : List U), t < i.val ∧ 1 ≤ j.val ∧ j.val ≤ t ∧
      AltChain H pm (uC i) (wC j) L ∧ (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) ∧
      (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) ∧
      (L = [] → ∃ d : Dart H, d.1.1 = (uC i, wC j) ∧ S (M.faceOf d) = s)) := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hno_AB, hno_BA⟩
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let ft : Fin n := ⟨t, by omega⟩
  let v₁ : U := uC f0
  let v₀ : U := uC ft
  let VC : Set (U ⊕ W) := { v | (∃ r : Fin n, v = Sum.inl (uC r)) ∨ (∃ r : Fin n, v = Sum.inr (wC r)) }
  have hVC_cover : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ VC := by
    intro d hd
    rcases (hxC_iff d).mp hd with ⟨r, h | h⟩ <;>
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  have hu_sameS : ∀ u : U, (∀ r : Fin n, u ≠ uC r) →
      ∀ d₁ d₂ : Dart H, d₁.tail = Sum.inl u → d₂.tail = Sum.inl u → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro u hu d₁ d₂ h1 h2
    apply hS_avoid VC hVC_cover (BipReachAvoiding.refl (by
      rintro (⟨r, hr⟩ | ⟨r, hr⟩)
      · exact hu r (Sum.inl.inj hr)
      · exact Sum.inl_ne_inr hr)) d₁ d₂ h1 h2
  have hpm_sameS : ∀ u : U, (∀ r : Fin n, u ≠ uC r) →
      ∀ d₁ d₂ : Dart H, d₁.tail = Sum.inl u → d₂.tail = Sum.inr (pm u) → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro u hu d₁ d₂ h1 h2
    have hnotU : Sum.inl u ∉ VC := by rintro (⟨r, hr⟩ | ⟨r, hr⟩); exact hu r (Sum.inl.inj hr); exact Sum.inl_ne_inr hr
    have hnotW : Sum.inr (pm u) ∉ VC := by
      rintro (⟨r, hr⟩ | ⟨r, hr⟩)
      · exact Sum.inr_ne_inl hr
      · exact hu r (pm.injective ((Sum.inr.inj hr).trans (hpmC r).symm))
    exact hS_avoid VC hVC_cover (BipReachAvoiding.stepU (BipReachAvoiding.refl hnotU) (hpm u) hnotW) d₁ d₂ h1 h2
  have hadj_sameS : ∀ u : U, (∀ r : Fin n, u ≠ uC r) → ∀ w : W, (∀ r : Fin n, w ≠ wC r) → H.adj u w →
      ∀ d₁ d₂ : Dart H, d₁.tail = Sum.inl u → d₂.tail = Sum.inr w → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro u hu w hw hadj d₁ d₂ h1 h2
    have hnotU : Sum.inl u ∉ VC := by rintro (⟨r, hr⟩ | ⟨r, hr⟩); exact hu r (Sum.inl.inj hr); exact Sum.inl_ne_inr hr
    have hnotW : Sum.inr w ∉ VC := by rintro (⟨r, hr⟩ | ⟨r, hr⟩); exact Sum.inr_ne_inl hr; exact hw r (Sum.inr.inj hr)
    exact hS_avoid VC hVC_cover (BipReachAvoiding.stepU (BipReachAvoiding.refl hnotU) hadj hnotW) d₁ d₂ h1 h2
  let du : U → Dart H := fun u ↦ ⟨((u, pm u), false), hpm u⟩
  let Side_U : Finset U := Finset.univ.filter (fun u ↦ (∀ r : Fin n, u ≠ uC r) ∧ S (M.faceOf (du u)) = s)
  have hSide_all : ∀ u ∈ Side_U, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s := by
    intro u hu d hd
    have h := (Finset.mem_filter.mp hu).2
    rw [hu_sameS u h.1 d (du u) hd rfl, h.2]
  have hSide_pm_all : ∀ u ∈ Side_U, ∀ d : Dart H, d.tail = Sum.inr (pm u) → S (M.faceOf d) = s := by
    intro u hu d hd
    have h := (Finset.mem_filter.mp hu).2
    rw [← hpm_sameS u h.1 (du u) d rfl hd, h.2]
  have hSide_adj_Side : ∀ u ∈ Side_U, ∀ v : U, (∀ r : Fin n, v ≠ uC r) → H.adj u (pm v) → v ∈ Side_U := by
    intro u hu v hv hadj
    have hu' := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, ?_⟩
    have hvW : ∀ r : Fin n, pm v ≠ wC r := fun r h ↦ hv r (pm.injective (h.trans (hpmC r).symm))
    have h1 := hadj_sameS u hu'.1 (pm v) hvW hadj (du u) (Dart.rev (du v)) rfl rfl
    have h2 := hpm_sameS v hv (du v) (Dart.rev (du v)) rfl rfl
    rw [h2, ← h1, hu'.2]
  have hSide_adj_rev : ∀ u : U, (∀ r : Fin n, u ≠ uC r) → ∀ v ∈ Side_U, H.adj u (pm v) → u ∈ Side_U := by
    intro u hu v hv hadj
    have hv' := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, ?_⟩
    have hvW : ∀ r : Fin n, pm v ≠ wC r := fun r h ↦ hv'.1 r (pm.injective (h.trans (hpmC r).symm))
    have h1 := hadj_sameS u hu (pm v) hvW hadj (du u) (Dart.rev (du v)) rfl rfl
    have h2 := hpm_sameS v hv'.1 (du v) (Dart.rev (du v)) rfl rfl
    rw [h1, ← h2, hv'.2]
  let DReach : U → U → Prop := fun a b ↦
    ∃ (L : List U) (hne : L ≠ []), L.Nodup ∧ (∀ x ∈ L, x ∈ Side_U) ∧
      L[0]'(List.length_pos_of_ne_nil hne) = a ∧
      L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = b ∧
      ∀ i (hi : i + 1 < L.length), H.adj (L[i]'(by omega)) (pm (L[i + 1]'hi))
  have hDReach_refl : ∀ u ∈ Side_U, DReach u u := fun u hu ↦
    ⟨[u], List.cons_ne_nil _ _, List.nodup_singleton _, fun x hx ↦ by rw [List.mem_singleton] at hx; rwa [hx],
      rfl, rfl, fun i hi ↦ by simp at hi⟩
  have hDReach_step : ∀ {a b c : U}, DReach a b → c ∈ Side_U → H.adj b (pm c) → DReach a c := by
    intro a b c ⟨L, hne, hnd, hmem, h0, hlast, hst⟩ hc hadj
    by_cases hcin : c ∈ L
    · let idx := L.idxOf c
      have hidx : idx < L.length := List.idxOf_lt_length_of_mem hcin
      refine ⟨L.take (idx + 1), (by
          intro h; have h0' : (L.take (idx + 1)).length = 0 := by rw [h]; rfl
          rw [List.length_take_of_le (by omega)] at h0'; omega),
        hnd.take, fun x hx ↦ hmem x (List.mem_of_mem_take hx), ?_, ?_, ?_⟩
      · rw [List.getElem_take]; exact h0
      · rw [List.getElem_take, getElem_eq_of_eq L (by rw [List.length_take_of_le (by omega)]; omega) hidx
            (by rw [List.length_take_of_le (by omega)]; omega)]
        exact List.getElem_idxOf hidx
      · intro i hi; rw [List.length_take_of_le (by omega)] at hi
        rw [List.getElem_take, List.getElem_take]; exact hst i (by omega)
    · refine ⟨L ++ [c], by simp, List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy h ↦ by
          rw [List.mem_singleton] at hy; subst hy; subst h; exact hcin hx⟩,
        fun x hx ↦ by rcases List.mem_append.mp hx with h1 | h2; exact hmem x h1; rw [List.mem_singleton] at h2; rwa [h2],
        ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (List.length_pos_of_ne_nil hne)]; exact h0
      · rw [List.getElem_append_right (by simp)]; simp
      · intro i hi; simp only [List.length_append, List.length_singleton] at hi
        by_cases h1 : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hst i h1
        · have hi_eq : i = L.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
              getElem_eq_of_eq L (by omega) (by have := List.length_pos_of_ne_nil hne; omega) hi_eq, hlast]
          have hsub : i + 1 - L.length = 0 := by omega
          simp [hsub, hadj]
  have hDtrans : ∀ {a b c : U}, DReach a b → DReach b c → DReach a c := by
    intro a b c hab ⟨L, hne, _, hmem, h0, hlast, hst⟩
    have hrec : ∀ k (hk : k < L.length), DReach a (L[k]'hk) := by
      intro k; induction k with
      | zero => intro hk; rw [h0]; exact hab
      | succ k ih => intro hk; exact hDReach_step (ih (by omega)) (hmem _ (List.getElem_mem hk)) (hst k hk)
    rw [← hlast]; exact hrec (L.length - 1) (by have := List.length_pos_of_ne_nil hne; omega)
  let isAW : Fin n → Prop := fun j ↦ 1 ≤ j.val ∧ j.val ≤ t
  let isBW : Fin n → Prop := fun j ↦ t < j.val ∨ j.val = 0
  let S_A : Finset U := Side_U.filter (fun u ↦ ∃ v ∈ Side_U, DReach u v ∧ ∃ j : Fin n, isAW j ∧ H.adj v (wC j))
  let S_B : Finset U := Side_U.filter (fun u ↦ ∃ v ∈ Side_U, DReach u v ∧ ∃ j : Fin n, isBW j ∧ H.adj v (wC j))
  -- Fact 1: Every u ∈ Side_U is in S_A ∪ S_B
  have hSide_cov : ∀ u ∈ Side_U, u ∈ S_A ∨ u ∈ S_B := by
    intro u hu
    let R : Finset U := Side_U.filter (fun v ↦ DReach u v)
    have huR : u ∈ R := Finset.mem_filter.mpr ⟨hu, hDReach_refl u hu⟩
    have hR_le : R.card + 2 ≤ Fintype.card U := by
      have hsub : R ⊆ (Finset.univ.erase v₁).erase v₀ := by
        intro x hx; have hxC := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
        exact Finset.mem_erase.mpr ⟨hxC ft, Finset.mem_erase.mpr ⟨hxC f0, Finset.mem_univ _⟩⟩
      have hne01 : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val (huC_inj h); dsimp [ft, f0] at this; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
      omega
    have hbrR : R.card + 2 ≤ (nbrU H R).card := hbr.2 R ⟨u, huR⟩ hR_le
    have hex : ∃ v ∈ R, ∃ j : Fin n, H.adj v (wC j) := by
      by_contra hno; push Not at hno
      have hsub : nbrU H R ⊆ R.image pm := by
        intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨x, hxR, hxw⟩
        have hxS := (Finset.mem_filter.mp hxR).1
        have hxD := (Finset.mem_filter.mp hxR).2
        have hnotC : ∀ r : Fin n, pm.symm w ≠ uC r := fun r h ↦
          hno x hxR r (by rw [← hpmC r, ← h, Equiv.apply_symm_apply]; exact hxw)
        have hmemS : pm.symm w ∈ Side_U := hSide_adj_Side x hxS (pm.symm w) hnotC (by simpa using hxw)
        have hmemR : pm.symm w ∈ R := Finset.mem_filter.mpr ⟨hmemS, hDReach_step hxD hmemS (by simpa using hxw)⟩
        exact Finset.mem_image.mpr ⟨pm.symm w, hmemR, Equiv.apply_symm_apply pm w⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    rcases hex with ⟨v, hvR, j, hvj⟩
    have hvS := (Finset.mem_filter.mp hvR).1
    have hvD := (Finset.mem_filter.mp hvR).2
    by_cases hj : isAW j
    · exact Or.inl (Finset.mem_filter.mpr ⟨hu, v, hvS, hvD, j, hj, hvj⟩)
    · have hjB : isBW j := by dsimp [isAW, isBW] at *; omega
      exact Or.inr (Finset.mem_filter.mpr ⟨hu, v, hvS, hvD, j, hjB, hvj⟩)
  have hDReach_to_chain : ∀ {i j : Fin n} {a b : U}, DReach a b → H.adj (uC i) (pm a) → H.adj b (wC j) →
      ∃ L : List U, AltChain H pm (uC i) (wC j) L ∧ (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) ∧
        (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) ∧ L ≠ [] := by
    intro i j a b ⟨L, hne, hnd, hmem, h0, hlast, hst⟩ hia hbj
    refine ⟨L, ⟨hnd, fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hne,
      fun _ ↦ by rw [h0]; exact hia, hst, fun _ ↦ by rw [hlast]; exact hbj⟩,
      fun u hu ↦ (Finset.mem_filter.mp (hmem u hu)).2.1,
      fun u hu ↦ hSide_all u (hmem u hu), hne⟩
  -- Fact 2: S_A ∩ S_B = ∅
  have hSAB_disj : ∀ u, u ∈ S_A → u ∉ S_B := by
    intro u huA huB
    rcases (Finset.mem_filter.mp huA).2 with ⟨vA, _, hDA, jA, hjA, hvA⟩
    rcases (Finset.mem_filter.mp huB).2 with ⟨vB, _, hDB, jB, hjB, hvB⟩
    have huS := (Finset.mem_filter.mp huA).1
    let Z : Finset U := Side_U.filter (fun x ↦ DReach x u)
    have huZ : u ∈ Z := Finset.mem_filter.mpr ⟨huS, hDReach_refl u huS⟩
    have hZ_le : Z.card + 2 ≤ Fintype.card W := by
      rw [← hbr.1]
      have hsub : Z ⊆ (Finset.univ.erase v₁).erase v₀ := by
        intro x hx; have hxC := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
        exact Finset.mem_erase.mpr ⟨hxC ft, Finset.mem_erase.mpr ⟨hxC f0, Finset.mem_univ _⟩⟩
      have hne01 : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val (huC_inj h); dsimp [ft, f0] at this; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
      omega
    have hZW_card : (Z.image pm).card = Z.card := Finset.card_image_of_injective Z pm.injective
    have hbrZ : (Z.image pm).card + 2 ≤ (nbrU H.dual (Z.image pm)).card :=
      (isBrace_dual hbr).2 (Z.image pm) ⟨pm u, Finset.mem_image_of_mem pm huZ⟩ (by omega)
    have hsub : nbrU H.dual (Z.image pm) ⊆ insert v₀ Z := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨w, hwZ, hwx⟩
      rcases Finset.mem_image.mp hwZ with ⟨z, hzZ, rfl⟩
      have hzS := (Finset.mem_filter.mp hzZ).1
      have hzD := (Finset.mem_filter.mp hzZ).2
      change H.adj x (pm z) at hwx
      by_cases hxC : ∃ r : Fin n, x = uC r
      · rcases hxC with ⟨r, rfl⟩
        by_cases hrt : r = ft
        · subst hrt; exact Finset.mem_insert_self _ _
        · by_cases hr0 : r = f0
          · subst hr0
            let d : Dart H := ⟨((v₁, pm z), false), hwx⟩
            have hd_notC : xC d.edge = 0 := by
              by_contra hne
              rcases (hxC_iff d).mp hne with ⟨r', h1 | h2⟩
              · exact (Finset.mem_filter.mp hzS).2.1 r' (pm.injective ((Prod.mk.inj h1).2.trans (hpmC r').symm))
              · exact (Finset.mem_filter.mp hzS).2.1 ⟨(r'.val + 1) % n, Nat.mod_lt _ (by omega)⟩
                  (pm.injective ((Prod.mk.inj h2).2.trans (hpmC _).symm))
            have hd_S : S (M.faceOf d) = s := by
              rw [hS_rev d hd_notC]; exact hSide_pm_all z hzS (Dart.rev d) rfl
            exact False.elim (hno_v1 d rfl hd_notC hd_S)
          · by_cases hrA : r.val < t
            · have hr1 : 1 ≤ r.val := by have : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h); omega
              obtain ⟨L, hch, hav, hS, hLne⟩ := hDReach_to_chain (hDtrans hzD hDB) hwx hvB
              exact False.elim (hLne (hno_AB r jB L hr1 hrA hjB hch hav hS).1)
            · have hrt' : t < r.val := by have : r.val ≠ t := fun h ↦ hrt (Fin.ext h); omega
              obtain ⟨L, hch, hav, hS, hLne⟩ := hDReach_to_chain (hDtrans hzD hDA) hwx hvA
              exact False.elim (hLne (hno_BA r jA L hrt' hjA.1 hjA.2 hch hav hS).1)
      · push Not at hxC
        have hxS : x ∈ Side_U := hSide_adj_rev x hxC z hzS hwx
        have hxz : DReach x z := hDReach_step (hDReach_refl x hxS) hzS hwx
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxS, hDtrans hxz hzD⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  -- Fact 3: No dart on Side s crosses between Comp_A and Comp_B
  let Comp_A : Set (U ⊕ W) := { v |
    (∃ r : Fin n, 1 ≤ r.val ∧ r.val < t ∧ v = Sum.inl (uC r)) ∨
    (∃ r : Fin n, isAW r ∧ v = Sum.inr (wC r)) ∨
    (∃ u ∈ S_A, v = Sum.inl u) ∨
    (∃ u ∈ S_A, v = Sum.inr (pm u)) }
  let Comp_B : Set (U ⊕ W) := { v |
    (∃ r : Fin n, t < r.val ∧ v = Sum.inl (uC r)) ∨
    (∃ r : Fin n, isBW r ∧ v = Sum.inr (wC r)) ∨
    (∃ u ∈ S_B, v = Sum.inl u) ∨
    (∃ u ∈ S_B, v = Sum.inr (pm u)) }
  have hno_cross : ∀ d : Dart H, S (M.faceOf d) = s →
      ((d.tail ∈ Comp_A ∧ d.head ∈ Comp_B) ∨ (d.tail ∈ Comp_B ∧ d.head ∈ Comp_A)) → False := by
    have hedge : ∀ (u : U) (w : W) (d : Dart H), d.1.1 = (u, w) → S (M.faceOf d) = s →
        ((Sum.inl u ∈ Comp_A ∧ Sum.inr w ∈ Comp_B) ∨ (Sum.inl u ∈ Comp_B ∧ Sum.inr w ∈ Comp_A)) → False := by
      intro u w d hd_eq hdS hcr
      have hadj : H.adj u w := by rcases d with ⟨⟨⟨u', w'⟩, b⟩, h⟩; dsimp at hd_eq; rcases Prod.mk.inj hd_eq with ⟨rfl, rfl⟩; exact h
      rcases hcr with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
      · rcases huA with ⟨i, hi1, hit, hi_eq⟩ | ⟨_, _, h⟩ | ⟨u', hu'A, hu_eq⟩ | ⟨_, _, h⟩
        · have hi_eq' := Sum.inl.inj hi_eq; subst hi_eq'
          rcases hwB with ⟨_, _, h⟩ | ⟨j, hjB, hj_eq⟩ | ⟨_, _, h⟩ | ⟨v', hv'B, hv_eq⟩
          · exact Sum.inr_ne_inl h
          · have hj_eq' := Sum.inr.inj hj_eq; subst hj_eq'
            have hch : AltChain H pm (uC i) (wC j) [] := ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
            exact (hno_AB i j [] hi1 hit hjB hch (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)).2 d hd_eq hdS
          · exact Sum.inr_ne_inl h
          · have hv_eq' := Sum.inr.inj hv_eq; subst hv_eq'
            rcases (Finset.mem_filter.mp hv'B).2 with ⟨vB, _, hDB, jB, hjB, hvB⟩
            obtain ⟨L, hch, hav, hS, hLne⟩ := hDReach_to_chain hDB hadj hvB
            exact hLne (hno_AB i jB L hi1 hit hjB hch hav hS).1
        · exact Sum.inl_ne_inr h
        · have hu_eq' := Sum.inl.inj hu_eq; subst hu_eq'
          have huS := (Finset.mem_filter.mp hu'A).1
          rcases hwB with ⟨_, _, h⟩ | ⟨j, hjB, hj_eq⟩ | ⟨_, _, h⟩ | ⟨v', hv'B, hv_eq⟩
          · exact Sum.inr_ne_inl h
          · have hj_eq' := Sum.inr.inj hj_eq; subst hj_eq'
            exact hSAB_disj u hu'A (Finset.mem_filter.mpr ⟨huS, u, huS, hDReach_refl u huS, j, hjB, hadj⟩)
          · exact Sum.inr_ne_inl h
          · have hv_eq' := Sum.inr.inj hv_eq; subst hv_eq'
            have hv'S := (Finset.mem_filter.mp hv'B).1
            rcases (Finset.mem_filter.mp hv'B).2 with ⟨vB, hvBS, hDB, jB, hjB, hvB⟩
            exact hSAB_disj u hu'A (Finset.mem_filter.mpr ⟨huS, vB, hvBS, hDtrans (hDReach_step (hDReach_refl u huS) hv'S hadj) hDB, jB, hjB, hvB⟩)
        · exact Sum.inl_ne_inr h
      · rcases huB with ⟨i, hit, hi_eq⟩ | ⟨_, _, h⟩ | ⟨u', hu'B, hu_eq⟩ | ⟨_, _, h⟩
        · have hi_eq' := Sum.inl.inj hi_eq; subst hi_eq'
          rcases hwA with ⟨_, _, _, h⟩ | ⟨j, hjA, hj_eq⟩ | ⟨_, _, h⟩ | ⟨v', hv'A, hv_eq⟩
          · exact Sum.inr_ne_inl h
          · have hj_eq' := Sum.inr.inj hj_eq; subst hj_eq'
            have hch : AltChain H pm (uC i) (wC j) [] := ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
            exact (hno_BA i j [] hit hjA.1 hjA.2 hch (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)).2 d hd_eq hdS
          · exact Sum.inr_ne_inl h
          · have hv_eq' := Sum.inr.inj hv_eq; subst hv_eq'
            rcases (Finset.mem_filter.mp hv'A).2 with ⟨vA, _, hDA, jA, hjA, hvA⟩
            obtain ⟨L, hch, hav, hS, hLne⟩ := hDReach_to_chain hDA hadj hvA
            exact hLne (hno_BA i jA L hit hjA.1 hjA.2 hch hav hS).1
        · exact Sum.inl_ne_inr h
        · have hu_eq' := Sum.inl.inj hu_eq; subst hu_eq'
          have huS := (Finset.mem_filter.mp hu'B).1
          rcases hwA with ⟨_, _, _, h⟩ | ⟨j, hjA, hj_eq⟩ | ⟨_, _, h⟩ | ⟨v', hv'A, hv_eq⟩
          · exact Sum.inr_ne_inl h
          · have hj_eq' := Sum.inr.inj hj_eq; subst hj_eq'
            exact hSAB_disj u (Finset.mem_filter.mpr ⟨huS, u, huS, hDReach_refl u huS, j, hjA, hadj⟩) hu'B
          · exact Sum.inr_ne_inl h
          · have hv_eq' := Sum.inr.inj hv_eq; subst hv_eq'
            have hv'S := (Finset.mem_filter.mp hv'A).1
            rcases (Finset.mem_filter.mp hv'A).2 with ⟨vA, hvAS, hDA, jA, hjA, hvA⟩
            exact hSAB_disj u (Finset.mem_filter.mpr ⟨huS, vA, hvAS, hDtrans (hDReach_step (hDReach_refl u huS) hv'S hadj) hDA, jA, hjA, hvA⟩) hu'B
        · exact Sum.inl_ne_inr h
    intro d hdS hcr
    rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, h⟩
    cases b
    · have ht : d.tail = Sum.inl u := by rw [hd0]; rfl
      have hh : d.head = Sum.inr w := by rw [hd0]; rfl
      rw [ht, hh] at hcr; exact hedge u w d (by rw [hd0]) hdS hcr
    · have ht : d.tail = Sum.inr w := by rw [hd0]; rfl
      have hh : d.head = Sum.inl u := by rw [hd0]; rfl
      rw [ht, hh] at hcr
      exact hedge u w d (by rw [hd0]) hdS (by rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩)
  -- Fact 4: Every vertex v ∉ {v₁, v₀} with a dart on Side s lies in Comp_A ∪ Comp_B!
  have hv_cov : ∀ d : Dart H, S (M.faceOf d) = s →
      d.tail ≠ Sum.inl v₁ → d.tail ≠ Sum.inl v₀ → d.tail ∈ Comp_A ∨ d.tail ∈ Comp_B := by
    intro d hdS hne1 hne0
    rcases ht : d.tail with u | w
    · by_cases huC : ∃ r : Fin n, u = uC r
      · rcases huC with ⟨r, rfl⟩
        have hr0 : r.val ≠ 0 := fun h ↦ hne1 (by rw [ht]; exact congrArg (fun k ↦ Sum.inl (uC k)) (Fin.ext h))
        have hrt : r.val ≠ t := fun h ↦ hne0 (by rw [ht]; exact congrArg (fun k ↦ Sum.inl (uC k)) (Fin.ext h))
        by_cases hlt : r.val < t
        · exact Or.inl (Or.inl ⟨r, by omega, hlt, rfl⟩)
        · exact Or.inr (Or.inl ⟨r, by omega, rfl⟩)
      · push Not at huC
        have huS : u ∈ Side_U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC, by rw [hu_sameS u huC (du u) d rfl ht, hdS]⟩
        rcases hSide_cov u huS with hA | hB
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨u, hA, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hB, rfl⟩)))
    · by_cases hwC : ∃ r : Fin n, w = wC r
      · rcases hwC with ⟨r, rfl⟩
        by_cases hA : isAW r
        · exact Or.inl (Or.inr (Or.inl ⟨r, hA, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨r, by dsimp [isAW, isBW] at *; omega, rfl⟩))
      · push Not at hwC
        let u := pm.symm w
        have huC : ∀ r : Fin n, u ≠ uC r := fun r h ↦ hwC r (by rw [← hpmC r, ← h, Equiv.apply_symm_apply])
        have huS : u ∈ Side_U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC, by
          rw [hpm_sameS u huC (du u) d rfl (by rw [ht, Equiv.apply_symm_apply]), hdS]⟩
        rcases hSide_cov u huS with hA | hB
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨u, hA, by simp [u]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hB, by simp [u]⟩)))
  -- Fact 5: Walk M.φ around the Side-s face F₁ at v₁ from d_start to d_end!
  have hf1_eq : (⟨(f0.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = f1 :=
    Fin.ext (by dsimp [f0, f1]; exact Nat.mod_eq_of_lt (by omega))
  let d₁ : Dart H := ⟨((v₁, wC f1), false), by rw [← hf1_eq]; exact hadj_next f0⟩
  let d₂ : Dart H := ⟨((v₁, wC f0), false), by rw [← hpmC f0]; exact hpm v₁⟩
  have hd₁_inC : xC d₁.edge ≠ 0 := (hxC_iff d₁).mpr ⟨f0, Or.inr (by rw [hf1_eq])⟩
  have hd₂_inC : xC d₂.edge ≠ 0 := (hxC_iff d₂).mpr ⟨f0, Or.inl rfl⟩
  have hd12_ne : d₁ ≠ d₂ := by
    intro h; have hw := congrArg (fun d : Dart H ↦ d.1.1.2) h
    have := congrArg Fin.val (hwC_inj hw); dsimp [f1, f0] at this; omega
  have hC_at_v1 : ∀ d : Dart H, d.tail = Sum.inl v₁ → xC d.edge ≠ 0 → d = d₁ ∨ d = d₂ := by
    intro d hd hne
    rcases (hxC_iff d).mp hne with ⟨r, h | h⟩
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at hd h; cases b <;> simp [Dart.tail] at hd
      rcases Prod.mk.inj h with ⟨h1, h2⟩; subst hd
      have hr : r = f0 := huC_inj h1.symm; subst hr
      right; apply Subtype.ext; apply Prod.ext; exact Prod.ext rfl h2; rfl
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at hd h; cases b <;> simp [Dart.tail] at hd
      rcases Prod.mk.inj h with ⟨h1, h2⟩; subst hd
      have hr : r = f0 := huC_inj h1.symm; subst hr
      left; apply Subtype.ext; apply Prod.ext; exact Prod.ext rfl (by rw [hf1_eq] at h2; exact h2); rfl
  have hσ_ne_self : ∀ d : Dart H, d.tail = Sum.inl v₁ → M.σ d ≠ d := by
    intro d hd heq
    have hdeg3 : 3 ≤ (nbrU H {v₁}).card := hbr.2 {v₁} (Finset.singleton_nonempty _) (by simp; omega)
    rcases Finset.one_lt_card.mp (show 1 < (nbrU H {v₁}).card by omega) with ⟨wa, hwa, wb, hwb, hwab⟩
    have ha : H.adj v₁ wa := by simpa using (Finset.mem_filter.mp hwa).2
    have hb : H.adj v₁ wb := by simpa using (Finset.mem_filter.mp hwb).2
    let da : Dart H := ⟨((v₁, wa), false), ha⟩
    let db : Dart H := ⟨((v₁, wb), false), hb⟩
    have hfix : ∀ k, (M.σ^[k]) d = d := fun k ↦ by induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, heq]
    rcases M.σ_trans d da hd with ⟨ka, hka⟩
    rcases M.σ_trans d db hd with ⟨kb, hkb⟩
    rw [hfix ka] at hka; rw [hfix kb] at hkb
    exact hwab (congrArg (fun x : Dart H ↦ x.1.1.2) (hka.symm.trans hkb))
  -- Helper: given d_start ∈ {d₁, d₂} with S (M.faceOf d_start) = s, walking M.φ reaches Comp_A and Comp_B!
  have hwalk : ∀ d_start : Dart H, (d_start = d₁ ∨ d_start = d₂) → S (M.faceOf d_start) = s → False := by
    intro d_start hds hSds
    have hds_tail : d_start.tail = Sum.inl v₁ := by rcases hds with rfl | rfl <;> rfl
    have hface_iter : ∀ k, M.faceOf ((M.φ^[k]) d_start) = M.faceOf d_start := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
    have hS_iter : ∀ k, S (M.faceOf ((M.φ^[k]) d_start)) = s := fun k ↦ by rw [hface_iter k, hSds]
    have hhead_tail : ∀ k, ((M.φ^[k]) d_start).head = ((M.φ^[k + 1]) d_start).tail := fun k ↦ by
      rw [Function.iterate_succ_apply', M.tail_φ]
    -- Since M.φ is a perm on finite Dart H, there exists k ≥ 1 with ((M.φ^[k]) d_start).tail = Sum.inl v₁!
    have hex_ret : ∃ k : ℕ, 1 ≤ k ∧ ((M.φ^[k]) d_start).tail = Sum.inl v₁ := by
      have hpos := orderOf_pos M.φ
      refine ⟨orderOf M.φ, hpos, ?_⟩
      change ((M.φ ^ orderOf M.φ) d_start).tail = Sum.inl v₁
      rw [pow_orderOf_eq_one]; exact hds_tail
    let k := Nat.find hex_ret
    have hk_spec : 1 ≤ k ∧ ((M.φ^[k]) d_start).tail = Sum.inl v₁ := Nat.find_spec hex_ret
    have hk_min : ∀ r, 1 ≤ r → r < k → ((M.φ^[r]) d_start).tail ≠ Sum.inl v₁ :=
      fun r hr1 hrk h ↦ Nat.find_min hex_ret hrk ⟨hr1, h⟩
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      have h1 : ((M.φ^[1]) d_start).tail = Sum.inl v₁ := hk1 ▸ hk_spec.2
      rw [Function.iterate_one, M.tail_φ] at h1
      rcases hds with rfl | rfl <;> exact Sum.inr_ne_inl h1
    -- Check d_end = (M.φ^[k - 1]) d_start: its head is v₁, so Dart.rev d_end has tail = v₁!
    let d_end := (M.φ^[k - 1]) d_start
    have hd_end_head : d_end.head = Sum.inl v₁ := by
      dsimp only [d_end]; rw [hhead_tail (k - 1), show k - 1 + 1 = k by omega]; exact hk_spec.2
    have hd_rev_tail : (Dart.rev d_end).tail = Sum.inl v₁ := by rw [Dart.tail_rev]; exact hd_end_head
    have hd_rev_inC : xC (Dart.rev d_end).edge ≠ 0 := by
      intro h0
      have hS1 : S (M.faceOf (Dart.rev d_end)) = s := by
        rw [← hS_rev d_end (by simpa using h0)]; exact hS_iter (k - 1)
      exact hno_v1 (Dart.rev d_end) hd_rev_tail h0 hS1
    have hd_rev_ne : Dart.rev d_end ≠ d_start := by
      intro heq
      have h1 : (M.φ^[k]) d_start = M.σ d_start := by
        rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply']
        change M.σ (Dart.rev d_end) = M.σ d_start; rw [heq]
      -- Wait: if Dart.rev d_end = d_start, then d_end = Dart.rev d_start, so M.faceOf (Dart.rev d_start) = M.faceOf d_start!
      have hf : M.faceOf (Dart.rev d_start) = M.faceOf d_start := by
        have : d_end = Dart.rev d_start := by rw [← heq, Dart.rev_rev]
        rw [← this]; exact hface_iter (k - 1)
      have hne : S (M.faceOf d_start) ≠ S (M.faceOf (Dart.rev d_start)) :=
        hS_flip d_start (by rcases hds with rfl | rfl; exact hd₁_inC; exact hd₂_inC)
      exact hne (congrArg S hf.symm)
    -- Therefore {d_start, Dart.rev d_end} = {d₁, d₂}!
    have hd_end_tail : (d_start = d₁ ∧ d_end.tail = Sum.inr (wC f0)) ∨ (d_start = d₂ ∧ d_end.tail = Sum.inr (wC f1)) := by
      rcases hC_at_v1 (Dart.rev d_end) hd_rev_tail hd_rev_inC with h1 | h2
      · rcases hds with rfl | rfl
        · exact False.elim (hd_rev_ne h1)
        · right; refine ⟨rfl, ?_⟩
          have : d_end = Dart.rev d₁ := by rw [← h1, Dart.rev_rev]
          rw [this]; rfl
      · rcases hds with rfl | rfl
        · left; refine ⟨rfl, ?_⟩
          have : d_end = Dart.rev d₂ := by rw [← h2, Dart.rev_rev]
          rw [this]; rfl
        · exact False.elim (hd_rev_ne h2)
    -- Check that for all 1 ≤ r ≤ k - 1, ((M.φ^[r]) d_start).tail ≠ Sum.inl v₀ (by hnc!)
    have hno_v0_r : ∀ r, 1 ≤ r → r < k → ((M.φ^[r]) d_start).tail ≠ Sum.inl v₀ := by
      intro r hr1 hrk h0
      have hh : ((M.φ^[r - 1]) d_start).head = Sum.inl v₀ := by
        rw [hhead_tail (r - 1), show r - 1 + 1 = r by omega]; exact h0
      exact hnc d_start ((M.φ^[r - 1]) d_start) (hface_iter (r - 1)).symm hds_tail hh
    -- Induction on r (1 ≤ r ≤ k - 1): ((M.φ^[r]) d_start).tail stays in the same side as ((M.φ^[1]) d_start).tail!
    have hstay : ∀ r, 1 ≤ r → r < k →
        ((((M.φ^[1]) d_start).tail ∈ Comp_A → ((M.φ^[r]) d_start).tail ∈ Comp_A) ∧
         (((M.φ^[1]) d_start).tail ∈ Comp_B → ((M.φ^[r]) d_start).tail ∈ Comp_B)) := by
      intro r hr1
      induction r with
      | zero => omega
      | succ r ih =>
        intro hrk
        by_cases hr0 : r = 0
        · subst hr0; exact ⟨id, id⟩
        · have hprev := ih (by omega) (by omega)
          have hcov := hv_cov ((M.φ^[r + 1]) d_start) (hS_iter (r + 1)) (hk_min (r + 1) (by omega) hrk) (hno_v0_r (r + 1) (by omega) hrk)
          refine ⟨fun h1A ↦ ?_, fun h1B ↦ ?_⟩
          · rcases hcov with hA | hB
            · exact hA
            · exact False.elim (hno_cross ((M.φ^[r]) d_start) (hS_iter r)
                (Or.inl ⟨hprev.1 h1A, by rw [hhead_tail r]; exact hB⟩))
          · rcases hcov with hA | hB
            · exact False.elim (hno_cross ((M.φ^[r]) d_start) (hS_iter r)
                (Or.inr ⟨hprev.2 h1B, by rw [hhead_tail r]; exact hA⟩))
            · exact hB
    have h1_tail : ((M.φ^[1]) d_start).tail = d_start.head := by rw [Function.iterate_one, M.tail_φ]
    have hAB_disj_W : ∀ r : Fin n, isAW r → isBW r → False := fun r hA hB ↦ by dsimp [isAW, isBW] at *; omega
    rcases hd_end_tail with ⟨rfl, hend⟩ | ⟨rfl, hend⟩
    · have h1A : ((M.φ^[1]) d₁).tail ∈ Comp_A := by
        rw [h1_tail]; exact Or.inr (Or.inl ⟨f1, ⟨le_refl _, ht1⟩, rfl⟩)
      have hendA : d_end.tail ∈ Comp_A := (hstay (k - 1) (by omega) (by omega)).1 h1A
      rw [hend] at hendA
      rcases hendA with ⟨_, _, _, h⟩ | ⟨r, hrA, h⟩ | ⟨_, _, h⟩ | ⟨u, huA, h⟩
      · exact Sum.inr_ne_inl h
      · exact hAB_disj_W r hrA (by have := hwC_inj (Sum.inr.inj h); subst this; exact Or.inr rfl)
      · exact Sum.inr_ne_inl h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp huA).1).2.1 f0 (pm.injective ((Sum.inr.inj h).symm.trans (hpmC f0).symm))
    · have h1B : ((M.φ^[1]) d₂).tail ∈ Comp_B := by
        rw [h1_tail]; exact Or.inr (Or.inl ⟨f0, Or.inr rfl, rfl⟩)
      have hendB : d_end.tail ∈ Comp_B := (hstay (k - 1) (by omega) (by omega)).2 h1B
      rw [hend] at hendB
      rcases hendB with ⟨_, _, h⟩ | ⟨r, hrB, h⟩ | ⟨_, _, h⟩ | ⟨u, huB, h⟩
      · exact Sum.inr_ne_inl h
      · exact hAB_disj_W r (by have := hwC_inj (Sum.inr.inj h); subst this; exact ⟨le_refl _, ht1⟩) hrB
      · exact Sum.inr_ne_inl h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp huB).1).2.1 f1 (pm.injective ((Sum.inr.inj h).symm.trans (hpmC f1).symm))
  -- Finally: either S (M.faceOf d₁) = s, or S (M.faceOf (M.σ d₁)) = s (and M.σ d₁ = d₂)!
  by_cases h1s : S (M.faceOf d₁) = s
  · exact hwalk d₁ (Or.inl rfl) h1s
  · have hrev_s : S (M.faceOf (Dart.rev d₁)) = s := by
      have hflip := hS_flip d₁ hd₁_inC
      have hz2 : ∀ a b c : ZMod 2, a ≠ c → a ≠ b → b = c := by decide
      exact hz2 _ _ _ h1s hflip
    have hσ_face : M.faceOf (M.σ d₁) = M.faceOf (Dart.rev d₁) := by
      have h : M.σ d₁ = M.φ (Dart.rev d₁) := by change M.σ d₁ = M.σ (Dart.rev (Dart.rev d₁)); rw [Dart.rev_rev]
      rw [h, M.faceOf_φ]
    have hσ_s : S (M.faceOf (M.σ d₁)) = s := by rw [hσ_face, hrev_s]
    have hσ_tail : (M.σ d₁).tail = Sum.inl v₁ := by rw [M.tail_σ]; rfl
    have hσ_inC : xC (M.σ d₁).edge ≠ 0 := fun h0 ↦ hno_v1 (M.σ d₁) hσ_tail h0 hσ_s
    rcases hC_at_v1 (M.σ d₁) hσ_tail hσ_inC with h1 | h2
    · exact hσ_ne_self d₁ rfl h1
    · exact hwalk d₂ (Or.inr rfl) (h2 ▸ hσ_s)

end Case3O2Close

end MathLean.Erdos151.D5.BicWCaseB
