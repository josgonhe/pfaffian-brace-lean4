module

public import MathLean.Erdos151.C4e2_PlanarC4Count

/-!
# Fase C, Bloque C4e-3: Generalized Moore bound (7 ≤ |U|) and uniqueness of Heawood at |U| = 7

Proves, purely combinatorially (without even needing IsCubicBrace or HasPfaffianSigning):
- seven_le_card_of_isC4FreeMinusOneVertex: every nonempty CubicBip U W satisfying
  IsC4FreeMinusOneVertex has 7 ≤ Fintype.card U (via double-counting pairs in W \ {w₀}:
  6n - 12 ≤ (n - 1)(n - 2)).
- heawoodGraph_iso_dual: HeawoodGraph.dual is isomorphic to HeawoodGraph.
- iso_heawood_of_card_eq_seven_of_isC4FreeMinusOneVertex: every CubicBip U W with
  Fintype.card U = 7 and IsC4FreeMinusOneVertex is isomorphic to HeawoodGraph.
-/

@[expose] public section

namespace MathLean.Erdos151.C4

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3

/-! ### Self-duality of HeawoodGraph -/

/-- HeawoodGraph is self-dual via (u ↦ -u, w ↦ -w). -/
def heawoodGraph_iso_dual : CubicBip.Iso HeawoodGraph.dual HeawoodGraph where
  eU := Equiv.neg (Fin 7)
  eW := Equiv.neg (Fin 7)
  map_adj w u := by
    change (HeawoodGraph.adj (-w) (-u)) ↔ HeawoodGraph.adj u w
    simp only [HeawoodGraph]
    have hsub : (-u : Fin 7) - (-w) = w - u := by abel
    rw [hsub]

/-- Symmetry of CubicBip.Iso. -/
def CubicBip.Iso.symm {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {B₁ : CubicBip U₁ W₁} {B₂ : CubicBip U₂ W₂}
    (iso : CubicBip.Iso B₁ B₂) : CubicBip.Iso B₂ B₁ where
  eU := iso.eU.symm
  eW := iso.eW.symm
  map_adj u w := by
    have h := iso.map_adj (iso.eU.symm u) (iso.eW.symm w)
    simpa using h.symm

/-- Transitivity of CubicBip.Iso. -/
def CubicBip.Iso.trans {U₁ W₁ U₂ W₂ U₃ W₃ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    {B₁ : CubicBip U₁ W₁} {B₂ : CubicBip U₂ W₂} {B₃ : CubicBip U₃ W₃}
    (iso₁ : CubicBip.Iso B₁ B₂) (iso₂ : CubicBip.Iso B₂ B₃) : CubicBip.Iso B₁ B₃ where
  eU := iso₁.eU.trans iso₂.eU
  eW := iso₁.eW.trans iso₂.eW
  map_adj u w := (iso₂.map_adj (iso₁.eU u) (iso₁.eW w)).trans (iso₁.map_adj u w)

/-- Dual of a CubicBip.Iso. -/
def CubicBip.Iso.dual {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {B₁ : CubicBip U₁ W₁} {B₂ : CubicBip U₂ W₂}
    (iso : CubicBip.Iso B₁ B₂) : CubicBip.Iso B₁.dual B₂.dual where
  eU := iso.eW
  eW := iso.eU
  map_adj w u := iso.map_adj u w

/-! ### Double-counting identity for IsC4FreeMinusOneW -/

/-- Exact double-counting of ordered pairs of neighbors in W \ {w₀}:
∑_{(w₁, w₂) ∈ (W \ {w₀}).offDiag} |N(w₁) ∩ N(w₂)| = 6 * |U| - 12. -/
lemma sum_common_neighbors_erase {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (w₀ : W) :
    ∑ p ∈ (Finset.univ.erase w₀).offDiag,
      (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card =
      6 * Fintype.card U - 12 := by
  let W' : Finset W := Finset.univ.erase w₀
  have h3le : 3 ≤ Fintype.card U := by
    have h := Finset.card_le_univ (Finset.univ.filter (fun u : U ↦ B.adj u w₀))
    rw [B.degW w₀] at h
    exact h
  -- Rewrite LHS by swapping sums over (w₁, w₂) ∈ W'.offDiag and u : U.
  have hswap : ∑ p ∈ W'.offDiag,
      (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card =
      ∑ u : U, (W'.filter (fun w ↦ B.adj u w)).offDiag.card := by
    have h1 : ∀ p ∈ W'.offDiag,
        (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card =
        ∑ u : U, if B.adj u p.1 ∧ B.adj u p.2 then 1 else 0 := fun _ _ ↦ Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ ↦ ?_)
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, W', Finset.mem_erase, Finset.mem_univ,
      true_and]
    tauto
  rw [hswap]
  -- Split U into neighbors of w₀ (degree 2 in W', contributing 2*1 = 2) and non-neighbors
  -- (degree 3 in W', contributing 3*2 = 6).
  let N₀ : Finset U := Finset.univ.filter (fun u : U ↦ B.adj u w₀)
  let M₀ : Finset U := Finset.univ.filter (fun u : U ↦ ¬ B.adj u w₀)
  have hsplit : ∑ u : U, (W'.filter (fun w ↦ B.adj u w)).offDiag.card =
      (∑ u ∈ N₀, (W'.filter (fun w ↦ B.adj u w)).offDiag.card) +
      (∑ u ∈ M₀, (W'.filter (fun w ↦ B.adj u w)).offDiag.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : U ↦ B.adj u w₀)]
  rw [hsplit]
  have hN₀_term : ∀ u ∈ N₀, (W'.filter (fun w ↦ B.adj u w)).offDiag.card = 2 := by
    intro u hu
    have hadj : B.adj u w₀ := (Finset.mem_filter.mp hu).2
    have hfilt : W'.filter (fun w ↦ B.adj u w) =
        (Finset.univ.filter (fun w ↦ B.adj u w)).erase w₀ := by
      ext w; simp [W', and_comm]
    rw [hfilt, Finset.offDiag_card,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩), B.degU u]
  have hM₀_term : ∀ u ∈ M₀, (W'.filter (fun w ↦ B.adj u w)).offDiag.card = 6 := by
    intro u hu
    have hnadj : ¬ B.adj u w₀ := (Finset.mem_filter.mp hu).2
    have hfilt : W'.filter (fun w ↦ B.adj u w) = Finset.univ.filter (fun w ↦ B.adj u w) := by
      ext w
      simp only [Finset.mem_filter, W', Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hnadj (heq ▸ h), h⟩⟩
    rw [hfilt, Finset.offDiag_card, B.degU u]
  rw [Finset.sum_congr rfl hN₀_term, Finset.sum_congr rfl hM₀_term,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hN₀_card : N₀.card = 3 := B.degW w₀
  have hpart : N₀.card + M₀.card = Fintype.card U := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset U)
      (fun u ↦ B.adj u w₀) (fun _ ↦ (1 : ℕ))
    simpa [N₀, M₀] using this
  omega

/-- Generalized Moore bound for IsC4FreeMinusOneW: 7 ≤ Fintype.card U. -/
theorem seven_le_card_of_isC4FreeMinusOneW {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (h : B.IsC4FreeMinusOneW) :
    7 ≤ Fintype.card U := by
  rcases h with ⟨w₀, hw₀⟩
  let W' : Finset W := Finset.univ.erase w₀
  have hUW := B.card_eq
  have h3le : 3 ≤ Fintype.card U := by
    have hle := Finset.card_le_univ (Finset.univ.filter (fun u : U ↦ B.adj u w₀))
    rw [B.degW w₀] at hle
    exact hle
  have hsum := sum_common_neighbors_erase B w₀
  have hle : ∑ p ∈ W'.offDiag,
      (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card ≤ W'.offDiag.card := by
    have := Finset.sum_le_sum (s := W'.offDiag)
      (f := fun p : W × W ↦ (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card)
      (g := fun _ ↦ 1) (fun p hp ↦ by
        rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
        exact hw₀ p.1 p.2 (Finset.mem_erase.mp h1).1 (Finset.mem_erase.mp h2).1 hne)
    simpa using this
  rw [hsum, Finset.offDiag_card] at hle
  have hW'card : W'.card = Fintype.card U - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, hUW]
  rw [hW'card] at hle
  set n := Fintype.card U
  have hsq : 6 * n - 12 ≤ (n - 1) * (n - 1) - (n - 1) := hle
  have hnot : ¬ (n ≤ 6) := by
    intro hle6
    interval_cases n <;> omega
  omega

/-- **Generalized Moore bound for IsC4FreeMinusOneVertex:**
every nonempty CubicBip U W satisfying IsC4FreeMinusOneVertex has 7 ≤ Fintype.card U. -/
theorem seven_le_card_of_isC4FreeMinusOneVertex {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (h : B.IsC4FreeMinusOneVertex) :
    7 ≤ Fintype.card U := by
  rcases h with hW | hU
  · exact seven_le_card_of_isC4FreeMinusOneW B hW
  · rw [B.card_eq]
    exact seven_le_card_of_isC4FreeMinusOneW B.dual hU

/-! ### Uniqueness of HeawoodGraph at order 7 under IsC4FreeMinusOneVertex -/

/-- Helper: at |U| = 7 under IsC4FreeMinusOneW, every pair of distinct vertices in W \ {w₀}
shares EXACTLY 1 common neighbor in U. -/
private lemma common_neighbor_card_eq_one_of_card_seven {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (h7 : Fintype.card U = 7)
    {w₀ : W} (hw₀ : ∀ w₁ w₂ : W, w₁ ≠ w₀ → w₂ ≠ w₀ → w₁ ≠ w₂ →
      (Finset.univ.filter (fun u : U ↦ B.adj u w₁ ∧ B.adj u w₂)).card ≤ 1) :
    ∀ w₁ w₂ : W, w₁ ≠ w₀ → w₂ ≠ w₀ → w₁ ≠ w₂ →
      (Finset.univ.filter (fun u : U ↦ B.adj u w₁ ∧ B.adj u w₂)).card = 1 := by
  let W' : Finset W := Finset.univ.erase w₀
  have hW'card : W'.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, ← B.card_eq, h7]
  have hsum := sum_common_neighbors_erase B w₀
  rw [h7] at hsum
  have hoff : W'.offDiag.card = 30 := by rw [Finset.offDiag_card, hW'card]
  have hle : ∀ p ∈ W'.offDiag,
      (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card ≤ 1 := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    exact hw₀ p.1 p.2 (Finset.mem_erase.mp h1).1 (Finset.mem_erase.mp h2).1 hne
  intro w₁ w₂ h1 h2 hne
  have hmem : (w₁, w₂) ∈ W'.offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩,
      Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, hne⟩
  have hge1 : 1 ≤ (Finset.univ.filter (fun u : U ↦ B.adj u w₁ ∧ B.adj u w₂)).card := by
    by_contra hlt
    have h0 : (Finset.univ.filter (fun u : U ↦ B.adj u w₁ ∧ B.adj u w₂)).card = 0 := by omega
    have hsum_er : ∑ p ∈ W'.offDiag.erase (w₁, w₂),
        (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card ≤ 29 := by
      have := Finset.sum_le_sum (s := W'.offDiag.erase (w₁, w₂))
        (f := fun p : W × W ↦ (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card)
        (g := fun _ ↦ 1) (fun p hp ↦ hle p (Finset.mem_of_mem_erase hp))
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmem, hoff] at this
      omega
    have hsum' : ∑ p ∈ W'.offDiag, (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card = 30 := by simpa [W'] using hsum
    have hadd := Finset.add_sum_erase W'.offDiag
      (fun p : W × W ↦ (Finset.univ.filter (fun u : U ↦ B.adj u p.1 ∧ B.adj u p.2)).card) hmem
    dsimp only at hadd
    omega
  exact le_antisymm (hw₀ w₁ w₂ h1 h2 hne) hge1

/-- Helper: at |U| = 7 under IsC4FreeMinusOneW, every w ∈ W \ {w₀} has EXACTLY 1 neighbor
in N(w₀) and EXACTLY 2 neighbors in U \ N(w₀). -/
private lemma deg_in_N0_eq_one_of_card_seven {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (h7 : Fintype.card U = 7)
    {w₀ : W} (hw₀ : ∀ w₁ w₂ : W, w₁ ≠ w₀ → w₂ ≠ w₀ → w₁ ≠ w₂ →
      (Finset.univ.filter (fun u : U ↦ B.adj u w₁ ∧ B.adj u w₂)).card ≤ 1) :
    ∀ w : W, w ≠ w₀ →
      (Finset.univ.filter (fun u : U ↦ B.adj u w ∧ B.adj u w₀)).card = 1 := by
  have heq1 := common_neighbor_card_eq_one_of_card_seven B h7 hw₀
  intro w hw
  let W' : Finset W := Finset.univ.erase w₀
  let W'' : Finset W := W'.erase w
  have hW''card : W''.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, ← B.card_eq, h7]
  -- Count pairs (w', u) with w' ∈ W'', B.adj u w ∧ B.adj u w'.
  have hLHS : ∑ w' ∈ W'', (Finset.univ.filter (fun u : U ↦ B.adj u w ∧ B.adj u w')).card = 5 := by
    have hterm : ∀ w' ∈ W'',
        (Finset.univ.filter (fun u : U ↦ B.adj u w ∧ B.adj u w')).card = 1 := by
      intro w' hw'
      have hw'1 := Finset.mem_erase.mp hw'
      have hw'2 := Finset.mem_erase.mp hw'1.2
      exact heq1 w w' hw hw'2.1 hw'1.1.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hW''card]
  -- Swap sums to sum over u ∈ N(w).
  let Nw : Finset U := Finset.univ.filter (fun u : U ↦ B.adj u w)
  have hswap : ∑ w' ∈ W'', (Finset.univ.filter (fun u : U ↦ B.adj u w ∧ B.adj u w')).card =
      ∑ u ∈ Nw, (W''.filter (fun w' ↦ B.adj u w')).card := by
    have h1 : ∀ w' ∈ W'',
        (Finset.univ.filter (fun u : U ↦ B.adj u w ∧ B.adj u w')).card =
        ∑ u ∈ Nw, if B.adj u w' then 1 else 0 := by
      intro w' _
      rw [← Finset.card_filter]
      congr 1; ext u; simp [Nw]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ ↦ (Finset.card_filter _ _).symm)
  rw [hswap] at hLHS
  let Nin : Finset U := Nw.filter (fun u ↦ B.adj u w₀)
  let Nout : Finset U := Nw.filter (fun u ↦ ¬ B.adj u w₀)
  have hsplit : ∑ u ∈ Nw, (W''.filter (fun w' ↦ B.adj u w')).card =
      (∑ u ∈ Nin, (W''.filter (fun w' ↦ B.adj u w')).card) +
      (∑ u ∈ Nout, (W''.filter (fun w' ↦ B.adj u w')).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Nw (fun u ↦ B.adj u w₀)]
  rw [hsplit] at hLHS
  have hNin_term : ∀ u ∈ Nin, (W''.filter (fun w' ↦ B.adj u w')).card = 1 := by
    intro u hu
    have hu1 : B.adj u w := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hu0 : B.adj u w₀ := (Finset.mem_filter.mp hu).2
    have hfilt : W''.filter (fun w' ↦ B.adj u w') =
        ((Finset.univ.filter (fun w' ↦ B.adj u w')).erase w₀).erase w := by
      ext w'; simp only [Finset.mem_filter, W'', W', Finset.mem_erase, Finset.mem_univ, true_and]
      tauto
    rw [hfilt,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩), B.degU u]
  have hNout_term : ∀ u ∈ Nout, (W''.filter (fun w' ↦ B.adj u w')).card = 2 := by
    intro u hu
    have hu1 : B.adj u w := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hu0 : ¬ B.adj u w₀ := (Finset.mem_filter.mp hu).2
    have hfilt : W''.filter (fun w' ↦ B.adj u w') =
        (Finset.univ.filter (fun w' ↦ B.adj u w')).erase w := by
      ext w'; simp only [Finset.mem_filter, W'', W', Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun heq ↦ hu0 (heq ▸ h.2)⟩, h.2⟩⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩), B.degU u]
  rw [Finset.sum_congr rfl hNin_term, Finset.sum_congr rfl hNout_term,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hLHS
  have hpart : Nin.card + Nout.card = 3 := by
    have := Finset.sum_filter_add_sum_filter_not Nw (fun u ↦ B.adj u w₀) (fun _ ↦ (1 : ℕ))
    simpa [Nin, Nout, Nw, B.degW w] using this
  have hNin_eq : Nin = Finset.univ.filter (fun u : U ↦ B.adj u w ∧ B.adj u w₀) := by
    ext u; simp [Nin, Nw]
  rw [← hNin_eq]
  omega

/-- Helper: at |U| = 7 under IsC4FreeMinusOneW, B is isomorphic to HeawoodGraph. -/
theorem iso_heawood_of_card_eq_seven_of_isC4FreeMinusOneW {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (h7 : Fintype.card U = 7)
    (h : B.IsC4FreeMinusOneW) : Nonempty (CubicBip.Iso B HeawoodGraph) := by
  rcases h with ⟨w₀, hw₀⟩
  have h7W : Fintype.card W = 7 := B.card_eq ▸ h7
  have heq1 := common_neighbor_card_eq_one_of_card_seven B h7 hw₀
  have hdin1 := deg_in_N0_eq_one_of_card_seven B h7 hw₀
  -- Step 1: Extract the 3 neighbors {u₀, u₁, u₂} of w₀.
  have hN0_card : (Finset.univ.filter (fun u : U ↦ B.adj u w₀)).card = 3 := B.degW w₀
  rcases Finset.card_eq_three.mp hN0_card with ⟨u₀, u₁, u₂, hu01, hu02, hu12, hN0_eq⟩
  have hmemN0 : ∀ u : U, B.adj u w₀ ↔ u = u₀ ∨ u = u₁ ∨ u = u₂ := by
    intro u
    have : u ∈ Finset.univ.filter (fun x : U ↦ B.adj x w₀) ↔ u ∈ ({u₀, u₁, u₂} : Finset U) := by
      rw [hN0_eq]
    simpa using this
  -- Step 2: Each uᵢ (i = 0, 1, 2) has 2 neighbors in W \ {w₀}, forming 3 disjoint pairs.
  have hpair : ∀ u : U, B.adj u w₀ →
      ((Finset.univ.filter (fun w : W ↦ B.adj u w)).erase w₀).card = 2 := by
    intro u hu
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩), B.degU u]
  rcases Finset.card_eq_two.mp (hpair u₀ ((hmemN0 u₀).mpr (Or.inl rfl))) with ⟨a₀, b₀, hab0, hP0⟩
  rcases Finset.card_eq_two.mp (hpair u₁ ((hmemN0 u₁).mpr (Or.inr (Or.inl rfl)))) with ⟨a₁, b₁, hab1, hP1⟩
  rcases Finset.card_eq_two.mp (hpair u₂ ((hmemN0 u₂).mpr (Or.inr (Or.inr rfl)))) with ⟨a₂, b₂, hab2, hP2⟩
  have hP0_iff : ∀ w : W, (w ≠ w₀ ∧ B.adj u₀ w) ↔ w = a₀ ∨ w = b₀ := by
    intro w
    have : w ∈ (Finset.univ.filter (fun x : W ↦ B.adj u₀ x)).erase w₀ ↔ w ∈ ({a₀, b₀} : Finset W) := by
      rw [hP0]
    simpa using this
  have hP1_iff : ∀ w : W, (w ≠ w₀ ∧ B.adj u₁ w) ↔ w = a₁ ∨ w = b₁ := by
    intro w
    have : w ∈ (Finset.univ.filter (fun x : W ↦ B.adj u₁ x)).erase w₀ ↔ w ∈ ({a₁, b₁} : Finset W) := by
      rw [hP1]
    simpa using this
  have hP2_iff : ∀ w : W, (w ≠ w₀ ∧ B.adj u₂ w) ↔ w = a₂ ∨ w = b₂ := by
    intro w
    have : w ∈ (Finset.univ.filter (fun x : W ↦ B.adj u₂ x)).erase w₀ ↔ w ∈ ({a₂, b₂} : Finset W) := by
      rw [hP2]
    simpa using this
  -- No w ≠ w₀ can be adjacent to two distinct uᵢ, uⱼ ∈ N(w₀), since hdin1 says deg in N(w₀) is 1.
  have huniq_in : ∀ w : W, w ≠ w₀ → ∀ x y : U,
      B.adj x w → B.adj x w₀ → B.adj y w → B.adj y w₀ → x = y := by
    intro w hw x y hxw hx0 hyw hy0
    by_contra hne
    have hsub : ({x, y} : Finset U) ⊆ Finset.univ.filter (fun u : U ↦ B.adj u w ∧ B.adj u w₀) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw, hx0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw, hy0⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne, hdin1 w hw] at hc
    omega
  -- Extract pairwise distinctness of all 7 W-vertices {w₀, a₀, b₀, a₁, b₁, a₂, b₂}.
  have ha0 : a₀ ≠ w₀ ∧ B.adj u₀ a₀ := (hP0_iff a₀).mpr (Or.inl rfl)
  have hb0 : b₀ ≠ w₀ ∧ B.adj u₀ b₀ := (hP0_iff b₀).mpr (Or.inr rfl)
  have ha1 : a₁ ≠ w₀ ∧ B.adj u₁ a₁ := (hP1_iff a₁).mpr (Or.inl rfl)
  have hb1 : b₁ ≠ w₀ ∧ B.adj u₁ b₁ := (hP1_iff b₁).mpr (Or.inr rfl)
  have ha2 : a₂ ≠ w₀ ∧ B.adj u₂ a₂ := (hP2_iff a₂).mpr (Or.inl rfl)
  have hb2 : b₂ ≠ w₀ ∧ B.adj u₂ b₂ := (hP2_iff b₂).mpr (Or.inr rfl)
  have hu0w0 : B.adj u₀ w₀ := (hmemN0 u₀).mpr (Or.inl rfl)
  have hu1w0 : B.adj u₁ w₀ := (hmemN0 u₁).mpr (Or.inr (Or.inl rfl))
  have hu2w0 : B.adj u₂ w₀ := (hmemN0 u₂).mpr (Or.inr (Or.inr rfl))
  have hdisj01 : ∀ x y : W, (x = a₀ ∨ x = b₀) → (y = a₁ ∨ y = b₁) → x ≠ y := by
    intro x y hx hy heq
    subst heq
    have hx' := (hP0_iff x).mpr hx
    have hy' := (hP1_iff x).mpr hy
    exact hu01 (huniq_in x hx'.1 u₀ u₁ hx'.2 hu0w0 hy'.2 hu1w0)
  have hdisj02 : ∀ x y : W, (x = a₀ ∨ x = b₀) → (y = a₂ ∨ y = b₂) → x ≠ y := by
    intro x y hx hy heq
    subst heq
    have hx' := (hP0_iff x).mpr hx
    have hy' := (hP2_iff x).mpr hy
    exact hu02 (huniq_in x hx'.1 u₀ u₂ hx'.2 hu0w0 hy'.2 hu2w0)
  have hdisj12 : ∀ x y : W, (x = a₁ ∨ x = b₁) → (y = a₂ ∨ y = b₂) → x ≠ y := by
    intro x y hx hy heq
    subst heq
    have hx' := (hP1_iff x).mpr hx
    have hy' := (hP2_iff x).mpr hy
    exact hu12 (huniq_in x hx'.1 u₁ u₂ hx'.2 hu1w0 hy'.2 hu2w0)
  -- Step 3: Pick any u₃ ∈ U \ N(w₀). Since u₃ has 3 neighbors in W \ {w₀} and cannot contain
  -- both elements of any pair {aᵢ, bᵢ} (which already share uᵢ), u₃ picks exactly one from each pair.
  have hM0_card : (Finset.univ.filter (fun u : U ↦ ¬ B.adj u w₀)).card = 4 := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset U)
      (fun u ↦ B.adj u w₀) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, h7, B.degW w₀] at hpart
    omega
  have hM0_ne : (Finset.univ.filter (fun u : U ↦ ¬ B.adj u w₀)).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hM0_ne with ⟨u₃, hu₃M⟩
  have hu₃n0 : ¬ B.adj u₃ w₀ := (Finset.mem_filter.mp hu₃M).2
  -- Helper: no u ∉ N(w₀) can be adjacent to both aᵢ and bᵢ (else {u, uᵢ} ⊆ N(aᵢ) ∩ N(bᵢ)).
  have hno_pair : ∀ (u : U), ¬ B.adj u w₀ →
      (¬ (B.adj u a₀ ∧ B.adj u b₀)) ∧
      (¬ (B.adj u a₁ ∧ B.adj u b₁)) ∧
      (¬ (B.adj u a₂ ∧ B.adj u b₂)) := by
    intro u hun0
    have haux : ∀ (ui : U) (x y : W), B.adj ui w₀ → x ≠ w₀ → y ≠ w₀ → x ≠ y →
        B.adj ui x → B.adj ui y → ¬ (B.adj u x ∧ B.adj u y) := by
      rintro ui x y hui0 hx0 hy0 hxy hux huy ⟨h1, h2⟩
      have hne : u ≠ ui := fun heq ↦ hun0 (heq ▸ hui0)
      have hsub : ({u, ui} : Finset U) ⊆ Finset.univ.filter (fun z : U ↦ B.adj z x ∧ B.adj z y) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, huy⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hc
      have h1le := hw₀ x y hx0 hy0 hxy
      omega
    exact ⟨haux u₀ a₀ b₀ hu0w0 ha0.1 hb0.1 hab0 ha0.2 hb0.2,
           haux u₁ a₁ b₁ hu1w0 ha1.1 hb1.1 hab1 ha1.2 hb1.2,
           haux u₂ a₂ b₂ hu2w0 ha2.1 hb2.1 hab2 ha2.2 hb2.2⟩
  -- Every w : W is one of {w₀, a₀, b₀, a₁, b₁, a₂, b₂}.
  have hWall : ∀ w : W, w = w₀ ∨ w = a₀ ∨ w = b₀ ∨ w = a₁ ∨ w = b₁ ∨ w = a₂ ∨ w = b₂ := by
    let S : Finset W := {w₀, a₀, b₀, a₁, b₁, a₂, b₂}
    have hS7 : S.card = 7 := by
      have ha0' := ha0.1; have hb0' := hb0.1
      have ha1' := ha1.1; have hb1' := hb1.1
      have ha2' := ha2.1; have hb2' := hb2.1
      have h01a := hdisj01 a₀ a₁ (Or.inl rfl) (Or.inl rfl)
      have h01b := hdisj01 a₀ b₁ (Or.inl rfl) (Or.inr rfl)
      have h01c := hdisj01 b₀ a₁ (Or.inr rfl) (Or.inl rfl)
      have h01d := hdisj01 b₀ b₁ (Or.inr rfl) (Or.inr rfl)
      have h02a := hdisj02 a₀ a₂ (Or.inl rfl) (Or.inl rfl)
      have h02b := hdisj02 a₀ b₂ (Or.inl rfl) (Or.inr rfl)
      have h02c := hdisj02 b₀ a₂ (Or.inr rfl) (Or.inl rfl)
      have h02d := hdisj02 b₀ b₂ (Or.inr rfl) (Or.inr rfl)
      have h12a := hdisj12 a₁ a₂ (Or.inl rfl) (Or.inl rfl)
      have h12b := hdisj12 a₁ b₂ (Or.inl rfl) (Or.inr rfl)
      have h12c := hdisj12 b₁ a₂ (Or.inr rfl) (Or.inl rfl)
      have h12d := hdisj12 b₁ b₂ (Or.inr rfl) (Or.inr rfl)
      simp [S, Ne.symm ha0', Ne.symm hb0', Ne.symm ha1', Ne.symm hb1', Ne.symm ha2', Ne.symm hb2',
        hab0, hab1, hab2, h01a, h01b, h01c, h01d, h02a, h02b, h02c, h02d, h12a, h12b, h12c, h12d]
    have hSeq : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hS7, h7W])
    intro w
    have : w ∈ S := hSeq.symm ▸ Finset.mem_univ w
    simpa [S] using this
  -- Therefore EVERY u ∉ N(w₀) has EXACTLY 1 neighbor in {a₀, b₀}, 1 in {a₁, b₁}, and 1 in {a₂, b₂}!
  have hpicks : ∀ u : U, ¬ B.adj u w₀ →
      ((B.adj u a₀ ∧ ¬ B.adj u b₀) ∨ (¬ B.adj u a₀ ∧ B.adj u b₀)) ∧
      ((B.adj u a₁ ∧ ¬ B.adj u b₁) ∨ (¬ B.adj u a₁ ∧ B.adj u b₁)) ∧
      ((B.adj u a₂ ∧ ¬ B.adj u b₂) ∨ (¬ B.adj u a₂ ∧ B.adj u b₂)) := by
    intro u hun0
    have ⟨hn0, hn1, hn2⟩ := hno_pair u hun0
    -- If u misses an entire pair, then N(u) has ≤ 2 elements, contradicting B.degU u = 3.
    have hdeg3 : (Finset.univ.filter (fun w : W ↦ B.adj u w)).card = 3 := B.degU u
    have hhit : ∀ (x y : W), (B.adj u x ∨ B.adj u y) →
        ¬ (B.adj u x ∧ B.adj u y) →
        (B.adj u x ∧ ¬ B.adj u y) ∨ (¬ B.adj u x ∧ B.adj u y) := by tauto
    have hsub_card : ∀ (p0 p1 p2 : Prop) [Decidable p0] [Decidable p1] [Decidable p2],
        (∀ w, B.adj u w → (w = a₀ ∨ w = b₀ → p0) ∧ (w = a₁ ∨ w = b₁ → p1) ∧ (w = a₂ ∨ w = b₂ → p2)) →
        (¬ p0 ∨ ¬ p1 ∨ ¬ p2) → False := by
      intro p0 p1 p2 _ _ _ hbad hnot
      -- Count neighbors of u in each of the 3 pairs: at most 1 in each, and 0 in the missing one.
      have hc : (Finset.univ.filter (fun w : W ↦ B.adj u w)).card ≤
          (if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0) := by
        let f0 := ({a₀, b₀} : Finset W).filter (fun w ↦ B.adj u w)
        let f1 := ({a₁, b₁} : Finset W).filter (fun w ↦ B.adj u w)
        let f2 := ({a₂, b₂} : Finset W).filter (fun w ↦ B.adj u w)
        have hsub : Finset.univ.filter (fun w : W ↦ B.adj u w) ⊆ f0 ∪ (f1 ∪ f2) := by
          intro w hw
          have hadj := (Finset.mem_filter.mp hw).2
          rcases hWall w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hun0 hadj).elim
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hadj⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hadj⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hadj⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hadj⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp, hadj⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp, hadj⟩))
        have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hle2 := Finset.card_union_le f1 f2
        have hf0 : f0.card ≤ if p0 then 1 else 0 := by
          by_cases hp : p0
          · rw [if_pos hp]
            by_contra hgt
            have h2 : f0.card = 2 := by
              have : f0.card ≤ ({a₀, b₀} : Finset W).card := Finset.card_filter_le _ _
              rw [Finset.card_pair hab0] at this; omega
            have heq : f0 = {a₀, b₀} :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h2, Finset.card_pair hab0])
            have h1 : a₀ ∈ f0 := heq.symm ▸ by simp
            have h2' : b₀ ∈ f0 := heq.symm ▸ by simp
            exact hn0 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2').2⟩
          · rw [if_neg hp]
            have : f0 = ∅ := Finset.filter_eq_empty_iff.mpr (fun w hw hadj ↦
              hp ((hbad w hadj).1 (by simpa using hw)))
            simp [this]
        have hf1 : f1.card ≤ if p1 then 1 else 0 := by
          by_cases hp : p1
          · rw [if_pos hp]
            by_contra hgt
            have h2 : f1.card = 2 := by
              have : f1.card ≤ ({a₁, b₁} : Finset W).card := Finset.card_filter_le _ _
              rw [Finset.card_pair hab1] at this; omega
            have heq : f1 = {a₁, b₁} :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h2, Finset.card_pair hab1])
            have h1 : a₁ ∈ f1 := heq.symm ▸ by simp
            have h2' : b₁ ∈ f1 := heq.symm ▸ by simp
            exact hn1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2').2⟩
          · rw [if_neg hp]
            have : f1 = ∅ := Finset.filter_eq_empty_iff.mpr (fun w hw hadj ↦
              hp ((hbad w hadj).2.1 (by simpa using hw)))
            simp [this]
        have hf2 : f2.card ≤ if p2 then 1 else 0 := by
          by_cases hp : p2
          · rw [if_pos hp]
            by_contra hgt
            have h2 : f2.card = 2 := by
              have : f2.card ≤ ({a₂, b₂} : Finset W).card := Finset.card_filter_le _ _
              rw [Finset.card_pair hab2] at this; omega
            have heq : f2 = {a₂, b₂} :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h2, Finset.card_pair hab2])
            have h1 : a₂ ∈ f2 := heq.symm ▸ by simp
            have h2' : b₂ ∈ f2 := heq.symm ▸ by simp
            exact hn2 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2').2⟩
          · rw [if_neg hp]
            have : f2 = ∅ := Finset.filter_eq_empty_iff.mpr (fun w hw hadj ↦
              hp ((hbad w hadj).2.2 (by simpa using hw)))
            simp [this]
        omega
      rcases hnot with h | h | h <;> simp only [h, ite_false, ite_true] at hc <;> split_ifs at hc <;> omega
    have h0 : B.adj u a₀ ∨ B.adj u b₀ := by
      by_contra h; exact hsub_card (B.adj u a₀ ∨ B.adj u b₀) True True
        (fun w hadj ↦ ⟨fun hw ↦ by rcases hw with rfl | rfl; exact Or.inl hadj; exact Or.inr hadj,
          fun _ ↦ trivial, fun _ ↦ trivial⟩) (Or.inl h)
    have h1 : B.adj u a₁ ∨ B.adj u b₁ := by
      by_contra h; exact hsub_card True (B.adj u a₁ ∨ B.adj u b₁) True
        (fun w hadj ↦ ⟨fun _ ↦ trivial,
          fun hw ↦ by rcases hw with rfl | rfl; exact Or.inl hadj; exact Or.inr hadj,
          fun _ ↦ trivial⟩) (Or.inr (Or.inl h))
    have h2 : B.adj u a₂ ∨ B.adj u b₂ := by
      by_contra h; exact hsub_card True True (B.adj u a₂ ∨ B.adj u b₂)
        (fun w hadj ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial,
          fun hw ↦ by rcases hw with rfl | rfl; exact Or.inl hadj; exact Or.inr hadj⟩)
        (Or.inr (Or.inr h))
    exact ⟨hhit _ _ h0 hn0, hhit _ _ h1 hn1, hhit _ _ h2 hn2⟩
  -- Step 4: Orient each pair {aᵢ, bᵢ} as {wᵢ₀, wᵢ₁} so that u₃ is adjacent to w₀₀, w₁₀, w₂₀.
  have ⟨hp30, hp31, hp32⟩ := hpicks u₃ hu₃n0
  let w00 : W := if B.adj u₃ a₀ then a₀ else b₀
  let w01 : W := if B.adj u₃ a₀ then b₀ else a₀
  let w10 : W := if B.adj u₃ a₁ then a₁ else b₁
  let w11 : W := if B.adj u₃ a₁ then b₁ else a₁
  let w20 : W := if B.adj u₃ a₂ then a₂ else b₂
  let w21 : W := if B.adj u₃ a₂ then b₂ else a₂
  have hw00_adj3 : B.adj u₃ w00 := by
    dsimp [w00]; split_ifs with h; exact h; exact hp30.elim (fun x ↦ (h x.1).elim) (fun x ↦ x.2)
  have hw10_adj3 : B.adj u₃ w10 := by
    dsimp [w10]; split_ifs with h; exact h; exact hp31.elim (fun x ↦ (h x.1).elim) (fun x ↦ x.2)
  have hw20_adj3 : B.adj u₃ w20 := by
    dsimp [w20]; split_ifs with h; exact h; exact hp32.elim (fun x ↦ (h x.1).elim) (fun x ↦ x.2)
  have hw01_nadj3 : ¬ B.adj u₃ w01 := by
    dsimp [w01]; split_ifs with h; exact hp30.elim (fun x ↦ x.2) (fun x ↦ (x.1 h).elim); exact h
  have hw11_nadj3 : ¬ B.adj u₃ w11 := by
    dsimp [w11]; split_ifs with h; exact hp31.elim (fun x ↦ x.2) (fun x ↦ (x.1 h).elim); exact h
  have hw21_nadj3 : ¬ B.adj u₃ w21 := by
    dsimp [w21]; split_ifs with h; exact hp32.elim (fun x ↦ x.2) (fun x ↦ (x.1 h).elim); exact h
  have hw0_pair : {w00, w01} = ({a₀, b₀} : Finset W) ∧ w00 ≠ w01 := by
    dsimp [w00, w01]; split_ifs
    · exact ⟨rfl, hab0⟩
    · exact ⟨Finset.pair_comm _ _, hab0.symm⟩
  have hw1_pair : {w10, w11} = ({a₁, b₁} : Finset W) ∧ w10 ≠ w11 := by
    dsimp [w10, w11]; split_ifs
    · exact ⟨rfl, hab1⟩
    · exact ⟨Finset.pair_comm _ _, hab1.symm⟩
  have hw2_pair : {w20, w21} = ({a₂, b₂} : Finset W) ∧ w20 ≠ w21 := by
    dsimp [w20, w21]; split_ifs
    · exact ⟨rfl, hab2⟩
    · exact ⟨Finset.pair_comm _ _, hab2.symm⟩
  have hw00_u0 : w00 ≠ w₀ ∧ B.adj u₀ w00 := by
    dsimp [w00]; split_ifs; exact ha0; exact hb0
  have hw01_u0 : w01 ≠ w₀ ∧ B.adj u₀ w01 := by
    dsimp [w01]; split_ifs; exact hb0; exact ha0
  have hw10_u1 : w10 ≠ w₀ ∧ B.adj u₁ w10 := by
    dsimp [w10]; split_ifs; exact ha1; exact hb1
  have hw11_u1 : w11 ≠ w₀ ∧ B.adj u₁ w11 := by
    dsimp [w11]; split_ifs; exact hb1; exact ha1
  have hw20_u2 : w20 ≠ w₀ ∧ B.adj u₂ w20 := by
    dsimp [w20]; split_ifs; exact ha2; exact hb2
  have hw21_u2 : w21 ≠ w₀ ∧ B.adj u₂ w21 := by
    dsimp [w21]; split_ifs; exact hb2; exact ha2
  -- Step 5: Each of w00, w10, w20 has degree 3: one neighbor in N(w₀), one is u₃, and one unique
  -- other neighbor u₄, u₅, u₆ ∈ U \ (N(w₀) ∪ {u₃})!
  have hother : ∀ (wi : W) (ui : U), B.adj ui w₀ → B.adj ui wi → B.adj u₃ wi →
      ∃ u : U, ¬ B.adj u w₀ ∧ u ≠ u₃ ∧ B.adj u wi := by
    intro wi ui hui0 huiw hu3w
    have hne : ui ≠ u₃ := fun h ↦ hu₃n0 (h ▸ hui0)
    have hsub : ({ui, u₃} : Finset U) ⊂ Finset.univ.filter (fun u : U ↦ B.adj u wi) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huiw⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3w⟩
      · have hc := congrArg Finset.card heq
        rw [Finset.card_pair hne, B.degW wi] at hc
        omega
    rcases Finset.exists_of_ssubset hsub with ⟨u, huF, huNot⟩
    have huw : B.adj u wi := (Finset.mem_filter.mp huF).2
    have hne_ui : u ≠ ui := fun h ↦ huNot (by simp [h])
    have hne_u3 : u ≠ u₃ := fun h ↦ huNot (by simp [h])
    have hun0 : ¬ B.adj u w₀ := by
      intro hu0
      have hwi0 : wi ≠ w₀ := fun h ↦ hu₃n0 (h ▸ hu3w)
      exact hne_ui (huniq_in wi hwi0 u ui huw hu0 huiw hui0)
    exact ⟨u, hun0, hne_u3, huw⟩
  rcases hother w00 u₀ hu0w0 hw00_u0.2 hw00_adj3 with ⟨u₄, hu4n0, hu4ne3, hu4w00⟩
  rcases hother w10 u₁ hu1w0 hw10_u1.2 hw10_adj3 with ⟨u₅, hu5n0, hu5ne3, hu5w10⟩
  rcases hother w20 u₂ hu2w0 hw20_u2.2 hw20_adj3 with ⟨u₆, hu6n0, hu6ne3, hu6w20⟩
  -- Since u₄ shares w00 with u₃, u₄ cannot ALSO share w10 or w20 with u₃ (else {u₃, u₄} ⊆ N(w00) ∩ N(w10)).
  have hno_share : ∀ (u : U) (x y : W), u ≠ u₃ → x ≠ w₀ → y ≠ w₀ → x ≠ y →
      B.adj u₃ x → B.adj u₃ y → B.adj u x → ¬ B.adj u y := by
    intro u x y hne hx0 hy0 hxy h3x h3y hux huy
    have hsub : ({u₃, u} : Finset U) ⊆ Finset.univ.filter (fun z : U ↦ B.adj z x ∧ B.adj z y) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3x, h3y⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, huy⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne.symm] at hc
    have h1 := hw₀ x y hx0 hy0 hxy
    omega
  have hdisj_w01 : w00 ≠ w10 := by
    dsimp [w00, w10]; split_ifs <;> apply hdisj01 <;> simp
  have hdisj_w02 : w00 ≠ w20 := by
    dsimp [w00, w20]; split_ifs <;> apply hdisj02 <;> simp
  have hdisj_w12 : w10 ≠ w20 := by
    dsimp [w10, w20]; split_ifs <;> apply hdisj12 <;> simp
  -- Deduce exact neighborhoods of u₄, u₅, u₆!
  have hu4_nw10 : ¬ B.adj u₄ w10 :=
    hno_share u₄ w00 w10 hu4ne3 hw00_u0.1 hw10_u1.1 hdisj_w01 hw00_adj3 hw10_adj3 hu4w00
  have hu4_nw20 : ¬ B.adj u₄ w20 :=
    hno_share u₄ w00 w20 hu4ne3 hw00_u0.1 hw20_u2.1 hdisj_w02 hw00_adj3 hw20_adj3 hu4w00
  have hu5_nw00 : ¬ B.adj u₅ w00 :=
    hno_share u₅ w10 w00 hu5ne3 hw10_u1.1 hw00_u0.1 hdisj_w01.symm hw10_adj3 hw00_adj3 hu5w10
  have hu5_nw20 : ¬ B.adj u₅ w20 :=
    hno_share u₅ w10 w20 hu5ne3 hw10_u1.1 hw20_u2.1 hdisj_w12 hw10_adj3 hw20_adj3 hu5w10
  have hu6_nw00 : ¬ B.adj u₆ w00 :=
    hno_share u₆ w20 w00 hu6ne3 hw20_u2.1 hw00_u0.1 hdisj_w02.symm hw20_adj3 hw00_adj3 hu6w20
  have hu6_nw10 : ¬ B.adj u₆ w10 :=
    hno_share u₆ w20 w10 hu6ne3 hw20_u2.1 hw10_u1.1 hdisj_w12.symm hw20_adj3 hw10_adj3 hu6w20
  have hpicks' : ∀ u : U, ¬ B.adj u w₀ →
      ((B.adj u w00 ∧ ¬ B.adj u w01) ∨ (¬ B.adj u w00 ∧ B.adj u w01)) ∧
      ((B.adj u w10 ∧ ¬ B.adj u w11) ∨ (¬ B.adj u w10 ∧ B.adj u w11)) ∧
      ((B.adj u w20 ∧ ¬ B.adj u w21) ∨ (¬ B.adj u w20 ∧ B.adj u w21)) := by
    intro u hun0
    have ⟨h0, h1, h2⟩ := hpicks u hun0
    refine ⟨?_, ?_, ?_⟩
    · dsimp [w00, w01]; by_cases h : B.adj u₃ a₀ <;> simp only [h, ite_true, ite_false]
      · exact h0
      · exact h0.elim (fun x ↦ Or.inr ⟨x.2, x.1⟩) (fun x ↦ Or.inl ⟨x.2, x.1⟩)
    · dsimp [w10, w11]; by_cases h : B.adj u₃ a₁ <;> simp only [h, ite_true, ite_false]
      · exact h1
      · exact h1.elim (fun x ↦ Or.inr ⟨x.2, x.1⟩) (fun x ↦ Or.inl ⟨x.2, x.1⟩)
    · dsimp [w20, w21]; by_cases h : B.adj u₃ a₂ <;> simp only [h, ite_true, ite_false]
      · exact h2
      · exact h2.elim (fun x ↦ Or.inr ⟨x.2, x.1⟩) (fun x ↦ Or.inl ⟨x.2, x.1⟩)
  have ⟨h40, h41, h42⟩ := hpicks' u₄ hu4n0
  have ⟨h50, h51, h52⟩ := hpicks' u₅ hu5n0
  have ⟨h60, h61, h62⟩ := hpicks' u₆ hu6n0
  have hu4_adj : B.adj u₄ w00 ∧ ¬ B.adj u₄ w01 ∧ ¬ B.adj u₄ w10 ∧ B.adj u₄ w11 ∧
      ¬ B.adj u₄ w20 ∧ B.adj u₄ w21 :=
    ⟨hu4w00, h40.elim (fun x ↦ x.2) (fun x ↦ (x.1 hu4w00).elim), hu4_nw10,
     h41.elim (fun x ↦ (hu4_nw10 x.1).elim) (fun x ↦ x.2), hu4_nw20,
     h42.elim (fun x ↦ (hu4_nw20 x.1).elim) (fun x ↦ x.2)⟩
  have hu5_adj : ¬ B.adj u₅ w00 ∧ B.adj u₅ w01 ∧ B.adj u₅ w10 ∧ ¬ B.adj u₅ w11 ∧
      ¬ B.adj u₅ w20 ∧ B.adj u₅ w21 :=
    ⟨hu5_nw00, h50.elim (fun x ↦ (hu5_nw00 x.1).elim) (fun x ↦ x.2), hu5w10,
     h51.elim (fun x ↦ x.2) (fun x ↦ (x.1 hu5w10).elim), hu5_nw20,
     h52.elim (fun x ↦ (hu5_nw20 x.1).elim) (fun x ↦ x.2)⟩
  have hu6_adj : ¬ B.adj u₆ w00 ∧ B.adj u₆ w01 ∧ ¬ B.adj u₆ w10 ∧ B.adj u₆ w11 ∧
      B.adj u₆ w20 ∧ ¬ B.adj u₆ w21 :=
    ⟨hu6_nw00, h60.elim (fun x ↦ (hu6_nw00 x.1).elim) (fun x ↦ x.2), hu6_nw10,
     h61.elim (fun x ↦ (hu6_nw10 x.1).elim) (fun x ↦ x.2), hu6w20,
     h62.elim (fun x ↦ x.2) (fun x ↦ (x.1 hu6w20).elim)⟩
  -- Step 6: Build the explicit bijections Fin 7 ≃ U and Fin 7 ≃ W matching HeawoodGraph!
  -- U-map: 0 ↦ u₀, 1 ↦ u₃, 2 ↦ u₅, 3 ↦ u₆, 4 ↦ u₂, 5 ↦ u₄, 6 ↦ u₁
  -- W-map: 0 ↦ w₀, 1 ↦ w00, 2 ↦ w10, 3 ↦ w01, 4 ↦ w20, 5 ↦ w21, 6 ↦ w11
  let fU : Fin 7 → U := ![u₀, u₃, u₅, u₆, u₂, u₄, u₁]
  let fW : Fin 7 → W := ![w₀, w00, w10, w01, w20, w21, w11]
  have hfU_inj : Function.Injective fU := by
    have h45 : u₄ ≠ u₅ := fun h ↦ hu5_nw00 (h ▸ hu4w00)
    have h46 : u₄ ≠ u₆ := fun h ↦ hu6_nw00 (h ▸ hu4w00)
    have h56 : u₅ ≠ u₆ := fun h ↦ hu6_nw10 (h ▸ hu5w10)
    have hneN0 : ∀ (x y : U), B.adj x w₀ → ¬ B.adj y w₀ → x ≠ y := fun _ _ hx hy h ↦ hy (h ▸ hx)
    have hnodup : ([u₀, u₃, u₅, u₆, u₂, u₄, u₁] : List U).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨hneN0 _ _ hu0w0 hu₃n0, hneN0 _ _ hu0w0 hu5n0, hneN0 _ _ hu0w0 hu6n0, hu02,
               hneN0 _ _ hu0w0 hu4n0, hu01⟩,
              ⟨hu5ne3.symm, hu6ne3.symm, (hneN0 _ _ hu2w0 hu₃n0).symm, hu4ne3.symm,
               (hneN0 _ _ hu1w0 hu₃n0).symm⟩,
              ⟨h56, (hneN0 _ _ hu2w0 hu5n0).symm, h45.symm, (hneN0 _ _ hu1w0 hu5n0).symm⟩,
              ⟨(hneN0 _ _ hu2w0 hu6n0).symm, h46.symm, (hneN0 _ _ hu1w0 hu6n0).symm⟩,
              ⟨hneN0 _ _ hu2w0 hu4n0, hu12.symm⟩,
              ⟨(hneN0 _ _ hu1w0 hu4n0).symm, not_false⟩⟩
    have hget := List.nodup_iff_injective_get.mp hnodup
    intro i j hij
    have hfeq : ∀ k : Fin 7, fU k = ([u₀, u₃, u₅, u₆, u₂, u₄, u₁] : List U).get ⟨k.val, k.isLt⟩ := by
      intro k; fin_cases k <;> rfl
    have heq : (⟨i.val, i.isLt⟩ : Fin ([u₀, u₃, u₅, u₆, u₂, u₄, u₁] : List U).length) =
        ⟨j.val, j.isLt⟩ := hget (by rw [← hfeq i, ← hfeq j, hij])
    exact Fin.ext (congrArg Fin.val heq)
  have hfW_inj : Function.Injective fW := by
    have hd01 : ∀ x y : W, (x = w00 ∨ x = w01) → (y = w10 ∨ y = w11) → x ≠ y := by
      intro x y hx hy
      have hx' : x = a₀ ∨ x = b₀ := by
        have : x ∈ ({w00, w01} : Finset W) := by rcases hx with rfl | rfl <;> simp
        rw [hw0_pair.1] at this; simpa using this
      have hy' : y = a₁ ∨ y = b₁ := by
        have : y ∈ ({w10, w11} : Finset W) := by rcases hy with rfl | rfl <;> simp
        rw [hw1_pair.1] at this; simpa using this
      exact hdisj01 x y hx' hy'
    have hd02 : ∀ x y : W, (x = w00 ∨ x = w01) → (y = w20 ∨ y = w21) → x ≠ y := by
      intro x y hx hy
      have hx' : x = a₀ ∨ x = b₀ := by
        have : x ∈ ({w00, w01} : Finset W) := by rcases hx with rfl | rfl <;> simp
        rw [hw0_pair.1] at this; simpa using this
      have hy' : y = a₂ ∨ y = b₂ := by
        have : y ∈ ({w20, w21} : Finset W) := by rcases hy with rfl | rfl <;> simp
        rw [hw2_pair.1] at this; simpa using this
      exact hdisj02 x y hx' hy'
    have hd12 : ∀ x y : W, (x = w10 ∨ x = w11) → (y = w20 ∨ y = w21) → x ≠ y := by
      intro x y hx hy
      have hx' : x = a₁ ∨ x = b₁ := by
        have : x ∈ ({w10, w11} : Finset W) := by rcases hx with rfl | rfl <;> simp
        rw [hw1_pair.1] at this; simpa using this
      have hy' : y = a₂ ∨ y = b₂ := by
        have : y ∈ ({w20, w21} : Finset W) := by rcases hy with rfl | rfl <;> simp
        rw [hw2_pair.1] at this; simpa using this
      exact hdisj12 x y hx' hy'
    have hnodup : ([w₀, w00, w10, w01, w20, w21, w11] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨hw00_u0.1.symm, hw10_u1.1.symm, hw01_u0.1.symm, hw20_u2.1.symm, hw21_u2.1.symm,
               hw11_u1.1.symm⟩,
              ⟨hd01 _ _ (Or.inl rfl) (Or.inl rfl), hw0_pair.2, hd02 _ _ (Or.inl rfl) (Or.inl rfl),
               hd02 _ _ (Or.inl rfl) (Or.inr rfl), hd01 _ _ (Or.inl rfl) (Or.inr rfl)⟩,
              ⟨(hd01 _ _ (Or.inr rfl) (Or.inl rfl)).symm, hd12 _ _ (Or.inl rfl) (Or.inl rfl),
               hd12 _ _ (Or.inl rfl) (Or.inr rfl), hw1_pair.2⟩,
              ⟨hd02 _ _ (Or.inr rfl) (Or.inl rfl), hd02 _ _ (Or.inr rfl) (Or.inr rfl),
               hd01 _ _ (Or.inr rfl) (Or.inr rfl)⟩,
              ⟨hw2_pair.2, (hd12 _ _ (Or.inr rfl) (Or.inl rfl)).symm⟩,
              ⟨(hd12 _ _ (Or.inr rfl) (Or.inr rfl)).symm, not_false⟩⟩
    have hget := List.nodup_iff_injective_get.mp hnodup
    intro i j hij
    have hfeq : ∀ k : Fin 7, fW k = ([w₀, w00, w10, w01, w20, w21, w11] : List W).get ⟨k.val, k.isLt⟩ := by
      intro k; fin_cases k <;> rfl
    have heq : (⟨i.val, i.isLt⟩ : Fin ([w₀, w00, w10, w01, w20, w21, w11] : List W).length) =
        ⟨j.val, j.isLt⟩ := hget (by rw [← hfeq i, ← hfeq j, hij])
    exact Fin.ext (congrArg Fin.val heq)
  let eU : Fin 7 ≃ U := Equiv.ofBijective fU
    ((Fintype.bijective_iff_injective_and_card fU).mpr ⟨hfU_inj, by rw [Fintype.card_fin, h7]⟩)
  let eW : Fin 7 ≃ W := Equiv.ofBijective fW
    ((Fintype.bijective_iff_injective_and_card fW).mpr ⟨hfW_inj, by rw [Fintype.card_fin, h7W]⟩)
  -- Helper: non-adjacencies for u₀, u₁, u₂.
  have hu0_n10 : ¬ B.adj u₀ w10 := fun h ↦ hu01 (huniq_in w10 hw10_u1.1 u₀ u₁ h hu0w0 hw10_u1.2 hu1w0)
  have hu0_n11 : ¬ B.adj u₀ w11 := fun h ↦ hu01 (huniq_in w11 hw11_u1.1 u₀ u₁ h hu0w0 hw11_u1.2 hu1w0)
  have hu0_n20 : ¬ B.adj u₀ w20 := fun h ↦ hu02 (huniq_in w20 hw20_u2.1 u₀ u₂ h hu0w0 hw20_u2.2 hu2w0)
  have hu0_n21 : ¬ B.adj u₀ w21 := fun h ↦ hu02 (huniq_in w21 hw21_u2.1 u₀ u₂ h hu0w0 hw21_u2.2 hu2w0)
  have hu1_n00 : ¬ B.adj u₁ w00 := fun h ↦ hu01 (huniq_in w00 hw00_u0.1 u₀ u₁ hw00_u0.2 hu0w0 h hu1w0)
  have hu1_n01 : ¬ B.adj u₁ w01 := fun h ↦ hu01 (huniq_in w01 hw01_u0.1 u₀ u₁ hw01_u0.2 hu0w0 h hu1w0)
  have hu1_n20 : ¬ B.adj u₁ w20 := fun h ↦ hu12 (huniq_in w20 hw20_u2.1 u₁ u₂ h hu1w0 hw20_u2.2 hu2w0)
  have hu1_n21 : ¬ B.adj u₁ w21 := fun h ↦ hu12 (huniq_in w21 hw21_u2.1 u₁ u₂ h hu1w0 hw21_u2.2 hu2w0)
  have hu2_n00 : ¬ B.adj u₂ w00 := fun h ↦ hu02 (huniq_in w00 hw00_u0.1 u₀ u₂ hw00_u0.2 hu0w0 h hu2w0)
  have hu2_n01 : ¬ B.adj u₂ w01 := fun h ↦ hu02 (huniq_in w01 hw01_u0.1 u₀ u₂ hw01_u0.2 hu0w0 h hu2w0)
  have hu2_n10 : ¬ B.adj u₂ w10 := fun h ↦ hu12 (huniq_in w10 hw10_u1.1 u₁ u₂ hw10_u1.2 hu1w0 h hu2w0)
  have hu2_n11 : ¬ B.adj u₂ w11 := fun h ↦ hu12 (huniq_in w11 hw11_u1.1 u₁ u₂ hw11_u1.2 hu1w0 h hu2w0)
  refine ⟨(CubicBip.Iso.symm ⟨eU, eW, fun i j ↦ ?_⟩)⟩
  change B.adj (fU i) (fW j) ↔ HeawoodGraph.adj i j
  fin_cases i
  · fin_cases j
    · exact iff_of_true hu0w0 (by decide)
    · exact iff_of_true hw00_u0.2 (by decide)
    · exact iff_of_false hu0_n10 (by decide)
    · exact iff_of_true hw01_u0.2 (by decide)
    · exact iff_of_false hu0_n20 (by decide)
    · exact iff_of_false hu0_n21 (by decide)
    · exact iff_of_false hu0_n11 (by decide)
  · fin_cases j
    · exact iff_of_false hu₃n0 (by decide)
    · exact iff_of_true hw00_adj3 (by decide)
    · exact iff_of_true hw10_adj3 (by decide)
    · exact iff_of_false hw01_nadj3 (by decide)
    · exact iff_of_true hw20_adj3 (by decide)
    · exact iff_of_false hw21_nadj3 (by decide)
    · exact iff_of_false hw11_nadj3 (by decide)
  · fin_cases j
    · exact iff_of_false hu5n0 (by decide)
    · exact iff_of_false hu5_adj.1 (by decide)
    · exact iff_of_true hu5_adj.2.2.1 (by decide)
    · exact iff_of_true hu5_adj.2.1 (by decide)
    · exact iff_of_false hu5_adj.2.2.2.2.1 (by decide)
    · exact iff_of_true hu5_adj.2.2.2.2.2 (by decide)
    · exact iff_of_false hu5_adj.2.2.2.1 (by decide)
  · fin_cases j
    · exact iff_of_false hu6n0 (by decide)
    · exact iff_of_false hu6_adj.1 (by decide)
    · exact iff_of_false hu6_adj.2.2.1 (by decide)
    · exact iff_of_true hu6_adj.2.1 (by decide)
    · exact iff_of_true hu6_adj.2.2.2.2.1 (by decide)
    · exact iff_of_false hu6_adj.2.2.2.2.2 (by decide)
    · exact iff_of_true hu6_adj.2.2.2.1 (by decide)
  · fin_cases j
    · exact iff_of_true hu2w0 (by decide)
    · exact iff_of_false hu2_n00 (by decide)
    · exact iff_of_false hu2_n10 (by decide)
    · exact iff_of_false hu2_n01 (by decide)
    · exact iff_of_true hw20_u2.2 (by decide)
    · exact iff_of_true hw21_u2.2 (by decide)
    · exact iff_of_false hu2_n11 (by decide)
  · fin_cases j
    · exact iff_of_false hu4n0 (by decide)
    · exact iff_of_true hu4_adj.1 (by decide)
    · exact iff_of_false hu4_adj.2.2.1 (by decide)
    · exact iff_of_false hu4_adj.2.1 (by decide)
    · exact iff_of_false hu4_adj.2.2.2.2.1 (by decide)
    · exact iff_of_true hu4_adj.2.2.2.2.2 (by decide)
    · exact iff_of_true hu4_adj.2.2.2.1 (by decide)
  · fin_cases j
    · exact iff_of_true hu1w0 (by decide)
    · exact iff_of_false hu1_n00 (by decide)
    · exact iff_of_true hw10_u1.2 (by decide)
    · exact iff_of_false hu1_n01 (by decide)
    · exact iff_of_false hu1_n20 (by decide)
    · exact iff_of_false hu1_n21 (by decide)
    · exact iff_of_true hw11_u1.2 (by decide)

/-- **Uniqueness of HeawoodGraph at order 7 under IsC4FreeMinusOneVertex:**
every CubicBip U W with Fintype.card U = 7 and IsC4FreeMinusOneVertex is isomorphic to
HeawoodGraph. -/
theorem iso_heawood_of_card_eq_seven_of_isC4FreeMinusOneVertex {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W) (h7 : Fintype.card U = 7) (h : B.IsC4FreeMinusOneVertex) :
    Nonempty (CubicBip.Iso B HeawoodGraph) := by
  rcases h with hW | hU
  · exact iso_heawood_of_card_eq_seven_of_isC4FreeMinusOneW B h7 hW
  · have h7W : Fintype.card W = 7 := B.card_eq ▸ h7
    rcases iso_heawood_of_card_eq_seven_of_isC4FreeMinusOneW B.dual h7W hU with ⟨iso⟩
    exact ⟨iso.dual.trans heawoodGraph_iso_dual⟩

end MathLean.Erdos151.C4
