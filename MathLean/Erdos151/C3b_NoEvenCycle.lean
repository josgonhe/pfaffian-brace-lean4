module

public import MathLean.Erdos151.C3a_Digraph

/-!
# Fase C, Bloque C3b: no even directed cycle, and the C1+C2+C3 bridge

If the contracted digraph of a 3-uniform, 3-regular hypergraph is strongly connected and contains
an even directed cycle, the hypergraph is 2-colorable (Thomassen's argument): colour the cycle
alternately, and colour each further vertex opposite to a successor one step closer to the cycle.
Hence a minimally non-2-colorable core coming from C1+C2 yields a 2-regular, strongly connected
contracted digraph with no even directed cycle.
-/

@[expose] public section

namespace MathLean.Erdos151.C3

open Finset MathLean.Erdos151.C1

variable {α : Type*} [DecidableEq α]

/-- The digraph has a directed cycle of even length `2 * k`, `k ≥ 1`. -/
def HasEvenDirectedCycle {β : Type*} (D : β → β → Prop) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (f : Fin (2 * k) ↪ β), ∀ i : Fin (2 * k),
    D (f i) (f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)

section Layers

variable {β : Type*} [DecidableEq β] [Fintype β]

/-- Vertices that reach `C` in at most `d` backward steps (along arcs pointing into `C`). -/
def reachWithin (D : β → β → Prop) [DecidableRel D] (C : Finset β) : ℕ → Finset β
  | 0 => C
  | d + 1 => reachWithin D C d ∪ Finset.univ.filter (fun u ↦ ∃ w ∈ reachWithin D C d, D u w)

lemma reachWithin_zero (D : β → β → Prop) [DecidableRel D] (C : Finset β) :
    reachWithin D C 0 = C := rfl

lemma reachWithin_succ (D : β → β → Prop) [DecidableRel D] (C : Finset β) (d : ℕ) :
    reachWithin D C (d + 1) =
      reachWithin D C d ∪ Finset.univ.filter (fun u ↦ ∃ w ∈ reachWithin D C d, D u w) := rfl

lemma reachWithin_mono (D : β → β → Prop) [DecidableRel D] (C : Finset β) {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) : reachWithin D C d₁ ⊆ reachWithin D C d₂ := by
  induction d₂ with
  | zero =>
    have : d₁ = 0 := by omega
    subst this; exact Finset.Subset.refl _
  | succ d ih =>
    by_cases h' : d₁ ≤ d
    · exact (ih h').trans (by rw [reachWithin_succ]; exact Finset.subset_union_left)
    · have : d₁ = d + 1 := by omega
      subst this; exact Finset.Subset.refl _

lemma mem_reachWithin_succ_of_arc (D : β → β → Prop) [DecidableRel D] (C : Finset β) {d : ℕ}
    {u w : β} (hw : w ∈ reachWithin D C d) (huw : D u w) : u ∈ reachWithin D C (d + 1) := by
  rw [reachWithin_succ]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, huw⟩)

/-- If `u` reaches some vertex of `C` along arcs of `D`, then `u` lies in some layer. -/
lemma exists_mem_reachWithin_of_reach (D : β → β → Prop) [DecidableRel D] (C : Finset β)
    {u v : β} (h : DigraphReach D u v) :
    v ∈ C → ∃ d, u ∈ reachWithin D C d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro hv; exact ⟨0, by rw [reachWithin_zero]; exact hv⟩
  | head hab _ ih =>
    intro hv
    rcases ih hv with ⟨d, hd⟩
    exact ⟨d + 1, mem_reachWithin_succ_of_arc D C hd hab⟩

end Layers

/-- **Thomassen's colouring.** If the contracted digraph is strongly connected and has an even
directed cycle, then `H` is 2-colorable. -/
theorem two_colorable_of_even_directed_cycle {H : Finset (Finset α)}
    (_h3 : ∀ e ∈ H, e.card = 3)
    (_hreg : ∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = 3)
    (M : hypergraphSupport H ≃ H)
    (_hM : ∀ u : hypergraphSupport H, (u : α) ∈ (M u : Finset α))
    (hsc : DigraphStronglyConnected (contractedDigraph M))
    (hcyc : HasEvenDirectedCycle (contractedDigraph M)) :
    HypergraphTwoColorable H := by
  classical
  let U := hypergraphSupport H
  let D := contractedDigraph M
  rcases hcyc with ⟨k, hk, f, hf⟩
  have hpos : 0 < 2 * k := by omega
  let C : Finset U := Finset.univ.image f
  let succ : Fin (2 * k) → Fin (2 * k) := fun i ↦ ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ hpos⟩
  -- every vertex lies in some layer
  have hreach : ∀ u : U, ∃ d, u ∈ reachWithin D C d := by
    intro u
    have h0 : f ⟨0, hpos⟩ ∈ C := Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩
    exact exists_mem_reachWithin_of_reach D C (hsc u (f ⟨0, hpos⟩)) h0
  -- successor flips parity, since the length is even
  have hpar : ∀ i : Fin (2 * k), ((succ i).val % 2 = 0) ↔ ¬ (i.val % 2 = 0) := by
    intro i
    have hi := i.isLt
    simp only [succ]
    by_cases h : i.val + 1 < 2 * k
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : i.val + 1 = 2 * k := by omega
      rw [this, Nat.mod_self]; omega
  -- the layer colouring
  let colorLayer : ℕ → U → Bool := fun d ↦
    Nat.rec
      (fun u ↦ if h : ∃ i : Fin (2 * k), f i = u then decide ((Classical.choose h).val % 2 = 0)
        else false)
      (fun d prev u ↦
        if u ∈ reachWithin D C d then prev u
        else if h : ∃ w ∈ reachWithin D C d, D u w then !(prev (Classical.choose h))
        else false)
      d
  have hL0 : ∀ u, colorLayer 0 u =
      if h : ∃ i : Fin (2 * k), f i = u then decide ((Classical.choose h).val % 2 = 0)
      else false := fun _ ↦ rfl
  have hLs : ∀ d u, colorLayer (d + 1) u =
      if u ∈ reachWithin D C d then colorLayer d u
      else if h : ∃ w ∈ reachWithin D C d, D u w then !(colorLayer d (Classical.choose h))
      else false := fun _ _ ↦ rfl
  -- stability
  have hstab_succ : ∀ d u, u ∈ reachWithin D C d → colorLayer (d + 1) u = colorLayer d u := by
    intro d u hu
    rw [hLs, ite_eq_left hu]
  have hstab : ∀ d₂ d₁, d₁ ≤ d₂ → ∀ u, u ∈ reachWithin D C d₁ →
      colorLayer d₂ u = colorLayer d₁ u := by
    intro d₂
    induction d₂ with
    | zero =>
      intro d₁ h u _
      have : d₁ = 0 := by omega
      subst this; rfl
    | succ d ih =>
      intro d₁ h u hu
      by_cases h' : d₁ ≤ d
      · have hu' : u ∈ reachWithin D C d := reachWithin_mono D C h' hu
        rw [hstab_succ d u hu', ih d₁ h' u hu]
      · have : d₁ = d + 1 := by omega
        subst this; rfl
  -- colours of cycle vertices
  have hcycle_mem : ∀ i : Fin (2 * k), f i ∈ reachWithin D C 0 := by
    intro i
    rw [reachWithin_zero]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hcycle_color : ∀ i : Fin (2 * k), colorLayer 0 (f i) = decide (i.val % 2 = 0) := by
    intro i
    have hex : ∃ j : Fin (2 * k), f j = f i := ⟨i, rfl⟩
    rw [hL0, dite_eq_left hex]
    have : Classical.choose hex = i := f.injective (Classical.choose_spec hex)
    rw [this]
  -- the colouring of U
  let cU : U → Bool := fun u ↦ colorLayer (Nat.find (hreach u)) u
  have hcU_stable : ∀ u d, u ∈ reachWithin D C d → cU u = colorLayer d u := by
    intro u d hd
    have hmin : Nat.find (hreach u) ≤ d := Nat.find_min' (hreach u) hd
    exact (hstab d _ hmin u (Nat.find_spec (hreach u))).symm
  let c : α → Bool := fun x ↦ if h : x ∈ U then cU ⟨x, h⟩ else false
  -- every vertex of a matched edge lies in U, and c on it is cU
  have hc_val : ∀ (e : U), ∀ x ∈ (M e : Finset α), ∃ hx : x ∈ U, c x = cU ⟨x, hx⟩ := by
    intro e x hx
    have hxU : x ∈ U := matched_subset_support M e hx
    exact ⟨hxU, by simp [c, hxU]⟩
  refine ⟨c, ?_⟩
  intro e he
  let u : U := M.symm ⟨e, he⟩
  have hue : (M u : Finset α) = e := by simp [u]
  -- it suffices to find two vertices of M u with opposite cU colours
  suffices key : ∃ x y : U, (x : α) ∈ (M u : Finset α) ∧ (y : α) ∈ (M u : Finset α) ∧
      cU x = true ∧ cU y = false by
    rcases key with ⟨x, y, hx, hy, hcx, hcy⟩
    rw [← hue]
    refine ⟨⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
    · have := (hc_val u x hx).2; rw [this]; exact hcx
    · have := (hc_val u y hy).2; rw [this]; exact hcy
  -- an arc u → w gives w ∈ M u
  have harc_mem : ∀ w : U, D u w → (w : α) ∈ (M u : Finset α) := fun w hw ↦ hw.2
  by_cases h0 : Nat.find (hreach u) = 0
  · -- u is on the cycle
    have huC : u ∈ C := by
      have := Nat.find_spec (hreach u)
      rwa [h0, reachWithin_zero] at this
    rcases Finset.mem_image.mp huC with ⟨i, _, hiu⟩
    let j := succ i
    have harc : D (f i) (f j) := hf i
    have hu_col : cU u = decide (i.val % 2 = 0) := by
      rw [hcU_stable u 0 (hiu ▸ hcycle_mem i), ← hiu, hcycle_color]
    have hj_col : cU (f j) = decide (j.val % 2 = 0) := by
      rw [hcU_stable (f j) 0 (hcycle_mem j), hcycle_color]
    have harc' : D u (f j) := hiu ▸ harc
    have hne : u ≠ f j := harc'.1
    have hmem_u : (u : α) ∈ (M u : Finset α) := _hM u
    have hmem_j : ((f j : U) : α) ∈ (M u : Finset α) := harc_mem _ harc'
    -- opposite colours
    have hopp : (i.val % 2 = 0) ↔ ¬ (j.val % 2 = 0) := (by have := hpar i; tauto : (i.val % 2 = 0) ↔ ¬ (j.val % 2 = 0))
    by_cases hi : i.val % 2 = 0
    · have hj : ¬ (j.val % 2 = 0) := hopp.mp hi
      exact ⟨u, f j, hmem_u, hmem_j, by rw [hu_col]; simp [hi], by rw [hj_col]; simp [hj]⟩
    · have hj : j.val % 2 = 0 := by
        by_contra hj; exact hi (hopp.mpr hj)
      exact ⟨f j, u, hmem_j, hmem_u, by rw [hj_col]; simp [hj], by rw [hu_col]; simp [hi]⟩
  · -- u is in a later layer: colour opposite to a successor one layer earlier
    obtain ⟨d, hd⟩ : ∃ d, Nat.find (hreach u) = d + 1 :=
      ⟨Nat.find (hreach u) - 1, by omega⟩
    have hu_not : u ∉ reachWithin D C d := by
      intro hmem
      have := Nat.find_min' (hreach u) hmem
      omega
    have hspec := Nat.find_spec (hreach u)
    rw [hd] at hspec
    have hu_in : u ∈ reachWithin D C (d + 1) := hspec
    have hex : ∃ w ∈ reachWithin D C d, D u w := by
      rw [reachWithin_succ] at hu_in
      rcases Finset.mem_union.mp hu_in with h | h
      · exact absurd h hu_not
      · exact (Finset.mem_filter.mp h).2
    let w := Classical.choose hex
    have hw : w ∈ reachWithin D C d ∧ D u w := Classical.choose_spec hex
    have hu_col : cU u = !(colorLayer d w) := by
      have h1 : cU u = colorLayer (d + 1) u := hcU_stable u (d + 1) hspec
      rw [h1, hLs, ite_eq_right hu_not, dite_eq_left hex]
    have hw_col : cU w = colorLayer d w := hcU_stable w d hw.1
    have hmem_u : (u : α) ∈ (M u : Finset α) := _hM u
    have hmem_w : (w : α) ∈ (M u : Finset α) := harc_mem _ hw.2
    cases hcw : cU w
    · exact ⟨u, w, hmem_u, hmem_w, by rw [hu_col, ← hw_col, hcw]; rfl, hcw⟩
    · exact ⟨w, u, hmem_w, hmem_u, hcw, by rw [hu_col, ← hw_col, hcw]; rfl⟩

/-- **Bridge C1 + C2 + C3.** If `G` has at most 3 triangles per edge and is not
triangle-2-colorable, then some minimally non-2-colorable triangle core `T'` has support at least
8, as many triangles as support vertices, and a perfect matching whose contracted digraph is
2-regular, strongly connected, and has no even directed cycle. -/
theorem exists_strong_no_even_dicycle_of_not_two_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg3 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 3)
    (hnot : ¬ GraphTriangleTwoColorable G) :
    ∃ (T' : Finset (Finset (Finset (Fin n)))),
      T' ⊆ triangleHypergraph G ∧ T'.Nonempty ∧ HypergraphMinNonTwoColorable T' ∧
      8 ≤ (hypergraphSupport T').card ∧ T'.card = (hypergraphSupport T').card ∧
      ∃ M : hypergraphSupport T' ≃ T',
        (∀ u : hypergraphSupport T', (u : Finset (Fin n)) ∈ (M u : Finset (Finset (Fin n)))) ∧
        (∀ u : hypergraphSupport T', (Finset.univ.filter (fun v ↦ contractedDigraph M u v)).card = 2) ∧
        (∀ v : hypergraphSupport T', (Finset.univ.filter (fun u ↦ contractedDigraph M u v)).card = 2) ∧
        DigraphStronglyConnected (contractedDigraph M) ∧
        ¬ HasEvenDirectedCycle (contractedDigraph M) := by
  classical
  rcases MathLean.Erdos151.C2.eight_le_support_of_min_non_two_colorable_triangle_core hdeg3 hnot with
    ⟨T', hsub, hne, hmin, hcard, hreg, h8, _⟩
  have h3 : ∀ e ∈ T', e.card = 3 := fun e he ↦ triangleHypergraph_three_uniform G e (hsub he)
  rcases exists_perfect_matching_of_three_regular h3 hreg hcard with ⟨M, hM⟩
  have hsc := strongly_connected_of_min_non_two_colorable hmin h3 hreg M hM
  refine ⟨T', hsub, hne, hmin, h8, hcard, M, hM, ?_, ?_, hsc, ?_⟩
  · exact fun u ↦ card_outNeighbors_eq_two h3 M hM u
  · exact fun v ↦ card_inNeighbors_eq_two hreg M hM v
  · intro hcyc
    exact hmin.1 (two_colorable_of_even_directed_cycle h3 hreg M hM hsc hcyc)

end MathLean.Erdos151.C3
