module

public import MathLean.Erdos151.D2_FourSums

/-!
# Fase D, Bloque D3-1: Elementary brace operations and McCuaig's primitive brace families

First micro-session of McCuaig (2001, *Brace Generation*, J. Graph Theory 38(3), 124–169).
Formalizes:
1. Elementary brace operations: addEdge, deleteEdge, IsRemovableEdge, IsBraceMinimal,
   isBrace_addEdge, matching-minor links (hasMatchingMinor_of_addEdge / deleteEdge),
   isRemovableEdge_addEdge, and the strictly decreasing well-founded measure braceMeasure.
2. All three infinite primitive brace families of McCuaig (2001), with IsBrace formally proved:
   - Bipartite prisms: bipartitePrism k (2 ≤ k, |U| = |W| = 2k; Q₃ at k = 2).
   - Bipartite Möbius ladders: mobiusLadder k (3 ≤ k, Odd k, |U| = |W| = k; K₃,₃ at k = 3,
     with mobiusLadder_three_iso_K33 and not_pfaffian_mobiusLadder_three via D1).
   - Biwheels: biwheel k (3 ≤ k, |U| = |W| = k + 1, without the removable hub-to-hub edge;
     Q₃ at k = 3).
3. Clean interface for D3-2: IsMcCuaigPrimitiveBrace, isBrace_of_isMcCuaigPrimitiveBrace,
   McCuaigBraceReductionStep, and McCuaigBraceGenerationTheorem : Prop (never an axiom).
-/

@[expose] public section

namespace MathLean.Erdos151.D3

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3
  MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2

/-! ### 1. Elementary brace operations, removable edges, and well-founded measure -/

/-- Extensionality for BipGraph (decAdj is a subsingleton). -/
lemma bipGraph_ext {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G₁ G₂ : BipGraph U W} (h : ∀ u w, G₁.adj u w ↔ G₂.adj u w) : G₁ = G₂ := by
  cases G₁ with
  | mk adj1 dec1 =>
    cases G₂ with
    | mk adj2 dec2 =>
      have hadj : adj1 = adj2 := funext (fun u ↦ funext (fun w ↦ propext (h u w)))
      subst hadj
      have hdec : dec1 = dec2 := Subsingleton.elim dec1 dec2
      subst hdec
      rfl

/-- Isomorphism preserves BipGraph.IsBrace. -/
theorem isBrace_of_iso {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂}
    (e : BipGraph.Iso G₁ G₂) (hbr : G₁.IsBrace) : G₂.IsBrace := by
  letI := G₁.decAdj
  letI := G₂.decAdj
  have hcU : Fintype.card U₁ = Fintype.card U₂ := Fintype.card_congr e.eU
  have hcW : Fintype.card W₁ = Fintype.card W₂ := Fintype.card_congr e.eW
  have hbr1 := hbr.1
  refine ⟨by omega, fun S hSne hSle ↦ ?_⟩
  let S₁ : Finset U₁ := S.image e.eU.symm
  have hS₁card : S₁.card = S.card := Finset.card_image_of_injective S e.eU.symm.injective
  have hS₁ne : S₁.Nonempty := hSne.image _
  have hS₁le : S₁.card + 2 ≤ Fintype.card U₁ := by omega
  have hN₁ := hbr.2 S₁ hS₁ne hS₁le
  let N₁ : Finset W₁ := Finset.univ.filter (fun w : W₁ ↦ ∃ u ∈ S₁, G₁.adj u w)
  let N₂ : Finset W₂ := Finset.univ.filter (fun w : W₂ ↦ ∃ u ∈ S, G₂.adj u w)
  have hEq : N₁.image e.eW = N₂ := by
    ext w₂
    simp only [N₁, N₂, S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w₁, ⟨u₁, ⟨u₂, hu₂, rfl⟩, hadj⟩, rfl⟩
      exact ⟨u₂, hu₂, (e.map_adj (e.eU.symm u₂) w₁).mpr (by simpa using hadj) |> fun h ↦ by simpa using h⟩
    · rintro ⟨u₂, hu₂, hadj⟩
      refine ⟨e.eW.symm w₂, ⟨e.eU.symm u₂, ⟨u₂, hu₂, rfl⟩, ?_⟩, e.eW.apply_symm_apply w₂⟩
      exact (e.map_adj (e.eU.symm u₂) (e.eW.symm w₂)).mp (by simpa using hadj)
  have hNcard : N₁.card = N₂.card := by
    rw [← hEq, Finset.card_image_of_injective N₁ e.eW.injective]
  change S.card + 2 ≤ N₂.card
  change S₁.card + 2 ≤ N₁.card at hN₁
  omega

/-- Add a single edge (u₀, w₀) to a bipartite graph G. -/
def addEdge {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) : BipGraph U W where
  adj u w := G.adj u w ∨ (u = u₀ ∧ w = w₀)
  decAdj u w := by letI := G.decAdj; infer_instance

/-- Delete a single edge (u₀, w₀) from a bipartite graph G. -/
def deleteEdge {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) : BipGraph U W where
  adj u w := G.adj u w ∧ ¬ (u = u₀ ∧ w = w₀)
  decAdj u w := by letI := G.decAdj; infer_instance

/-- An edge (u₀, w₀) of G is removable if it belongs to G and deleting it yields a brace. -/
def IsRemovableEdge {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) : Prop :=
  G.adj u₀ w₀ ∧ (deleteEdge G u₀ w₀).IsBrace

/-- A brace is brace-minimal if it has no removable edge. -/
def IsBraceMinimal {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) : Prop :=
  G.IsBrace ∧ ∀ u w, ¬ IsRemovableEdge G u w

/-- Adding an edge to a brace preserves IsBrace. -/
theorem isBrace_addEdge {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (u₀ : U) (w₀ : W) :
    (addEdge G u₀ w₀).IsBrace := by
  letI := G.decAdj
  letI := (addEdge G u₀ w₀).decAdj
  refine ⟨hbr.1, fun S hSne hSle ↦ ?_⟩
  have hG := hbr.2 S hSne hSle
  have hsub : (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w)) ⊆
      Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, (addEdge G u₀ w₀).adj u w) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, hadj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, u, hu, Or.inl hadj⟩
  exact hG.trans (Finset.card_le_card hsub)

/-- Deleting an added non-edge recovers G identically. -/
lemma deleteEdge_addEdge_of_not_adj {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W}
    (hnot : ¬ G.adj u₀ w₀) :
    deleteEdge (addEdge G u₀ w₀) u₀ w₀ = G := by
  apply bipGraph_ext
  intro u w
  simp only [deleteEdge, addEdge]
  constructor
  · rintro ⟨h | h, hne⟩
    · exact h
    · exact (hne h).elim
  · intro hadj
    exact ⟨Or.inl hadj, fun ⟨hu, hw⟩ ↦ hnot (hu ▸ hw ▸ hadj)⟩

/-- Adding a non-edge (u₀, w₀) to a brace makes (u₀, w₀) a removable edge. -/
theorem isRemovableEdge_addEdge {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hbr : G.IsBrace) {u₀ : U} {w₀ : W} (hnot : ¬ G.adj u₀ w₀) :
    IsRemovableEdge (addEdge G u₀ w₀) u₀ w₀ := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
  rw [deleteEdge_addEdge_of_not_adj hnot]
  exact hbr

/-- Identity conformal subgraph inclusion whenever G₁ ⊆ G₂ on the same vertex parts. -/
def conformalSubgraph_of_sub {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G₁ G₂ : BipGraph U W}
    (hsub : ∀ u w, G₁.adj u w → G₂.adj u w) : ConformalSubgraph G₁ G₂ where
  ιU := Function.Embedding.refl U
  ιW := Function.Embedding.refl W
  map_adj := hsub
  M_rest :=
    { toFun := fun u ↦ (u.prop ⟨u.val, rfl⟩).elim
      invFun := fun w ↦ (w.prop ⟨w.val, rfl⟩).elim
      left_inv := fun u ↦ (u.prop ⟨u.val, rfl⟩).elim
      right_inv := fun w ↦ (w.prop ⟨w.val, rfl⟩).elim }
  M_rest_adj := fun u ↦ (u.prop ⟨u.val, rfl⟩).elim

/-- G is a matching minor of addEdge G u₀ w₀. -/
theorem hasMatchingMinor_of_addEdge {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) :
    HasMatchingMinor G (addEdge G u₀ w₀) :=
  HasMatchingMinor.conformal (conformalSubgraph_of_sub (fun _ _ h ↦ Or.inl h))

/-- deleteEdge G u₀ w₀ is a matching minor of G. -/
theorem hasMatchingMinor_of_deleteEdge {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) :
    HasMatchingMinor (deleteEdge G u₀ w₀) G :=
  HasMatchingMinor.conformal (conformalSubgraph_of_sub (fun _ _ h ↦ h.1))

/-- Well-founded size measure for McCuaig brace generation: |U| + |E(G)|. -/
def braceMeasure {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) : ℕ :=
  Fintype.card U + (edgeFinset G).card

/-- Deleting an existing edge strictly decreases braceMeasure. -/
theorem braceMeasure_deleteEdge_lt {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W}
    (hadj : G.adj u₀ w₀) :
    braceMeasure (deleteEdge G u₀ w₀) < braceMeasure G := by
  have hss : edgeFinset (deleteEdge G u₀ w₀) ⊂ edgeFinset G := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
    · exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
    · have hmem : (u₀, w₀) ∈ edgeFinset (deleteEdge G u₀ w₀) :=
        heq.symm ▸ mem_edgeFinset.mpr hadj
      exact (mem_edgeFinset.mp hmem).2 ⟨rfl, rfl⟩
  have hlt := Finset.card_lt_card hss
  dsimp only [braceMeasure]
  omega

/-! ### 2. Cyclic shift lemmas on Fin k -/

/-- Cyclic predecessor on Fin k (for 1 ≤ k). -/
def finPred {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩

/-- Cyclic successor on Fin k (for 1 ≤ k). -/
def finSucc {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩

lemma finSucc_finPred {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    finSucc hk (finPred hk i) = i := by
  ext; dsimp only [finSucc, finPred]
  have h : ((i.val + (k - 1)) % k + 1) % k = (i.val + k) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma finPred_finSucc {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    finPred hk (finSucc hk i) = i := by
  ext; dsimp only [finSucc, finPred]
  have h : ((i.val + 1) % k + (k - 1)) % k = (i.val + k) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma finSucc_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (finSucc hk) :=
  Function.LeftInverse.injective (finPred_finSucc hk)

lemma finPred_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (finPred hk) :=
  Function.LeftInverse.injective (finSucc_finPred hk)

/-- Any proper nonempty subset A of Fin k expands under finSucc: |A| + 1 ≤ |A ∪ A.image finSucc|. -/
lemma card_lt_union_finSucc {k : ℕ} (hk : 1 ≤ k) {A : Finset (Fin k)}
    (hAne : A.Nonempty) (hAlt : A.card < k) :
    A.card + 1 ≤ (A ∪ A.image (finSucc hk)).card := by
  by_contra hle
  push_neg at hle
  have hsub_eq : A ∪ A.image (finSucc hk) = A :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
  have hclosed : ∀ i ∈ A, finSucc hk i ∈ A := by
    intro i hi
    rw [← hsub_eq]
    exact Finset.mem_union_right A (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  rcases hAne with ⟨a₀, ha₀⟩
  have hshift : ∀ n : ℕ, (⟨(a₀.val + n) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ A := by
    intro n
    induction n with
    | zero => simpa [Nat.mod_eq_of_lt a₀.isLt] using ha₀
    | succ m ih =>
      have hstep := hclosed _ ih
      have heq : finSucc hk ⟨(a₀.val + m) % k, Nat.mod_lt _ (by omega)⟩ =
          ⟨(a₀.val + (m + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only [finSucc]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact heq ▸ hstep
  have hall : A = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx := hshift (x.val + k - a₀.val)
    have heq : (⟨(a₀.val + (x.val + k - a₀.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = x := by
      ext; dsimp only
      have h1 : a₀.val + (x.val + k - a₀.val) = x.val + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    exact heq ▸ hx
  rw [hall, Finset.card_univ, Fintype.card_fin] at hAlt
  omega

/-- Dual version: any proper nonempty subset A of Fin k expands under finPred. -/
lemma card_lt_union_finPred {k : ℕ} (hk : 1 ≤ k) {A : Finset (Fin k)}
    (hAne : A.Nonempty) (hAlt : A.card < k) :
    A.card + 1 ≤ (A ∪ A.image (finPred hk)).card := by
  have h1 := card_lt_union_finSucc hk hAne hAlt
  have heq : (A ∪ A.image (finPred hk)).image (finSucc hk) = A ∪ A.image (finSucc hk) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨y, hy | ⟨z, hz, rfl⟩, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
      · rw [finSucc_finPred]; exact Or.inl hz
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨finPred hk x, Or.inr ⟨x, hx, rfl⟩, finSucc_finPred hk x⟩
      · exact ⟨y, Or.inl hy, rfl⟩
  rw [← Finset.card_image_of_injective (A ∪ A.image (finPred hk)) (finSucc_injective hk), heq]
  exact h1

/-- If a proper nonempty subset A of Fin k satisfies |A ∪ A.image finPred| = |A| + 1, then A is
a single cyclic interval {a, a+1, ..., a+|A|-1} mod k. -/
lemma exists_cyclic_interval_of_card_union_finPred_eq {k : ℕ} (hk : 1 ≤ k) {A : Finset (Fin k)}
    (hAne : A.Nonempty) (hAlt : A.card < k)
    (heq : (A ∪ A.image (finPred hk)).card = A.card + 1) :
    ∃ a : Fin k, ∀ t : ℕ, t < A.card →
      (⟨(a.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ A ∧
      ∀ x ∈ A, ∃ t < A.card, x = ⟨(a.val + t) % k, Nat.mod_lt _ (by omega)⟩ := by
  let B : Finset (Fin k) := A.image (finPred hk) \ A
  have hBcard : B.card = 1 := by
    have hdisj : Disjoint A B := disjoint_sdiff_self_right
    have hunion : A ∪ B = A ∪ A.image (finPred hk) := by simp [B]
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, heq] at hc
    omega
  rcases Finset.card_eq_one.mp hBcard with ⟨b, hB⟩
  have hbB : b ∈ B := by rw [hB]; exact Finset.mem_singleton_self b
  have hb_not : b ∉ A := (Finset.mem_sdiff.mp hbB).2
  let a : Fin k := finSucc hk b
  have haA : a ∈ A := by
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hbB).1 with ⟨x, hxA, hxb⟩
    have hax : a = x := by dsimp only [a]; rw [← hxb, finSucc_finPred]
    exact hax ▸ hxA
  have huniq : ∀ x ∈ A, finPred hk x ∉ A → x = a := by
    intro x hxA hpx
    have hmem : finPred hk x ∈ B :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, hxA, rfl⟩, hpx⟩
    rw [hB, Finset.mem_singleton] at hmem
    dsimp only [a]
    rw [← hmem, finSucc_finPred]
  have hlen : ∀ t : ℕ, t < A.card →
      (⟨(a.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ A := by
    intro t ht
    by_contra hnot
    -- Find the smallest m ≤ t such that (a + m) % k ∉ A
    have hex : ∃ m, (⟨(a.val + m) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∉ A := ⟨t, hnot⟩
    let m := Nat.find hex
    have hm_spec : (⟨(a.val + m) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∉ A := Nat.find_spec hex
    have hm_le : m ≤ t := Nat.find_min' hex hnot
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      apply hm_spec
      simpa [hm0, Nat.mod_eq_of_lt a.isLt] using haA
    let I : Finset (Fin k) := (Finset.range m).image (fun r ↦ ⟨(a.val + r) % k, Nat.mod_lt _ (by omega)⟩)
    have hIsub : I ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      exact Classical.byContradiction (fun h ↦ Nat.find_min hex (Finset.mem_range.mp hr) h)
    have hIcard : I.card = m := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro r₁ hr₁ r₂ hr₂ heq'
      have h1 := Finset.mem_range.mp hr₁
      have h2 := Finset.mem_range.mp hr₂
      have hv := congrArg Fin.val heq'
      dsimp only at hv
      have hm_lt_k : m < k := by omega
      by_cases hlt1 : a.val + r₁ < k <;> by_cases hlt2 : a.val + r₂ < k
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; omega
      · have : (a.val + r₂) % k = a.val + r₂ - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hlt1, this] at hv; omega
      · have : (a.val + r₁) % k = a.val + r₁ - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.mod_eq_of_lt hlt2] at hv; omega
      · have h1' : (a.val + r₁) % k = a.val + r₁ - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2' : (a.val + r₂) % k = a.val + r₂ - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2'] at hv; omega
    have hAI_ne : (A \ I).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_eq_card hIsub
      omega
    -- Every element of A \ I has its finPred also in A \ I (since x ≠ a and x ≠ a + m)
    have hclosed : ∀ x ∈ A \ I, finPred hk x ∈ A \ I := by
      intro x hx
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
      have hxa : x ≠ a := fun h ↦ hxI (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr hm_pos, by ext; simp [h, Nat.mod_eq_of_lt a.isLt]⟩)
      have hpxA : finPred hk x ∈ A := by
        by_contra hnot'
        exact hxa (huniq x hxA hnot')
      refine Finset.mem_sdiff.mpr ⟨hpxA, fun hpxI ↦ ?_⟩
      rcases Finset.mem_image.mp hpxI with ⟨r, hr, hreq⟩
      have hrlt : r < m := Finset.mem_range.mp hr
      have hx_eq : x = ⟨(a.val + (r + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
        have h1 : x = finSucc hk (finPred hk x) := (finSucc_finPred hk x).symm
        rw [h1, ← hreq]
        ext; dsimp only [finSucc]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      by_cases hrm : r + 1 < m
      · exact hxI (Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr hrm, hx_eq.symm⟩)
      · have hrm' : r + 1 = m := by omega
        exact hm_spec (hrm' ▸ hx_eq ▸ hxA)
    have hAI_lt : (A \ I).card < k := by
      have := Finset.card_le_card (Finset.sdiff_subset : A \ I ⊆ A)
      omega
    have hexp := card_lt_union_finPred hk hAI_ne hAI_lt
    have hunion_eq : (A \ I) ∪ (A \ I).image (finPred hk) = A \ I := by
      ext x; simp only [Finset.mem_union, Finset.mem_image]
      exact ⟨fun h ↦ h.elim id (fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hclosed y hy), Or.inl⟩
    rw [hunion_eq] at hexp
    omega
  refine ⟨a, fun t ht ↦ ⟨hlen t ht, fun x hxA ↦ ?_⟩⟩
  let I : Finset (Fin k) := (Finset.range A.card).image (fun r ↦ ⟨(a.val + r) % k, Nat.mod_lt _ (by omega)⟩)
  have hIsub : I ⊆ A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
    exact hlen r (Finset.mem_range.mp hr)
  have hIcard : I.card = A.card := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq'
    have h1 := Finset.mem_range.mp hr₁
    have h2 := Finset.mem_range.mp hr₂
    have hv := congrArg Fin.val heq'
    dsimp only at hv
    by_cases hlt1 : a.val + r₁ < k <;> by_cases hlt2 : a.val + r₂ < k
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; omega
    · have : (a.val + r₂) % k = a.val + r₂ - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hlt1, this] at hv; omega
    · have : (a.val + r₁) % k = a.val + r₁ - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.mod_eq_of_lt hlt2] at hv; omega
    · have h1' : (a.val + r₁) % k = a.val + r₁ - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (a.val + r₂) % k = a.val + r₂ - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at hv; omega
  have hIA : I = A := Finset.eq_of_subset_of_card_le hIsub (le_of_eq hIcard.symm)
  rw [← hIA] at hxA
  rcases Finset.mem_image.mp hxA with ⟨r, hr, rfl⟩
  exact ⟨r, Finset.mem_range.mp hr, rfl⟩

/-! ### 3. McCuaig's three infinite primitive brace families -/

/-- **Family 1 — Bipartite Prisms** (C_{2k} □ K₂, 2 ≤ k, |U| = |W| = 2k; Q₃ at k = 2).
- Copy false (top): (i, false) ∈ U adj to (i, false), (finPred i, false) ∈ W.
- Copy true (bottom): (i, true) ∈ U adj to (i, true), (finSucc i, true) ∈ W.
- Rungs: (i, false) ∈ U adj to (i, true) ∈ W, and (i, true) ∈ U adj to (i, false) ∈ W. -/
def bipartitePrism (k : ℕ) (hk : 2 ≤ k) : BipGraph (Fin k × Bool) (Fin k × Bool) where
  adj u w :=
    match u.2, w.2 with
    | false, false => w.1 = u.1 ∨ w.1 = finPred (by omega) u.1
    | false, true  => w.1 = u.1
    | true,  false => w.1 = u.1
    | true,  true  => w.1 = u.1 ∨ w.1 = finSucc (by omega) u.1
  decAdj u w := by rcases u with ⟨u₁, u₂⟩; rcases w with ⟨w₁, w₂⟩; cases u₂ <;> cases w₂ <;> infer_instance

/-- Every bipartite prism bipartitePrism k (2 ≤ k) is a brace. -/
theorem bipartitePrism_isBrace (k : ℕ) (hk : 2 ≤ k) :
    (bipartitePrism k hk).IsBrace := by
  letI := (bipartitePrism k hk).decAdj
  refine ⟨rfl, fun S hSne hSle ↦ ?_⟩
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ (i, false) ∈ S)
  let S₁ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ (i, true) ∈ S)
  have hScard : S.card = S₀.card + S₁.card := by
    let P₀ : Finset (Fin k × Bool) := S.filter (fun p ↦ p.2 = false)
    let P₁ : Finset (Fin k × Bool) := S.filter (fun p ↦ p.2 = true)
    have hdisj : Disjoint P₀ P₁ := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      have h0 := (Finset.mem_filter.mp hp0).2
      have h1 := (Finset.mem_filter.mp hp1).2
      rw [h0] at h1; exact Bool.noConfusion h1
    have hunion : P₀ ∪ P₁ = S := by
      ext p; simp only [P₀, P₁, Finset.mem_union, Finset.mem_filter]
      cases p.2 <;> simp
    have hP₀ : P₀.card = S₀.card := by
      have : S₀.image (fun i ↦ (i, false)) = P₀ := by
        ext ⟨i, b⟩; cases b <;> simp [S₀, P₀]
      rw [← this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    have hP₁ : P₁.card = S₁.card := by
      have : S₁.image (fun i ↦ (i, true)) = P₁ := by
        ext ⟨i, b⟩; cases b <;> simp [S₁, P₁]
      rw [← this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hP₀, hP₁]
  let N : Finset (Fin k × Bool) :=
    Finset.univ.filter (fun w : Fin k × Bool ↦ ∃ u ∈ S, (bipartitePrism k hk).adj u w)
  let N₀ : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ (j, false) ∈ N)
  let N₁ : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ (j, true) ∈ N)
  have hNcard : N.card = N₀.card + N₁.card := by
    let Q₀ : Finset (Fin k × Bool) := N.filter (fun p ↦ p.2 = false)
    let Q₁ : Finset (Fin k × Bool) := N.filter (fun p ↦ p.2 = true)
    have hdisj : Disjoint Q₀ Q₁ := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      have h0 := (Finset.mem_filter.mp hp0).2
      have h1 := (Finset.mem_filter.mp hp1).2
      rw [h0] at h1; exact Bool.noConfusion h1
    have hunion : Q₀ ∪ Q₁ = N := by
      ext p; simp only [Q₀, Q₁, Finset.mem_union, Finset.mem_filter]
      cases p.2 <;> simp
    have hQ₀ : Q₀.card = N₀.card := by
      have : N₀.image (fun i ↦ (i, false)) = Q₀ := by
        ext ⟨i, b⟩; cases b <;> simp [N₀, Q₀]
      rw [← this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    have hQ₁ : Q₁.card = N₁.card := by
      have : N₁.image (fun i ↦ (i, true)) = Q₁ := by
        ext ⟨i, b⟩; cases b <;> simp [N₁, Q₁]
      rw [← this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hQ₀, hQ₁]
  let A : Finset (Fin k) := S₀ ∪ S₁
  let B : Finset (Fin k) := S₀ ∩ S₁
  have hAB : A.card + B.card = S.card := by
    rw [hScard]; exact Finset.card_union_add_card_inter S₀ S₁
  have hB_le_A : B.card ≤ A.card := Finset.card_le_card (Finset.inter_subset_union)
  have hA_sub_N₀ : A ⊆ N₀ := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases Finset.mem_union.mp hj with hj0 | hj1
    · exact ⟨(j, false), (Finset.mem_filter.mp hj0).2, Or.inl rfl⟩
    · exact ⟨(j, true), (Finset.mem_filter.mp hj1).2, rfl⟩
  have hA_sub_N₁ : A ⊆ N₁ := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases Finset.mem_union.mp hj with hj0 | hj1
    · exact ⟨(j, false), (Finset.mem_filter.mp hj0).2, rfl⟩
    · exact ⟨(j, true), (Finset.mem_filter.mp hj1).2, Or.inl rfl⟩
  have hpred_sub_N₀ : S₀.image (finPred (by omega)) ⊆ N₀ := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi0, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(i, false), (Finset.mem_filter.mp hi0).2, Or.inr rfl⟩⟩⟩
  have hsucc_sub_N₁ : S₁.image (finSucc (by omega)) ⊆ N₁ := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi1, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(i, true), (Finset.mem_filter.mp hi1).2, Or.inr rfl⟩⟩⟩
  have hcardU : Fintype.card (Fin k × Bool) = 2 * k := by simp [mul_comm]
  have hN₀_ge_A : A.card ≤ N₀.card := Finset.card_le_card hA_sub_N₀
  have hN₁_ge_A : A.card ≤ N₁.card := Finset.card_le_card hA_sub_N₁
  change S.card + 2 ≤ N.card
  by_cases hdiff : 2 ≤ A.card - B.card
  · omega
  · have hAne : A.Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_pos.mpr hSne
      omega
    have hAlt : A.card < k := by
      have hA_le_k : A.card ≤ k := by
        simpa [Fintype.card_fin] using Finset.card_le_univ A
      omega
    by_cases hS₀A : S₀ = A
    · have hN₀_ge : A.card + 1 ≤ N₀.card := by
        have hsub : A ∪ A.image (finPred (by omega)) ⊆ N₀ :=
          Finset.union_subset hA_sub_N₀ (hS₀A ▸ hpred_sub_N₀)
        exact (card_lt_union_finPred (by omega) hAne hAlt).trans (Finset.card_le_card hsub)
      by_cases hS₁A : S₁ = A
      · have hN₁_ge : A.card + 1 ≤ N₁.card := by
          have hsub : A ∪ A.image (finSucc (by omega)) ⊆ N₁ :=
            Finset.union_subset hA_sub_N₁ (hS₁A ▸ hsucc_sub_N₁)
          exact (card_lt_union_finSucc (by omega) hAne hAlt).trans (Finset.card_le_card hsub)
        omega
      · have hS₁lt : S₁.card < A.card := by
          apply Finset.card_lt_card
          exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, hS₁A⟩
        have hB_eq : B = S₁ := by
          ext x; simp only [B, Finset.mem_inter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS₀A.symm ▸ Finset.mem_union_right S₀ h, h⟩⟩
        rw [hB_eq] at hAB
        omega
    · have hS₀lt : S₀.card < A.card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hS₀A⟩
      have hS₁A : S₁ = A := by
        have hle1 : A.card - B.card ≤ 1 := by omega
        have hS₁ge : A.card ≤ S₁.card := by omega
        exact Finset.eq_of_subset_of_card_le Finset.subset_union_right hS₁ge
      have hN₁_ge : A.card + 1 ≤ N₁.card := by
        have hsub : A ∪ A.image (finSucc (by omega)) ⊆ N₁ :=
          Finset.union_subset hA_sub_N₁ (hS₁A ▸ hsucc_sub_N₁)
        exact (card_lt_union_finSucc (by omega) hAne hAlt).trans (Finset.card_le_card hsub)
      have hB_eq : B = S₀ := by
        ext x; simp only [B, Finset.mem_inter]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS₁A.symm ▸ Finset.mem_union_left S₁ h⟩⟩
      rw [hB_eq] at hAB
      omega

/-- **Family 2 — Bipartite Möbius Ladders** (M_{2k}, 3 ≤ k, Odd k, |U| = |W| = k; K₃,₃ at k = 3).
Vertex i ∈ U is adjacent to i, finPred i, and (i + (k - 1)/2) mod k in W. -/
def mobiusLadder (k : ℕ) (hk : 3 ≤ k) : BipGraph (Fin k) (Fin k) where
  adj u w :=
    w = u ∨ w = finPred (by omega) u ∨
    w = ⟨(u.val + (k - 1) / 2) % k, Nat.mod_lt _ (by omega)⟩
  decAdj _ _ := inferInstance

/-- Every bipartite Möbius ladder mobiusLadder k (3 ≤ k, Odd k) is a brace. -/
theorem mobiusLadder_isBrace (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    (mobiusLadder k hk).IsBrace := by
  rcases hodd with ⟨h, rfl⟩
  have hh_ge : 1 ≤ h := by omega
  have hdiv : (2 * h + 1 - 1) / 2 = h := by omega
  refine ⟨rfl, fun S hSne hSle ↦ ?_⟩
  rw [Fintype.card_fin] at hSle
  let N : Finset (Fin (2 * h + 1)) :=
    Finset.univ.filter (fun w ↦ ∃ u ∈ S, (mobiusLadder (2 * h + 1) hk).adj u w)
  have hsub1 : S ∪ S.image (finPred (by omega)) ⊆ N := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hw with hwS | hwP
    · exact ⟨w, hwS, Or.inl rfl⟩
    · rcases Finset.mem_image.mp hwP with ⟨u, huS, rfl⟩
      exact ⟨u, huS, Or.inr (Or.inl rfl)⟩
  have hAlt : S.card < 2 * h + 1 := by omega
  have hexp := card_lt_union_finPred (by omega) hSne hAlt
  have hNge1 : S.card + 1 ≤ N.card := hexp.trans (Finset.card_le_card hsub1)
  suffices h : S.card + 2 ≤ N.card by convert h
  by_contra hlt
  push_neg at hlt
  have hNeq : N.card = S.card + 1 := by omega
  have hunion_eq_N : S ∪ S.image (finPred (by omega)) = N :=
    Finset.eq_of_subset_of_card_le hsub1 (by omega)
  have hunion_card : (S ∪ S.image (finPred (by omega))).card = S.card + 1 := by
    rw [hunion_eq_N, hNeq]
  obtain ⟨a, ha⟩ := exists_cyclic_interval_of_card_union_finPred_eq (by omega) hSne hAlt hunion_card
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have ha0 : a ∈ S := by
    have := (ha 0 hSpos).1
    simpa [Nat.mod_eq_of_lt a.isLt] using this
  -- Every w ∈ N is either finPred a or (a + t) % k for some t < S.card
  have hN_char : ∀ w ∈ N, w = finPred (by omega) a ∨
      ∃ t < S.card, w = ⟨(a.val + t) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro w hw
    rw [← hunion_eq_N] at hw
    rcases Finset.mem_union.mp hw with hwS | hwP
    · exact Or.inr ((ha 0 hSpos).2 w hwS)
    · rcases Finset.mem_image.mp hwP with ⟨u, huS, rfl⟩
      rcases (ha 0 hSpos).2 u huS with ⟨t, ht, rfl⟩
      by_cases ht0 : t = 0
      · left; subst ht0; simp [Nat.mod_eq_of_lt a.isLt]
      · right
        refine ⟨t - 1, by omega, ?_⟩
        ext; dsimp only [finPred]
        have h1 : ((a.val + t) % (2 * h + 1) + (2 * h + 1 - 1)) % (2 * h + 1) =
            (a.val + (t - 1) + (2 * h + 1)) % (2 * h + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [h1, Nat.add_mod_right]
  -- Step 1: (a + h) % k ∈ N implies h < S.card
  have hah_mem : (⟨(a.val + h) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h + 1)) ∈ N :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha0, Or.inr (Or.inr (by simp [hdiv]))⟩
  have hh_lt_S : h < S.card := by
    rcases hN_char _ hah_mem with hpred | ⟨t, ht, hteq⟩
    · have hv := congrArg Fin.val hpred
      dsimp only [finPred] at hv
      have hdiff : (a.val + h) % (2 * h + 1) ≠ (a.val + (2 * h + 1 - 1)) % (2 * h + 1) := by
        intro heq'
        have hmod : (h : ℕ) % (2 * h + 1) = (2 * h) % (2 * h + 1) := by
          have : (a.val + h + (2 * h + 1 - a.val)) % (2 * h + 1) =
              (a.val + (2 * h + 1 - 1) + (2 * h + 1 - a.val)) % (2 * h + 1) := by
            rw [Nat.add_mod (a.val + h), heq', ← Nat.add_mod]
          have hL : a.val + h + (2 * h + 1 - a.val) = h + (2 * h + 1) := by omega
          have hR : a.val + (2 * h + 1 - 1) + (2 * h + 1 - a.val) = 2 * h + (2 * h + 1) := by omega
          rw [hL, hR, Nat.add_mod_right, Nat.add_mod_right] at this
          exact this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      exact (hdiff hv).elim
    · have hv := congrArg Fin.val hteq
      dsimp only at hv
      have hmod : h % (2 * h + 1) = t % (2 * h + 1) := by
        have : (a.val + h + (2 * h + 1 - a.val)) % (2 * h + 1) =
            (a.val + t + (2 * h + 1 - a.val)) % (2 * h + 1) := by
          rw [Nat.add_mod (a.val + h), hv, ← Nat.add_mod]
        have hL : a.val + h + (2 * h + 1 - a.val) = h + (2 * h + 1) := by omega
        have hR : a.val + t + (2 * h + 1 - a.val) = t + (2 * h + 1) := by omega
        rw [hL, hR, Nat.add_mod_right, Nat.add_mod_right] at this
        exact this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  -- Step 2: (a + h - 1) ∈ S, so its antipodal neighbor (a + 2h - 1) % k ∈ N, contradiction!
  have hah1_mem : (⟨(a.val + (h - 1)) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h + 1)) ∈ S :=
    (ha (h - 1) (by omega)).1
  have hbad_mem : (⟨(a.val + (2 * h - 1)) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h + 1)) ∈ N := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(a.val + (h - 1)) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩, hah1_mem, Or.inr (Or.inr ?_)⟩
    ext; dsimp only
    rw [hdiv, Nat.add_mod ((a.val + (h - 1)) % (2 * h + 1)), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rcases hN_char _ hbad_mem with hpred | ⟨t, ht, hteq⟩
  · have hv := congrArg Fin.val hpred
    dsimp only [finPred] at hv
    have hmod : (2 * h - 1) % (2 * h + 1) = (2 * h) % (2 * h + 1) := by
      have : (a.val + (2 * h - 1) + (2 * h + 1 - a.val)) % (2 * h + 1) =
          (a.val + (2 * h + 1 - 1) + (2 * h + 1 - a.val)) % (2 * h + 1) := by
        rw [Nat.add_mod (a.val + (2 * h - 1)), hv, ← Nat.add_mod]
      have hL : a.val + (2 * h - 1) + (2 * h + 1 - a.val) = (2 * h - 1) + (2 * h + 1) := by omega
      have hR : a.val + (2 * h + 1 - 1) + (2 * h + 1 - a.val) = 2 * h + (2 * h + 1) := by omega
      rw [hL, hR, Nat.add_mod_right, Nat.add_mod_right] at this
      exact this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · have hv := congrArg Fin.val hteq
    dsimp only at hv
    have hmod : (2 * h - 1) % (2 * h + 1) = t % (2 * h + 1) := by
      have : (a.val + (2 * h - 1) + (2 * h + 1 - a.val)) % (2 * h + 1) =
          (a.val + t + (2 * h + 1 - a.val)) % (2 * h + 1) := by
        rw [Nat.add_mod (a.val + (2 * h - 1)), hv, ← Nat.add_mod]
      have hL : a.val + (2 * h - 1) + (2 * h + 1 - a.val) = (2 * h - 1) + (2 * h + 1) := by omega
      have hR : a.val + t + (2 * h + 1 - a.val) = t + (2 * h + 1) := by omega
      rw [hL, hR, Nat.add_mod_right, Nat.add_mod_right] at this
      exact this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega

/-- mobiusLadder 3 is isomorphic to K33.toBipGraph. -/
def mobiusLadder_three_iso_K33 :
    BipGraph.Iso K33.toBipGraph (mobiusLadder 3 (le_refl 3)) where
  eU := Equiv.refl (Fin 3)
  eW := Equiv.refl (Fin 3)
  map_adj u w := by
    fin_cases u <;> fin_cases w <;> simp [K33, CubicBip.toBipGraph, mobiusLadder, finPred]

/-- Direct corollary via D1: mobiusLadder 3 is not Pfaffian. -/
theorem not_pfaffian_mobiusLadder_three :
    ¬ HasBipartitePfaffianSigning (mobiusLadder 3 (le_refl 3)) :=
  not_pfaffian_of_k33_minor (HasMatchingMinor.iso mobiusLadder_three_iso_K33)

/-- **Family 3 — Biwheels** (3 ≤ k, |U| = |W| = k + 1; Q₃ at k = 3).
Vertex none is the hub on each side; vertices (some i) form the rim cycle C_{2k}.
The hub-to-hub edge (none, none) is omitted because it is removable. -/
def biwheel (k : ℕ) (hk : 3 ≤ k) : BipGraph (Option (Fin k)) (Option (Fin k)) where
  adj u w :=
    match u, w with
    | none,   none   => False
    | none,   some _ => True
    | some _, none   => True
    | some i, some j => j = i ∨ j = finPred (by omega) i
  decAdj u w := by cases u <;> cases w <;> infer_instance

/-- Every biwheel biwheel k (3 ≤ k) is a brace. -/
theorem biwheel_isBrace (k : ℕ) (hk : 3 ≤ k) :
    (biwheel k hk).IsBrace := by
  refine ⟨rfl, fun S hSne hSle ↦ ?_⟩
  have hcard : Fintype.card (Option (Fin k)) = k + 1 := by simp
  rw [hcard] at hSle
  let N : Finset (Option (Fin k)) :=
    Finset.univ.filter (fun w ↦ ∃ u ∈ S, (biwheel k hk).adj u w)
  change S.card + 2 ≤ N.card
  by_cases hnone : (none : Option (Fin k)) ∈ S
  · have hrim_sub : (Finset.univ.image (some : Fin k → Option (Fin k))) ⊆ N := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, none, hnone, trivial⟩
    have hrim_card : (Finset.univ.image (some : Fin k → Option (Fin k))).card = k := by
      rw [Finset.card_image_of_injective _ (Option.some_injective (Fin k)), Finset.card_univ, Fintype.card_fin]
    have hN_ge_k : k ≤ N.card := by have := Finset.card_le_card hrim_sub; omega
    by_cases hmax : S.card = k - 1
    · have hex : ∃ i : Fin k, some i ∈ S := by
        have hSge2 : 2 ≤ S.card := by omega
        have hne : (S.erase none).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hnone]; omega)
        rcases hne with ⟨x, hx⟩
        cases x with
        | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
        | some i => exact ⟨i, (Finset.mem_erase.mp hx).2⟩
      rcases hex with ⟨i, hiS⟩
      have hnoneN : (none : Option (Fin k)) ∈ N :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, some i, hiS, trivial⟩
      have hN_eq : N = Finset.univ := by
        ext w; simp only [Finset.mem_univ, iff_true]
        cases w with
        | none => exact hnoneN
        | some j => exact hrim_sub (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      rw [hN_eq, Finset.card_univ, hcard]
      omega
    · omega
  · let S₀ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ some i ∈ S)
    have hS_eq : S₀.image some = S := by
      ext x; cases x with
      | none => simp [hnone]
      | some i => simp [S₀]
    have hS₀card : S₀.card = S.card := by
      rw [← hS_eq, Finset.card_image_of_injective _ (Option.some_injective (Fin k))]
    have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [hS₀card]; exact Finset.card_pos.mpr hSne)
    have hS₀lt : S₀.card < k := by omega
    have hexp := card_lt_union_finPred (by omega) hS₀ne hS₀lt
    let M : Finset (Option (Fin k)) :=
      insert none ((S₀ ∪ S₀.image (finPred (by omega))).image some)
    have hMsub : M ⊆ N := by
      intro w hw
      simp only [M, Finset.mem_insert, Finset.mem_image, Finset.mem_union] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hw with rfl | ⟨j, hj0 | ⟨i, hi0, rfl⟩, rfl⟩
      · rcases hS₀ne with ⟨i, hi0⟩
        exact ⟨some i, (Finset.mem_filter.mp hi0).2, trivial⟩
      · exact ⟨some j, (Finset.mem_filter.mp hj0).2, Or.inl rfl⟩
      · exact ⟨some i, (Finset.mem_filter.mp hi0).2, Or.inr rfl⟩
    have hMcard : M.card = (S₀ ∪ S₀.image (finPred (by omega))).card + 1 := by
      have hnot : (none : Option (Fin k)) ∉ (S₀ ∪ S₀.image (finPred (by omega))).image some := by
        simp
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Option.some_injective (Fin k))]
    have := Finset.card_le_card hMsub
    omega

/-! ### 4. Interface for D3-2 (McCuaig Brace Generation) -/

/-- A bipartite graph G is one of McCuaig's three infinite primitive brace families
(up to bipartition-preserving isomorphism). -/
def IsMcCuaigPrimitiveBrace {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) : Prop :=
  (∃ (k : ℕ) (hk : 2 ≤ k), Nonempty (BipGraph.Iso (bipartitePrism k hk) G)) ∨
  (∃ (k : ℕ) (hk : 3 ≤ k), Odd k ∧ Nonempty (BipGraph.Iso (mobiusLadder k hk) G)) ∨
  (∃ (k : ℕ) (hk : 3 ≤ k), Nonempty (BipGraph.Iso (biwheel k hk) G))

/-- Every McCuaig primitive brace satisfies BipGraph.IsBrace. -/
theorem isBrace_of_isMcCuaigPrimitiveBrace {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hp : IsMcCuaigPrimitiveBrace G) : G.IsBrace := by
  rcases hp with ⟨k, hk, ⟨e⟩⟩ | ⟨k, hk, hodd, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · exact isBrace_of_iso e (bipartitePrism_isBrace k hk)
  · exact isBrace_of_iso e (mobiusLadder_isBrace k hk hodd)
  · exact isBrace_of_iso e (biwheel_isBrace k hk)

/-- A McCuaig brace reduction step from G: a strictly smaller brace H (under braceMeasure)
that is a matching minor of G. -/
def McCuaigBraceReductionStep {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) : Prop :=
  ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
    (H : BipGraph U' W'),
    3 ≤ Fintype.card U' ∧
    H.IsBrace ∧ braceMeasure H < braceMeasure G ∧ HasMatchingMinor H G

/-- Deleting a removable edge immediately yields a McCuaigBraceReductionStep. -/
theorem mcCuaigBraceReductionStep_of_removable {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W}
    (hcard : 3 ≤ Fintype.card U) (hrem : IsRemovableEdge G u₀ w₀) :
    McCuaigBraceReductionStep G :=
  ⟨U, W, inferInstance, inferInstance, inferInstance, inferInstance,
    deleteEdge G u₀ w₀, hcard, hrem.2, braceMeasure_deleteEdge_lt hrem.1,
    hasMatchingMinor_of_deleteEdge G u₀ w₀⟩

/-- **McCuaig's Brace Generation Theorem (2001) — explicit Prop interface for D3-2 (never an axiom):**
Every bipartite brace G with 4 ≤ |U| is either one of the three primitive families
(bipartite prism, Möbius ladder, or biwheel) or admits a strictly smaller brace matching minor. -/
def McCuaigBraceGenerationTheorem : Prop :=
  ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W),
    4 ≤ Fintype.card U →
    G.IsBrace →
    IsMcCuaigPrimitiveBrace G ∨ McCuaigBraceReductionStep G


/-! ### 5. D3-2: Tight sets, submodularity, uncrossing, and removable edge characterization -/

/-- Neighborhood finset of S ⊆ U in a bipartite graph G : BipGraph U W. -/
def nbrs {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (S : Finset U) : Finset W :=
  letI := G.decAdj
  Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w)

@[simp]
lemma mem_nbrs {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {S : Finset U} {w : W} :
    w ∈ nbrs G S ↔ ∃ u ∈ S, G.adj u w := by
  letI := G.decAdj
  simp [nbrs]

/-- A subset S ⊆ U is tight in G if 1 ≤ |S| ≤ |U| - 2 and |N_G(S)| = |S| + 2. -/
def IsTightSet {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (S : Finset U) : Prop :=
  S.Nonempty ∧ S.card + 2 ≤ Fintype.card U ∧ (nbrs G S).card = S.card + 2

lemma nbrs_union {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (A B : Finset U) :
    nbrs G (A ∪ B) = nbrs G A ∪ nbrs G B := by
  ext w
  simp only [mem_nbrs, Finset.mem_union]
  constructor
  · rintro ⟨u, huA | huB, hadj⟩
    · exact Or.inl ⟨u, huA, hadj⟩
    · exact Or.inr ⟨u, huB, hadj⟩
  · rintro (⟨u, huA, hadj⟩ | ⟨u, huB, hadj⟩)
    · exact ⟨u, Or.inl huA, hadj⟩
    · exact ⟨u, Or.inr huB, hadj⟩

lemma nbrs_inter_subset {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (A B : Finset U) :
    nbrs G (A ∩ B) ⊆ nbrs G A ∩ nbrs G B := by
  intro w hw
  rcases mem_nbrs.mp hw with ⟨u, hu, hadj⟩
  rcases Finset.mem_inter.mp hu with ⟨huA, huB⟩
  exact Finset.mem_inter.mpr ⟨mem_nbrs.mpr ⟨u, huA, hadj⟩, mem_nbrs.mpr ⟨u, huB, hadj⟩⟩

/-- **Submodularity of bipartite neighborhoods:**
|N(A ∪ B)| + |N(A ∩ B)| ≤ |N(A)| + |N(B)|. -/
theorem card_nbrs_union_add_inter_le {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (A B : Finset U) :
    (nbrs G (A ∪ B)).card + (nbrs G (A ∩ B)).card ≤ (nbrs G A).card + (nbrs G B).card := by
  rw [nbrs_union]
  have hle := Finset.card_le_card (nbrs_inter_subset G A B)
  have hEq := Finset.card_union_add_card_inter (nbrs G A) (nbrs G B)
  omega

/-- **Lovász–McCuaig uncrossing lemma for tight sets in a brace:**
If A and B are tight in a brace G with (A ∩ B).Nonempty and |A ∪ B| + 2 ≤ |U|, then both
A ∩ B and A ∪ B are tight in G. -/
theorem isTightSet_inter_and_union {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hbr : G.IsBrace)
    {A B : Finset U} (hA : IsTightSet G A) (hB : IsTightSet G B)
    (hinter : (A ∩ B).Nonempty) (hunion : (A ∪ B).card + 2 ≤ Fintype.card U) :
    IsTightSet G (A ∩ B) ∧ IsTightSet G (A ∪ B) := by
  have hinter_le : (A ∩ B).card + 2 ≤ Fintype.card U := by
    have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    have h2 := hA.2.1
    omega
  have hunion_ne : (A ∪ B).Nonempty := hA.1.mono Finset.subset_union_left
  have hN_inter : (A ∩ B).card + 2 ≤ (nbrs G (A ∩ B)).card := by
    have h := hbr.2 (A ∩ B) hinter hinter_le
    have heq : nbrs G (A ∩ B) = Finset.univ.filter (fun w : W ↦ ∃ u ∈ A ∩ B, G.adj u w) := by
      ext w; simp [mem_nbrs]
    rw [heq]; exact h
  have hN_union : (A ∪ B).card + 2 ≤ (nbrs G (A ∪ B)).card := by
    have h := hbr.2 (A ∪ B) hunion_ne hunion
    have heq : nbrs G (A ∪ B) = Finset.univ.filter (fun w : W ↦ ∃ u ∈ A ∪ B, G.adj u w) := by
      ext w; simp [mem_nbrs]
    rw [heq]; exact h
  have hsub := card_nbrs_union_add_inter_le G A B
  have hAB := Finset.card_union_add_card_inter A B
  have hNA := hA.2.2
  have hNB := hB.2.2
  exact ⟨⟨hinter, hinter_le, by omega⟩, ⟨hunion_ne, hunion, by omega⟩⟩

/-- A tight set S ⊆ U that blocks removal of edge (u₀, w₀): u₀ ∈ S is the unique neighbor of w₀ in S. -/
def IsBlockingTightSet {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) (S : Finset U) : Prop :=
  IsTightSet G S ∧ u₀ ∈ S ∧ ∀ u ∈ S, u ≠ u₀ → ¬ G.adj u w₀

/-- **Exact characterization of removable edges in a brace:**
In a brace G, an edge (u₀, w₀) is removable iff no tight set S ⊆ U blocks it. -/
theorem isRemovableEdge_iff_no_blocking_tightSet {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hbr : G.IsBrace)
    {u₀ : U} {w₀ : W} (hadj : G.adj u₀ w₀) :
    IsRemovableEdge G u₀ w₀ ↔ ∀ S : Finset U, ¬ IsBlockingTightSet G u₀ w₀ S := by
  have hnbrs_del_sub : ∀ S : Finset U, nbrs (deleteEdge G u₀ w₀) S ⊆ nbrs G S := by
    intro S w hw
    rcases mem_nbrs.mp hw with ⟨u, huS, h1, _⟩
    exact mem_nbrs.mpr ⟨u, huS, h1⟩
  have hnbrs_del_erase : ∀ S : Finset U,
      (u₀ ∈ S ∧ ∀ u ∈ S, u ≠ u₀ → ¬ G.adj u w₀) →
      nbrs (deleteEdge G u₀ w₀) S = (nbrs G S).erase w₀ := by
    intro S ⟨hu₀S, huniq⟩
    ext w
    simp only [mem_nbrs, Finset.mem_erase, deleteEdge]
    constructor
    · rintro ⟨u, huS, hadj', hne⟩
      refine ⟨?_, u, huS, hadj'⟩
      intro hw0; subst hw0
      by_cases hu : u = u₀
      · exact hne ⟨hu, rfl⟩
      · exact huniq u huS hu hadj'
    · rintro ⟨hwne, u, huS, hadj'⟩
      exact ⟨u, huS, hadj', fun ⟨_, hw0⟩ ↦ hwne hw0⟩
  have hnbrs_del_eq : ∀ S : Finset U,
      ¬ (u₀ ∈ S ∧ ∀ u ∈ S, u ≠ u₀ → ¬ G.adj u w₀) →
      nbrs (deleteEdge G u₀ w₀) S = nbrs G S := by
    intro S hnot
    ext w
    simp only [mem_nbrs, deleteEdge]
    constructor
    · rintro ⟨u, huS, hadj', _⟩; exact ⟨u, huS, hadj'⟩
    · rintro ⟨u, huS, hadj'⟩
      by_cases hpair : u = u₀ ∧ w = w₀
      · rcases hpair with ⟨hu_eq, hw_eq⟩
        subst u; subst w
        have hex : ∃ v ∈ S, v ≠ u₀ ∧ G.adj v w₀ := by
          by_contra hno
          push_neg at hno
          exact hnot ⟨huS, fun v hv hne ↦ hno v hv hne⟩
        rcases hex with ⟨v, hvS, hvne, hvadj⟩
        exact ⟨v, hvS, hvadj, fun ⟨h, _⟩ ↦ hvne h⟩
      · exact ⟨u, huS, hadj', hpair⟩
  constructor
  · intro hrem S ⟨hStight, hu₀S, huniq⟩
    have hdel_br := hrem.2.2 S hStight.1 hStight.2.1
    have hdel_card : (nbrs (deleteEdge G u₀ w₀) S).card = S.card + 1 := by
      rw [hnbrs_del_erase S ⟨hu₀S, huniq⟩]
      have hw0_mem : w₀ ∈ nbrs G S := mem_nbrs.mpr ⟨u₀, hu₀S, hadj⟩
      rw [Finset.card_erase_of_mem hw0_mem, hStight.2.2]
      omega
    have heq : nbrs (deleteEdge G u₀ w₀) S =
        Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, (deleteEdge G u₀ w₀).adj u w) := by
      ext w; simp [mem_nbrs]
    rw [heq] at hdel_card
    omega
  · intro hnoblock
    refine ⟨hadj, hbr.1, fun S hSne hSle ↦ ?_⟩
    have heqD : nbrs (deleteEdge G u₀ w₀) S =
        Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, (deleteEdge G u₀ w₀).adj u w) := by
      ext w; simp [mem_nbrs]
    rw [← heqD]
    have hG := hbr.2 S hSne hSle
    have heqG : nbrs G S = Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w) := by
      ext w; simp [mem_nbrs]
    have hG' : S.card + 2 ≤ (nbrs G S).card := by rw [heqG]; exact hG
    by_cases hcase : u₀ ∈ S ∧ ∀ u ∈ S, u ≠ u₀ → ¬ G.adj u w₀
    · rw [hnbrs_del_erase S hcase]
      have hw0_mem : w₀ ∈ nbrs G S := mem_nbrs.mpr ⟨u₀, hcase.1, hadj⟩
      rw [Finset.card_erase_of_mem hw0_mem]
      have hne : (nbrs G S).card ≠ S.card + 2 := fun heq ↦
        hnoblock S ⟨⟨hSne, hSle, heq⟩, hcase.1, hcase.2⟩
      omega
    · rw [hnbrs_del_eq S hcase]
      exact hG'

/-- Corollary: an edge of a brace is non-removable iff some tight set blocks it. -/
theorem not_isRemovableEdge_iff_exists_blocking_tightSet {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hbr : G.IsBrace)
    {u₀ : U} {w₀ : W} (hadj : G.adj u₀ w₀) :
    ¬ IsRemovableEdge G u₀ w₀ ↔ ∃ S : Finset U, IsBlockingTightSet G u₀ w₀ S := by
  rw [isRemovableEdge_iff_no_blocking_tightSet hbr hadj]
  push_neg
  rfl

/-! ### 6. Bicontraction of a degree-2 vertex, braceMeasure drop, and Pfaffian inheritance
(HasDegTwoW, HasDegTwoU, bicontractW, bicontractU are defined in D1.) -/

/-- Bicontracting at w₀ strictly decreases braceMeasure (|U| drops by 1 and |E| does not increase). -/
theorem braceMeasure_bicontractW_lt {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (w₀ : W) {u₁ u₂ : U} (hne : u₁ ≠ u₂) :
    braceMeasure (bicontractW G w₀ u₁ u₂) < braceMeasure G := by
  letI := G.decAdj
  have hUcard : Fintype.card {u : U // u ≠ u₂} + 1 = Fintype.card U := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u₂⟩
    omega
  -- Map each edge of bicontractW injectively into edgeFinset G
  let φ : {u : U // u ≠ u₂} × {w : W // w ≠ w₀} → U × W := fun e ↦
    if e.1.val = u₁ then
      if G.adj u₁ e.2.val then (u₁, e.2.val) else (u₂, e.2.val)
    else (e.1.val, e.2.val)
  have hφ_mem : ∀ e ∈ edgeFinset (bicontractW G w₀ u₁ u₂), φ e ∈ edgeFinset G := by
    intro ⟨u, w⟩ he
    have hadj : (bicontractW G w₀ u₁ u₂).adj u w := mem_edgeFinset.mp he
    rw [mem_edgeFinset]
    dsimp only [φ]
    by_cases hu : u.val = u₁
    · simp only [if_pos hu]
      have hadj' : G.adj u₁ w.val ∨ G.adj u₂ w.val := by
        simpa [bicontractW, hu] using hadj
      by_cases h1 : G.adj u₁ w.val
      · simp only [if_pos h1]; exact h1
      · simp only [if_neg h1]; exact hadj'.resolve_left h1
    · simp only [if_neg hu]
      simpa [bicontractW, hu] using hadj
  have hφ_inj : Function.Injective φ := by
    intro ⟨u, w⟩ ⟨u', w'⟩ heq
    have hw : w = w' := by
      apply Subtype.ext
      have h2 := congrArg Prod.snd heq
      dsimp only [φ] at h2
      split_ifs at h2 <;> exact h2
    subst hw
    have h1 := congrArg Prod.fst heq
    dsimp only [φ] at h1
    by_cases hu : u.val = u₁ <;> by_cases hu' : u'.val = u₁
    · exact Prod.ext (Subtype.ext (hu.trans hu'.symm)) rfl
    · simp only [if_pos hu, if_neg hu'] at h1
      by_cases h1a : G.adj u₁ w.val
      · simp only [if_pos h1a] at h1; exact (hu' h1.symm).elim
      · simp only [if_neg h1a] at h1; exact (u'.prop h1.symm).elim
    · simp only [if_neg hu, if_pos hu'] at h1
      by_cases h1a : G.adj u₁ w.val
      · simp only [if_pos h1a] at h1; exact (hu h1).elim
      · simp only [if_neg h1a] at h1; exact (u.prop h1).elim
    · simp only [if_neg hu, if_neg hu'] at h1
      exact Prod.ext (Subtype.ext h1) rfl
  have hEcard : (edgeFinset (bicontractW G w₀ u₁ u₂)).card ≤ (edgeFinset G).card := by
    have hsub : (edgeFinset (bicontractW G w₀ u₁ u₂)).image φ ⊆ edgeFinset G := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      exact hφ_mem e he
    rw [← Finset.card_image_of_injective _ hφ_inj]
    exact Finset.card_le_card hsub
  dsimp only [braceMeasure]
  omega

/-- Helper: a conformal cycle in a bipartite graph yields a perfect matching. -/
private lemma hasPerfectMatching_of_conformalCycle_d3 {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {k : ℕ} {fU : Fin k ↪ U} {fW : Fin k ↪ W}
    (hconf : IsConformalCycle G fU fW) : G.HasPerfectMatching := by
  classical
  rcases hconf with ⟨hadj1, _, ⟨M_rest, hM_rest⟩⟩
  let idxU : {u : U // u ∈ Set.range fU} → Fin k := fun u ↦ Classical.choose u.prop
  have hidxU : ∀ u, fU (idxU u) = u.val := fun u ↦ Classical.choose_spec u.prop
  let idxW : {w : W // w ∈ Set.range fW} → Fin k := fun w ↦ Classical.choose w.prop
  have hidxW : ∀ w, fW (idxW w) = w.val := fun w ↦ Classical.choose_spec w.prop
  refine ⟨{
    toFun := fun u ↦ if hu : u ∈ Set.range fU then fW (idxU ⟨u, hu⟩) else (M_rest ⟨u, hu⟩).val
    invFun := fun w ↦ if hw : w ∈ Set.range fW then fU (idxW ⟨w, hw⟩) else (M_rest.symm ⟨w, hw⟩).val
    left_inv := fun u ↦ by
      dsimp only
      by_cases hu : u ∈ Set.range fU
      · simp only [dif_pos hu]
        have hw : fW (idxU ⟨u, hu⟩) ∈ Set.range fW := ⟨idxU ⟨u, hu⟩, rfl⟩
        simp only [dif_pos hw]
        have h1 : idxW ⟨fW (idxU ⟨u, hu⟩), hw⟩ = idxU ⟨u, hu⟩ := fW.injective (hidxW _)
        rw [h1, hidxU]
      · simp only [dif_neg hu, dif_neg (M_rest ⟨u, hu⟩).prop]
        exact congrArg Subtype.val (M_rest.symm_apply_apply ⟨u, hu⟩)
    right_inv := fun w ↦ by
      dsimp only
      by_cases hw : w ∈ Set.range fW
      · simp only [dif_pos hw]
        have hu : fU (idxW ⟨w, hw⟩) ∈ Set.range fU := ⟨idxW ⟨w, hw⟩, rfl⟩
        simp only [dif_pos hu]
        have h1 : idxU ⟨fU (idxW ⟨w, hw⟩), hu⟩ = idxW ⟨w, hw⟩ := fU.injective (hidxU _)
        rw [h1, hidxW]
      · simp only [dif_neg hw, dif_neg (M_rest.symm ⟨w, hw⟩).prop]
        exact congrArg Subtype.val (M_rest.apply_symm_apply ⟨w, hw⟩)
  }, fun u ↦ by
    dsimp only [Equiv.coe_fn_mk]
    by_cases hu : u ∈ Set.range fU
    · simp only [dif_pos hu]
      have := hadj1 (idxU ⟨u, hu⟩)
      rwa [hidxU] at this
    · simp only [dif_neg hu]
      exact hM_rest ⟨u, hu⟩⟩

/-- Helper: digraph Pfaffian signing under single-vertex path contraction (Option U -> U). -/
private lemma hasPfaffianSigning_of_option_subdivide_d3 {U : Type*} [DecidableEq U]
    {D_H : U → U → Prop} {D_G : Option U → Option U → Prop}
    (P : U → U → Prop) [DecidableRel P]
    (hsub : ∀ u v, D_H u v → P u v → D_G (some u) none ∧ D_G none (some v))
    (hkeep : ∀ u v, D_H u v → ¬ P u v → D_G (some u) (some v))
    (huniq : ∀ {k : ℕ} (_ : 2 ≤ k) (f : Fin k ↪ U) (i j : Fin k),
      P (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) →
      P (f j) (f ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) → i = j)
    (hpf : HasPfaffianSigning D_G) :
    HasPfaffianSigning D_H := by
  rcases hpf with ⟨s, hs⟩
  let sH : U → U → Bool := fun u v ↦
    if P u v then !(xor (s (some u) none) (s none (some v))) else s (some u) (some v)
  refine ⟨sH, fun k hk f hf ↦ ?_⟩
  by_cases hex : ∃ i₀ : Fin k, P (f i₀) (f ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
  · rcases hex with ⟨i₀, hi₀⟩
    let rot : Fin k ≃ Fin k :=
      { toFun := fun i ↦ ⟨(i.val + i₀.val) % k, Nat.mod_lt _ (by omega)⟩
        invFun := fun i ↦ ⟨(i.val + (k - i₀.val)) % k, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i ↦ by
          ext; dsimp only
          have : ((i.val + i₀.val) % k + (k - i₀.val)) % k = (i.val + k) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i ↦ by
          ext; dsimp only
          have : ((i.val + (k - i₀.val)) % k + i₀.val) % k = (i.val + k) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
    have hrot_succ : ∀ i : Fin k, rot ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
        ⟨((rot i).val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro i; ext; dsimp only [rot, Equiv.coe_fn_mk]
      have h1 : ((i.val + 1) % k + i₀.val) % k = (i.val + 1 + i₀.val) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : ((i.val + i₀.val) % k + 1) % k = (i.val + i₀.val + 1) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2]; congr 1; omega
    let r : Fin k ↪ U := rot.toEmbedding.trans f
    have hrD : ∀ i : Fin k, D_H (r i) (r ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i; simpa [r, hrot_succ i] using hf (rot i)
    have hrP0 : P (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) := by
      have h0 : rot ⟨0, by omega⟩ = i₀ := by ext; simp [rot, Nat.mod_eq_of_lt i₀.isLt]
      have h1 : rot ⟨1, by omega⟩ = ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp [rot]; congr 1; omega
      simpa [r, h0, h1] using hi₀
    have hrPn : ∀ i : Fin k, i.val ≠ 0 → ¬ P (r i) (r ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i hi hP
      have hrot_eq : rot i = i₀ := huniq hk f (rot i) i₀ (by simpa [r, hrot_succ i] using hP) hi₀
      have h0 : rot ⟨0, by omega⟩ = i₀ := by ext; simp [rot, Nat.mod_eq_of_lt i₀.isLt]
      exact hi (congrArg Fin.val (rot.injective (hrot_eq.trans h0.symm)))
    let g : Fin (k + 1) ↪ Option U :=
      ⟨fun j ↦ if hj0 : j.val = 0 then some (r ⟨0, by omega⟩)
               else if hj1 : j.val = 1 then none
               else some (r ⟨j.val - 1, by omega⟩), by
        intro a b hab
        by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
          by_cases hb0 : b.val = 0 <;> by_cases hb1 : b.val = 1 <;>
          simp only [ha0, ha1, hb0, hb1, dite_true, dite_false] at hab
        all_goals first
          | exact Fin.ext (by omega)
          | exact absurd hab (by intro h; cases h)
          | (have h := congrArg Fin.val (r.injective (Option.some.inj hab)); dsimp only at h; exact Fin.ext (by omega))⟩
    have hg_app : ∀ j : Fin (k + 1), g j =
        if hj0 : j.val = 0 then some (r ⟨0, by omega⟩)
        else if hj1 : j.val = 1 then none
        else some (r ⟨j.val - 1, by omega⟩) := fun _ ↦ rfl
    have hgD : ∀ j : Fin (k + 1),
        D_G (g j) (g ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) := by
      intro j
      have hD0 := hsub _ _ (by simpa [Nat.mod_eq_of_lt (by omega : 1 < k)] using hrD ⟨0, by omega⟩) hrP0
      by_cases hj0 : j.val = 0
      · have h1m : (j.val + 1) % (k + 1) = 1 := by rw [hj0]; exact Nat.mod_eq_of_lt (by omega)
        have h1ne0 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 0 := by dsimp only; omega
        have h1eq1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val = 1 := h1m
        simp only [hg_app, dif_pos hj0, dif_neg h1ne0, dif_pos h1eq1]
        exact hD0.1
      · by_cases hj1 : j.val = 1
        · have h2m : (j.val + 1) % (k + 1) = 2 := by rw [hj1]; exact Nat.mod_eq_of_lt (by omega)
          have h2ne0 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 0 := by dsimp only; omega
          have h2ne1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 1 := by dsimp only; omega
          simp only [hg_app, dif_neg hj0, dif_pos hj1, dif_neg h2ne0, dif_neg h2ne1]
          have hidx : (⟨(j.val + 1) % (k + 1) - 1, by omega⟩ : Fin k) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          exact hD0.2
        · by_cases hjlast : j.val = k
          · have h0m : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val = 0 := by
              dsimp only; rw [hjlast, Nat.mod_self]
            have hkm : ((k - 1) + 1) % k = 0 := by
              have : k - 1 + 1 = k := by omega
              rw [this, Nat.mod_self]
            simp only [hg_app, dif_neg hj0, dif_neg hj1, dif_pos h0m]
            have hD := hrD ⟨k - 1, by omega⟩
            have hP := hrPn ⟨k - 1, by omega⟩ (by dsimp only; omega)
            have hkeep0 := hkeep _ _ hD hP
            simp only [hkm] at hkeep0
            have hidx : (⟨j.val - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx]
            exact hkeep0
          · have hjlt : j.val < k + 1 := j.isLt
            have hm : (j.val + 1) % (k + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hne0 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 0 := by dsimp only; omega
            have hne1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 1 := by dsimp only; omega
            have hmk : ((j.val - 1) + 1) % k = j.val := by
              have : j.val - 1 + 1 = j.val := by omega
              rw [this, Nat.mod_eq_of_lt (by omega : j.val < k)]
            simp only [hg_app, dif_neg hj0, dif_neg hj1, dif_neg hne0, dif_neg hne1]
            have hD := hrD ⟨j.val - 1, by omega⟩
            have hP := hrPn ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
            have hkeep0 := hkeep _ _ hD hP
            simp only [hmk] at hkeep0
            have hidx : (⟨(j.val + 1) % (k + 1) - 1, by omega⟩ : Fin k) = ⟨j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx]
            exact hkeep0
    have hGcyc := hs (k + 1) (by omega) g hgD
    have hrot_sum : cycleSignSum sH (by omega) f = cycleSignSum sH (by omega) r := by
      dsimp only [cycleSignSum]
      rw [← Equiv.sum_comp rot]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp [r, hrot_succ i]
    rw [hrot_sum]
    have hsum_r : cycleSignSum sH (by omega) r =
        (if sH (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) then 1 else 0) +
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
          if s (some (r i)) (some (r ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) then 1 else 0 := by
      dsimp only [cycleSignSum]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
      congr 1
      · simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
      · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
        have hi0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [sH, hrPn i hi0]
    have hsum_g : cycleSignSum s (by omega) g =
        (if s (some (r ⟨0, by omega⟩)) none then 1 else 0) +
        (if s none (some (r ⟨1, by omega⟩)) then 1 else 0) +
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
          if s (some (r i)) (some (r ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) then 1 else 0 := by
      dsimp only [cycleSignSum]
      let z0 : Fin (k + 1) := ⟨0, by omega⟩
      let z1 : Fin (k + 1) := ⟨1, by omega⟩
      have hz10 : z1 ≠ z0 := by intro h; have hv := congrArg Fin.val h; dsimp only [z0, z1] at hv; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
      rw [← Finset.add_sum_erase (Finset.univ.erase z0) _ (Finset.mem_erase.mpr ⟨hz10, Finset.mem_univ z1⟩)]
      have h0 : g z0 = some (r ⟨0, by omega⟩) ∧
          g ⟨(z0.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ = none := by
        have h1m : (0 + 1) % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        simp [g, z0, h1m]
      have h1 : g z1 = none ∧
          g ⟨(z1.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ = some (r ⟨1, by omega⟩) := by
        have h2m : (1 + 1) % (k + 1) = 2 := Nat.mod_eq_of_lt (by omega)
        simp [g, z1, h2m]
      rw [h0.1, h0.2, h1.1, h1.2, ← add_assoc]
      congr 1
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        have hj1 := Finset.mem_erase.mp hj
        have hj0 := Finset.mem_erase.mp hj1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        have hne0 : j.val ≠ 0 := fun h ↦ hj0.1 (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h ↦ hj1.1 (Fin.ext h)
        omega
      · intro a ha b hb hab
        have ha1 := Finset.mem_erase.mp ha; have ha0 := Finset.mem_erase.mp ha1.2
        have hb1 := Finset.mem_erase.mp hb; have hb0 := Finset.mem_erase.mp hb1.2
        have ha_ne0 : a.val ≠ 0 := fun h ↦ ha0.1 (Fin.ext h)
        have hb_ne0 : b.val ≠ 0 := fun h ↦ hb0.1 (Fin.ext h)
        have hv := congrArg Fin.val hab
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro i hi
        have hi0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hilt : i.val < k := i.isLt
        refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hi0 (by have hv := congrArg Fin.val h; dsimp only [z1] at hv; omega),
          Finset.mem_erase.mpr ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only [z0] at hv; omega, Finset.mem_univ _⟩⟩
      · intro j hj
        have hj1 := Finset.mem_erase.mp hj; have hj0 := Finset.mem_erase.mp hj1.2
        have hne0 : j.val ≠ 0 := fun h ↦ hj0.1 (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h ↦ hj1.1 (Fin.ext h)
        have hjlt : j.val < k + 1 := j.isLt
        have hgj : g j = some (r ⟨j.val - 1, by omega⟩) := by
          simp only [hg_app, dif_neg hne0, dif_neg hne1]
        have hgnext : g ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ =
            some (r ⟨((j.val - 1) + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
          by_cases hjlast : j.val = k
          · have h0m : (j.val + 1) % (k + 1) = 0 := by rw [hjlast, Nat.mod_self]
            have hkm : ((j.val - 1) + 1) % k = 0 := by
              have : j.val - 1 + 1 = k := by omega
              rw [this, Nat.mod_self]
            have h0v : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val = 0 := h0m
            simp only [hg_app, dif_pos h0v]
            congr 2; ext; exact hkm.symm
          · have hm : (j.val + 1) % (k + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hmk : ((j.val - 1) + 1) % k = j.val := by
              have : j.val - 1 + 1 = j.val := by omega
              rw [this, Nat.mod_eq_of_lt (by omega : j.val < k)]
            have hmv0 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 0 := by dsimp only; omega
            have hmv1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 1 := by dsimp only; omega
            simp only [hg_app, dif_neg hmv0, dif_neg hmv1]
            congr 2; ext; dsimp only; omega
        rw [hgj, hgnext]
    have hsH0 : (if sH (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) then 1 else 0) % 2 =
        ((if s (some (r ⟨0, by omega⟩)) none then 1 else 0) +
         (if s none (some (r ⟨1, by omega⟩)) then 1 else 0) + 1) % 2 := by
      simp only [sH, hrP0, ite_true]
      cases s (some (r ⟨0, by omega⟩)) none <;> cases s none (some (r ⟨1, by omega⟩)) <;> rfl
    rw [hsum_r]; rw [hsum_g] at hGcyc
    omega
  · push_neg at hex
    let g : Fin k ↪ Option U := f.trans ⟨Option.some, Option.some_injective U⟩
    have hg : ∀ i : Fin k, D_G (g i) (g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :=
      fun i ↦ hkeep _ _ (hf i) (hex i)
    have hsum : cycleSignSum sH (by omega) f = cycleSignSum s (by omega) g := by
      dsimp only [cycleSignSum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp [sH, hex i, g]
    rw [hsum]
    exact hs k hk g hg

/-- **Pfaffian inheritance under bicontraction at w₀ ∈ W:**
If G has a bipartite Pfaffian signing and w₀ is adjacent to distinct u₁ ≠ u₂, then
bicontractW G w₀ u₁ u₂ also admits a bipartite Pfaffian signing. -/
theorem hasBipartitePfaffianSigning_of_bicontractW {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {w₀ : W} {u₁ u₂ : U}
    (hne : u₁ ≠ u₂) (h1 : G.adj u₁ w₀) (h2 : G.adj u₂ w₀)
    (hpf : HasBipartitePfaffianSigning G) :
    HasBipartitePfaffianSigning (bicontractW G w₀ u₁ u₂) := by
  letI := G.decAdj
  let H := bicontractW G w₀ u₁ u₂
  by_cases hM : H.HasPerfectMatching
  · rcases hM with ⟨M_H, hM_H⟩
    rw [hasBipartitePfaffianSigning_iff_hasPfaffianSigning H M_H hM_H]
    -- Either G.adj u₁ (M_H ⟨u₁, hne⟩).val or G.adj u₂ (M_H ⟨u₁, hne⟩).val
    have hM1_or : G.adj u₁ (M_H ⟨u₁, hne⟩).val ∨ G.adj u₂ (M_H ⟨u₁, hne⟩).val := by
      have := hM_H ⟨u₁, hne⟩
      simpa [H, bicontractW] using this
    -- Transfer G's Pfaffian signing along an Option {u // u ≠ u₂} ≃ U bijection
    let run : ∀ (eU : Option {u : U // u ≠ u₂} ≃ U) (M_G : U ≃ W),
        (∀ u, G.adj u (M_G u)) →
        M_G (eU none) = w₀ →
        (∀ u : {u : U // u ≠ u₂}, M_G (eU (some u)) = (M_H u).val) →
        G.adj (eU (some ⟨u₁, hne⟩)) w₀ →
        (∀ u : {u : U // u ≠ u₂}, ∀ w : {w : W // w ≠ w₀},
          H.adj u w ↔ if u.val = u₁ then G.adj (eU (some ⟨u₁, hne⟩)) w.val ∨ G.adj (eU none) w.val
                      else G.adj (eU (some u)) w.val) →
        HasPfaffianSigning (H.digraph M_H) := by
      intro eU M_G hM_G hMG_none hMG_some hG_u1w0 hHadj
      have hpfG : HasPfaffianSigning (G.digraph M_G) :=
        hasPfaffianSigning_of_hasBipartitePfaffianSigning hpf M_G hM_G
      -- Pull back G.digraph M_G to Option {u // u ≠ u₂}
      let D_G : Option {u : U // u ≠ u₂} → Option {u : U // u ≠ u₂} → Prop :=
        fun x y ↦ G.digraph M_G (eU x) (eU y)
      have hpfD : HasPfaffianSigning D_G := by
        rcases hpfG with ⟨s, hs⟩
        refine ⟨fun x y ↦ s (eU x) (eU y), fun k hk f hf ↦ ?_⟩
        exact hs k hk (f.trans eU.toEmbedding) hf
      refine hasPfaffianSigning_of_option_subdivide_d3
        (fun a b ↦ b.val = u₁ ∧ ¬ G.adj (eU (some ⟨u₁, hne⟩)) (M_H a).val) ?_ ?_ ?_ hpfD
      · intro a b hD ⟨hb1, hnot⟩
        have hb_eq : b = ⟨u₁, hne⟩ := Subtype.ext hb1
        subst hb_eq
        have hor : G.adj (eU (some ⟨u₁, hne⟩)) (M_H a).val ∨ G.adj (eU none) (M_H a).val := by
          have := (hHadj ⟨u₁, hne⟩ (M_H a)).mp hD.2
          simpa using this
        have hnone_adj : G.adj (eU none) (M_H a).val := hor.resolve_left hnot
        refine ⟨⟨fun h ↦ Option.some_ne_none a (eU.injective h), ?_⟩,
                ⟨fun h ↦ (Option.some_ne_none ⟨u₁, hne⟩).symm (eU.injective h), ?_⟩⟩
        · rw [hMG_some a]; exact hnone_adj
        · rw [hMG_none]; exact hG_u1w0
      · intro a b hD hP
        refine ⟨fun h ↦ hD.1 (Option.some.inj (eU.injective h)), ?_⟩
        rw [hMG_some a]
        have h1' := (hHadj b (M_H a)).mp hD.2
        by_cases hb1 : b.val = u₁
        · have hb_eq : b = ⟨u₁, hne⟩ := Subtype.ext hb1
          subst hb_eq
          by_contra hnot
          exact hP ⟨rfl, hnot⟩
        · simpa [hb1] using h1'
      · intro k hk f i j hi hj
        have hfi : f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
            f ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Subtype.ext (hi.1.trans hj.1.symm)
        have hv := congrArg Fin.val (f.injective hfi)
        dsimp only at hv
        have hi_lt := i.isLt; have hj_lt := j.isLt
        by_cases hi' : i.val + 1 = k <;> by_cases hj' : j.val + 1 = k
        · exact Fin.ext (by omega)
        · rw [hi', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [hj', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    by_cases h1M : G.adj u₁ (M_H ⟨u₁, hne⟩).val
    · let eU : Option {u : U // u ≠ u₂} ≃ U :=
        { toFun := fun x ↦ match x with | none => u₂ | some u => u.val
          invFun := fun u ↦ if hu : u = u₂ then none else some ⟨u, hu⟩
          left_inv := fun x ↦ by cases x with | none => simp | some u => simp [u.prop]
          right_inv := fun u ↦ by by_cases hu : u = u₂ <;> simp [hu] }
      let M_G : U ≃ W :=
        { toFun := fun u ↦ if hu : u = u₂ then w₀ else (M_H ⟨u, hu⟩).val
          invFun := fun w ↦ if hw : w = w₀ then u₂ else (M_H.symm ⟨w, hw⟩).val
          left_inv := fun u ↦ by
            by_cases hu : u = u₂
            · simp [hu]
            · simp [hu, (M_H ⟨u, hu⟩).prop]
          right_inv := fun w ↦ by
            by_cases hw : w = w₀
            · simp [hw]
            · simp [hw, (M_H.symm ⟨w, hw⟩).prop] }
      refine run eU M_G (fun u ↦ ?_) (by simp [eU, M_G]) (fun u ↦ by simp [eU, M_G, u.prop])
        (by simpa [eU] using h1) (fun u w ↦ by simp [H, bicontractW, eU])
      dsimp only [M_G, Equiv.coe_fn_mk]
      by_cases hu : u = u₂
      · simp only [dif_pos hu]; rw [hu]; exact h2
      · simp only [dif_neg hu]
        by_cases hu1 : u = u₁
        · subst hu1; exact h1M
        · have := hM_H ⟨u, hu⟩; simpa [H, bicontractW, hu1] using this
    · have h2M : G.adj u₂ (M_H ⟨u₁, hne⟩).val := hM1_or.resolve_left h1M
      let eU : Option {u : U // u ≠ u₂} ≃ U :=
        { toFun := fun x ↦ match x with
            | none => u₁
            | some u => if u.val = u₁ then u₂ else u.val
          invFun := fun u ↦
            if hu : u = u₁ then none
            else if hu2 : u = u₂ then some ⟨u₁, hne⟩
            else some ⟨u, hu2⟩
          left_inv := fun x ↦ by
            cases x with
            | none => simp
            | some u =>
              by_cases hu1 : u.val = u₁
              · have hu' : u = ⟨u₁, hne⟩ := Subtype.ext hu1
                subst hu'; simp [hne.symm]
              · simp [hu1, u.prop]
          right_inv := fun u ↦ by
            by_cases hu1 : u = u₁
            · simp [hu1]
            · by_cases hu2 : u = u₂
              · subst hu2; simp [hu1]
              · simp [hu1, hu2] }
      let M_G : U ≃ W :=
        { toFun := fun u ↦
            if hu : u = u₁ then w₀
            else if hu2 : u = u₂ then (M_H ⟨u₁, hne⟩).val
            else (M_H ⟨u, hu2⟩).val
          invFun := fun w ↦
            if hw : w = w₀ then u₁
            else if hws : w = (M_H ⟨u₁, hne⟩).val then u₂
            else (M_H.symm ⟨w, hw⟩).val
          left_inv := fun u ↦ by
            by_cases hu1 : u = u₁
            · simp [hu1]
            · by_cases hu2 : u = u₂
              · subst hu2; simp [hu1, (M_H ⟨u₁, hne⟩).prop]
              · have hne_ws : (M_H ⟨u, hu2⟩).val ≠ (M_H ⟨u₁, hne⟩).val := fun h ↦
                  hu1 (congrArg Subtype.val (M_H.injective (Subtype.ext h)))
                simp [hu1, hu2, (M_H ⟨u, hu2⟩).prop, hne_ws]
          right_inv := fun w ↦ by
            by_cases hw : w = w₀
            · simp [hw]
            · by_cases hws : w = (M_H ⟨u₁, hne⟩).val
              · subst hws; simp [hw, hne.symm]
              · have hne_u1 : (M_H.symm ⟨w, hw⟩).val ≠ u₁ := fun h ↦ by
                  have hsub : M_H.symm ⟨w, hw⟩ = ⟨u₁, hne⟩ := Subtype.ext h
                  have := congrArg M_H hsub
                  rw [M_H.apply_symm_apply] at this
                  exact hws (congrArg Subtype.val this)
                simp [hw, hws, hne_u1, (M_H.symm ⟨w, hw⟩).prop] }
      refine run eU M_G (fun u ↦ ?_) (by simp [eU, M_G]) (fun u ↦ ?_)
        (by simpa [eU] using h2) (fun u w ↦ ?_)
      · dsimp only [M_G, Equiv.coe_fn_mk]
        by_cases hu1 : u = u₁
        · simp only [dif_pos hu1]; rw [hu1]; exact h1
        · by_cases hu2 : u = u₂
          · simp only [dif_neg hu1, dif_pos hu2]; rw [hu2]; exact h2M
          · simp only [dif_neg hu1, dif_neg hu2]
            have := hM_H ⟨u, hu2⟩; simpa [H, bicontractW, hu1] using this
      · dsimp only [eU, M_G, Equiv.coe_fn_mk]
        by_cases hu1 : u.val = u₁
        · have hu' : u = ⟨u₁, hne⟩ := Subtype.ext hu1
          subst hu'; simp [hne.symm]
        · simp [hu1, u.prop]
      · dsimp only [eU, Equiv.coe_fn_mk]
        by_cases hu1 : u.val = u₁
        · simp [H, bicontractW, hu1, or_comm]
        · simp [H, bicontractW, hu1]
  · exact ⟨fun _ _ ↦ false, fun k hk fU fW hconf ↦
      (hM (hasPerfectMatching_of_conformalCycle_d3 hconf)).elim⟩

private lemma hasBipartitePfaffianSigning_dual_mp {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {H : BipGraph A B} :
    HasBipartitePfaffianSigning H → HasBipartitePfaffianSigning H.dual := by
  rintro ⟨σ, hσ⟩
  refine ⟨fun w u ↦ σ u w, fun k hk fW fU hconf ↦ ?_⟩
  -- Reverse the cycle order so (fU', fW') is a conformal cycle of H with the exact same edges!
  let rev : Fin k ≃ Fin k :=
    { toFun := fun i ↦ ⟨k - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨k - 1 - i.val, by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  let gU : Fin k ↪ A := rev.toEmbedding.trans fU
  let gW : Fin k ↪ B := rev.toEmbedding.trans fW
  have hrev_succ : ∀ i : Fin k,
      rev ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
      ⟨((rev i).val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro i; ext; dsimp only [rev, Equiv.coe_fn_mk]
    by_cases hlast : i.val + 1 = k
    · rw [hlast, Nat.mod_self]
      have h0 : k - 1 - i.val = 0 := by omega
      rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      have h1 : k - 1 - i.val + (k - 1) = (k - 1 - (i.val + 1)) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hrangeU : Set.range gU = Set.range fU := by
    ext a; simp only [gU, Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨rev i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨rev.symm i, by simpa using hi⟩⟩
  have hrangeW : Set.range gW = Set.range fW := by
    ext b; simp only [gW, Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨rev i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨rev.symm i, by simpa using hi⟩⟩
  have hconfH : IsConformalCycle H gU gW := by
    refine ⟨fun i ↦ hconf.1 (rev i), fun i ↦ ?_, ?_⟩
    · have h2 := hconf.2.1 (rev ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      have hback : (⟨((rev ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val + 1) % k,
          Nat.mod_lt _ (by omega)⟩ : Fin k) = rev i := by
        rw [hrev_succ i]; ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : (rev i).val + (k - 1) + 1 = (rev i).val + k := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (rev i).isLt]
      simpa [gU, gW, hback, BipGraph.dual] using h2
    · rcases hconf.2.2 with ⟨M, hM⟩
      refine ⟨{
        toFun := fun u ↦
          ⟨(M.symm ⟨u.val, hrangeU ▸ u.prop⟩).val, hrangeW.symm ▸ (M.symm ⟨u.val, hrangeU ▸ u.prop⟩).prop⟩
        invFun := fun w ↦
          ⟨(M ⟨w.val, hrangeW ▸ w.prop⟩).val, hrangeU.symm ▸ (M ⟨w.val, hrangeW ▸ w.prop⟩).prop⟩
        left_inv := fun u ↦ Subtype.ext (by
          dsimp only
          exact congrArg Subtype.val (M.apply_symm_apply ⟨u.val, hrangeU ▸ u.prop⟩))
        right_inv := fun w ↦ Subtype.ext (by
          dsimp only
          exact congrArg Subtype.val (M.symm_apply_apply ⟨w.val, hrangeW ▸ w.prop⟩))
      }, fun u ↦ by
        have := hM (M.symm ⟨u.val, hrangeU ▸ u.prop⟩)
        simpa [BipGraph.dual] using this⟩
  have hsum_eq : bipCycleSignSum (fun w u ↦ σ u w) (by omega) fW fU =
      bipCycleSignSum σ (by omega) gU gW := by
    dsimp only [bipCycleSignSum]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · rw [← Equiv.sum_comp rev]; rfl
    · let shift : Fin k ≃ Fin k :=
        { toFun := fun i ↦ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
          invFun := fun i ↦ ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i ↦ finPred_finSucc (by omega) i
          right_inv := fun i ↦ finSucc_finPred (by omega) i }
      rw [← Equiv.sum_comp (shift.trans rev) (fun j ↦
        if σ (fU j) (fW ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) then 1 else 0)]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      have hback : (⟨((rev (shift i)).val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = rev i := by
        change (⟨((rev ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val + 1) % k,
          Nat.mod_lt _ (by omega)⟩ : Fin k) = rev i
        rw [hrev_succ i]; ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : (rev i).val + (k - 1) + 1 = (rev i).val + k := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (rev i).isLt]
      change (if σ (fU (rev (shift i))) (fW ⟨((rev (shift i)).val + 1) % k, _⟩) then 1 else 0) =
        (if σ (gU ⟨(i.val + 1) % k, _⟩) (gW i) then 1 else 0)
      rw [hback]; rfl
  rw [hsum_eq]
  exact hσ k hk gU gW hconfH

/-- Duality preserves HasBipartitePfaffianSigning. -/
theorem hasBipartitePfaffianSigning_dual {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} :
    HasBipartitePfaffianSigning G ↔ HasBipartitePfaffianSigning G.dual :=
  ⟨hasBipartitePfaffianSigning_dual_mp, hasBipartitePfaffianSigning_dual_mp⟩

/-- Dual Pfaffian inheritance under bicontraction at u₀ ∈ U. -/
theorem hasBipartitePfaffianSigning_of_bicontractU {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₁ w₂ : W}
    (hne : w₁ ≠ w₂) (h1 : G.adj u₀ w₁) (h2 : G.adj u₀ w₂)
    (hpf : HasBipartitePfaffianSigning G) :
    HasBipartitePfaffianSigning (bicontractU G u₀ w₁ w₂) := by
  rw [bicontractU, ← hasBipartitePfaffianSigning_dual]
  exact hasBipartitePfaffianSigning_of_bicontractW hne h1 h2
    (hasBipartitePfaffianSigning_dual.mp hpf)

private lemma card_edgeFinset_dual {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (H : BipGraph A B) :
    (edgeFinset H.dual).card = (edgeFinset H).card := by
  have hbij : (edgeFinset H).image Prod.swap = edgeFinset H.dual := by
    ext ⟨b, a⟩; simp [mem_edgeFinset, BipGraph.dual]
  rw [← hbij, Finset.card_image_of_injective _ Prod.swap_injective]

/-- Dual braceMeasure drop under bicontraction at u₀ ∈ U (when |U| = |W|). -/
theorem braceMeasure_bicontractU_lt {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) {w₁ w₂ : W} (hne : w₁ ≠ w₂)
    (hcard : Fintype.card U = Fintype.card W) :
    braceMeasure (bicontractU G u₀ w₁ w₂) < braceMeasure G := by
  have h1 := braceMeasure_bicontractW_lt G.dual u₀ hne
  have hU1 : Fintype.card {u : U // u ≠ u₀} = Fintype.card {w : W // w ≠ w₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_subtype_eq, hcard]
  dsimp only [braceMeasure, bicontractU] at h1 ⊢
  rw [card_edgeFinset_dual (bicontractW G.dual u₀ w₁ w₂)]
  rw [card_edgeFinset_dual G] at h1
  rw [hU1, hcard]
  exact h1

/-- Exact link with D1's edgeBisubdivide / HasMatchingMinor:
when w₀ has degree 2 (neighbors u₁ ≠ u₂) and u₂ also has degree 2 (neighbors w₀ ≠ w₁) with
¬ G.adj u₁ w₁, G is isomorphic to edgeBisubdivide (bicontractW G w₀ u₁ u₂) ⟨u₁, _⟩ ⟨w₁, _⟩,
so bicontractW G w₀ u₁ u₂ is a HasMatchingMinor of G. -/
theorem hasMatchingMinor_bicontractW_of_degTwoU {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {w₀ w₁ : W} {u₁ u₂ : U}
    (hdegW : HasDegTwoW G w₀ u₁ u₂) (hdegU : HasDegTwoU G u₂ w₀ w₁)
    (hnot : ¬ G.adj u₁ w₁) :
    HasMatchingMinor (bicontractW G w₀ u₁ u₂) G := by
  let H := bicontractW G w₀ u₁ u₂
  have hu₁ : u₁ ≠ u₂ := hdegW.1
  have hw₁ : w₁ ≠ w₀ := hdegU.1.symm
  have hHad : H.adj ⟨u₁, hu₁⟩ ⟨w₁, hw₁⟩ := by
    change (if u₁ = u₁ then G.adj u₁ w₁ ∨ G.adj u₂ w₁ else G.adj u₁ w₁)
    simp only [ite_true]
    exact Or.inr ((hdegU.2 w₁).mpr (Or.inr rfl))
  have hiso : BipGraph.Iso (edgeBisubdivide H ⟨u₁, hu₁⟩ ⟨w₁, hw₁⟩) G :=
    { eU :=
        { toFun := fun x ↦ match x with | none => u₂ | some u => u.val
          invFun := fun u ↦ if hu : u = u₂ then none else some ⟨u, hu⟩
          left_inv := fun x ↦ by cases x with | none => simp | some u => simp [u.prop]
          right_inv := fun u ↦ by by_cases hu : u = u₂ <;> simp [hu] }
      eW :=
        { toFun := fun y ↦ match y with | none => w₀ | some w => w.val
          invFun := fun w ↦ if hw : w = w₀ then none else some ⟨w, hw⟩
          left_inv := fun y ↦ by cases y with | none => simp | some w => simp [w.prop]
          right_inv := fun w ↦ by by_cases hw : w = w₀ <;> simp [hw] }
      map_adj := fun x y ↦ by
        cases x with
        | none =>
          cases y with
          | none =>
            simp only [edgeBisubdivide, Equiv.coe_fn_mk, iff_true]
            exact (hdegW.2 u₂).mpr (Or.inr rfl)
          | some w =>
            simp only [edgeBisubdivide, Equiv.coe_fn_mk]
            rw [hdegU.2 w.val]
            exact ⟨fun h ↦ Subtype.ext (h.resolve_left w.prop), fun h ↦ Or.inr (congrArg Subtype.val h)⟩
        | some u =>
          cases y with
          | none =>
            simp only [edgeBisubdivide, Equiv.coe_fn_mk]
            rw [hdegW.2 u.val]
            exact ⟨fun h ↦ Subtype.ext (h.resolve_right u.prop), fun h ↦ Or.inl (congrArg Subtype.val h)⟩
          | some w =>
            simp only [edgeBisubdivide, Equiv.coe_fn_mk]
            by_cases hu : u.val = u₁
            · by_cases hw : w.val = w₁
              · have hu' : u = ⟨u₁, hu₁⟩ := Subtype.ext hu
                have hw' : w = ⟨w₁, hw₁⟩ := Subtype.ext hw
                subst hu'; subst hw'
                simp [hnot]
              · have hne_u2w : ¬ G.adj u₂ w.val := by
                  rw [hdegU.2 w.val]; push_neg; exact ⟨w.prop, hw⟩
                have hw_ne : w ≠ ⟨w₁, hw₁⟩ := fun h ↦ hw (congrArg Subtype.val h)
                simp [H, bicontractW, hu, hne_u2w, hw_ne]
            · have hu_ne : u ≠ ⟨u₁, hu₁⟩ := fun h ↦ hu (congrArg Subtype.val h)
              simp [H, bicontractW, hu, hu_ne] }
  exact HasMatchingMinor.trans (HasMatchingMinor.bisubdivide H ⟨u₁, hu₁⟩ ⟨w₁, hw₁⟩ hHad)
    (HasMatchingMinor.iso hiso)

/-! ### 7. Thin edges and McCuaig brace retraction -/

/-- A 1-step McCuaig retraction from G to H obtained by deleting the specific edge (u₀, w₀) of G
and bicontracting 0, 1, or 2 resulting degree-2 endpoints. -/
inductive BraceRetractStepAt :
    ∀ {U W U' W' : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W'],
      BipGraph U W → U → W → BipGraph U' W' → Prop
  | del {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {u₀ : U} {w₀ : W} (hadj : G.adj u₀ w₀) :
      BraceRetractStepAt G u₀ w₀ (deleteEdge G u₀ w₀)
  | delBicontractW {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} (hadj : G.adj u₀ w₀)
      (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) :
      BraceRetractStepAt G u₀ w₀ (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
  | delBicontractU {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {u₀ : U} {w₀ w₁ w₂ : W} (hadj : G.adj u₀ w₀)
      (hcard : Fintype.card U = Fintype.card W)
      (hdeg : HasDegTwoU (deleteEdge G u₀ w₀) u₀ w₁ w₂) :
      BraceRetractStepAt G u₀ w₀ (bicontractU (deleteEdge G u₀ w₀) u₀ w₁ w₂)
  | delBicontractBoth {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} (hadj : G.adj u₀ w₀)
      (hcard : Fintype.card U = Fintype.card W)
      (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
      (hu₀ : u₀ ≠ u₂)
      (w₁ w₂ : {w : W // w ≠ w₀})
      (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) :
      BraceRetractStepAt G u₀ w₀
        (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)

/-- A 1-step McCuaig retraction from G to H obtained by deleting some edge (u₀, w₀) of G and
bicontracting 0, 1, or 2 resulting degree-2 endpoints. -/
def BraceRetractStep {U W U' W' : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    (G : BipGraph U W) (H : BipGraph U' W') : Prop :=
  ∃ (u₀ : U) (w₀ : W), BraceRetractStepAt G u₀ w₀ H

/-- An edge (u₀, w₀) of a brace G is thin if retracting that specific edge (u₀, w₀)
(deleting (u₀, w₀) + bicontracting 0, 1, or 2 resulting degree-2 endpoints) yields a brace. -/
def IsThinEdge {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) : Prop :=
  G.adj u₀ w₀ ∧
  ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
    (H : BipGraph U' W'),
    BraceRetractStepAt G u₀ w₀ H ∧ H.IsBrace

/-- Every removable edge is a thin edge (0 bicontractions, deleting that exact edge). -/
theorem isThinEdge_of_isRemovableEdge {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W}
    (hrem : IsRemovableEdge G u₀ w₀) :
    IsThinEdge G u₀ w₀ :=
  ⟨hrem.1, U, W, inferInstance, inferInstance, inferInstance, inferInstance,
    deleteEdge G u₀ w₀, BraceRetractStepAt.del hrem.1, hrem.2⟩

/-- Every edge-indexed McCuaig retraction step strictly decreases braceMeasure. -/
theorem braceMeasure_lt_of_retractAt {U W U' W' : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {u₀ : U} {w₀ : W} {H : BipGraph U' W'}
    (hr : BraceRetractStepAt G u₀ w₀ H) :
    braceMeasure H < braceMeasure G := by
  cases hr with
  | del hadj => exact braceMeasure_deleteEdge_lt hadj
  | delBicontractW hadj hdeg =>
    exact (braceMeasure_bicontractW_lt _ _ hdeg.1).trans (braceMeasure_deleteEdge_lt hadj)
  | delBicontractU hadj hcard hdeg =>
    exact (braceMeasure_bicontractU_lt _ _ hdeg.1 hcard).trans (braceMeasure_deleteEdge_lt hadj)
  | @delBicontractBoth _ _ _ _ _ u₀ u₁ u₂ w₀ hadj hcard hdegW hu₀ w₁ w₂ hdegU =>
    have hcard' : Fintype.card {u : U // u ≠ u₂} = Fintype.card {w : W // w ≠ w₀} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, Fintype.card_subtype_eq, hcard]
    exact (braceMeasure_bicontractU_lt _ _ hdegU.1 hcard').trans
      ((braceMeasure_bicontractW_lt _ _ hdegW.1).trans (braceMeasure_deleteEdge_lt hadj))

/-- Every McCuaig retraction step strictly decreases braceMeasure. -/
theorem braceMeasure_lt_of_retract {U W U' W' : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {H : BipGraph U' W'} (hr : BraceRetractStep G H) :
    braceMeasure H < braceMeasure G := by
  rcases hr with ⟨_, _, h⟩
  exact braceMeasure_lt_of_retractAt h

/-- **Pfaffian inheritance across every edge-indexed McCuaig brace retraction step:** -/
theorem hasBipartitePfaffianSigning_of_retractAt {U W U' W' : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {u₀ : U} {w₀ : W} {H : BipGraph U' W'}
    (hr : BraceRetractStepAt G u₀ w₀ H)
    (hpf : HasBipartitePfaffianSigning G) :
    HasBipartitePfaffianSigning H := by
  cases hr with
  | @del _ _ _ _ _ u₀ w₀ hadj =>
    exact hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u₀ w₀) hpf
  | @delBicontractW _ _ _ _ _ u₀ u₁ u₂ w₀ hadj hdeg =>
    have hdel := hasBipartitePfaffianSigning_of_matchingMinor
      (hasMatchingMinor_of_deleteEdge G u₀ w₀) hpf
    exact hasBipartitePfaffianSigning_of_bicontractW hdeg.1
      ((hdeg.2 u₁).mpr (Or.inl rfl)) ((hdeg.2 u₂).mpr (Or.inr rfl)) hdel
  | @delBicontractU _ _ _ _ _ u₀ w₀ w₁ w₂ hadj _ hdeg =>
    have hdel := hasBipartitePfaffianSigning_of_matchingMinor
      (hasMatchingMinor_of_deleteEdge G u₀ w₀) hpf
    exact hasBipartitePfaffianSigning_of_bicontractU hdeg.1
      ((hdeg.2 w₁).mpr (Or.inl rfl)) ((hdeg.2 w₂).mpr (Or.inr rfl)) hdel
  | @delBicontractBoth _ _ _ _ _ u₀ u₁ u₂ w₀ hadj _ hdegW hu₀ w₁ w₂ hdegU =>
    have hdel := hasBipartitePfaffianSigning_of_matchingMinor
      (hasMatchingMinor_of_deleteEdge G u₀ w₀) hpf
    have hW := hasBipartitePfaffianSigning_of_bicontractW hdegW.1
      ((hdegW.2 u₁).mpr (Or.inl rfl)) ((hdegW.2 u₂).mpr (Or.inr rfl)) hdel
    exact hasBipartitePfaffianSigning_of_bicontractU hdegU.1
      ((hdegU.2 w₁).mpr (Or.inl rfl)) ((hdegU.2 w₂).mpr (Or.inr rfl)) hW

/-- **Pfaffian inheritance across every McCuaig brace retraction step:** -/
theorem hasBipartitePfaffianSigning_of_retract {U W U' W' : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {H : BipGraph U' W'} (hr : BraceRetractStep G H)
    (hpf : HasBipartitePfaffianSigning G) :
    HasBipartitePfaffianSigning H := by
  rcases hr with ⟨_, _, h⟩
  exact hasBipartitePfaffianSigning_of_retractAt h hpf

/-! ### 8. D3-3: Brace duality, small-order base cases (|U| = 3, 4), and retraction induction -/

/-- Duality preserves BipGraph.IsBrace. -/
theorem isBrace_dual {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hb : G.IsBrace) : G.dual.IsBrace := by
  letI := G.decAdj
  refine ⟨hb.1.symm, fun T hT1 hT2 ↦ ?_⟩
  let S : Finset U := Finset.univ \ nbrs G.dual T
  have hSsub : nbrs G S ⊆ Finset.univ \ T := by
    intro w hw
    rw [mem_nbrs] at hw
    rcases hw with ⟨u, huS, huw⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwT ↦ ?_⟩
    have huN : u ∈ nbrs G.dual T := mem_nbrs.mpr ⟨w, hwT, huw⟩
    exact (Finset.mem_sdiff.mp huS).2 huN
  have hScard : S.card + (nbrs G.dual T).card = Fintype.card U := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (nbrs G.dual T))
    simpa [S] using this
  have hTcompl : (Finset.univ \ T).card + T.card = Fintype.card W := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    simpa using this
  have hUW : Fintype.card U = Fintype.card W := hb.1
  by_contra hlt
  push Not at hlt
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hT1
  have hNlt : (nbrs G.dual T).card < T.card + 2 := by
    simpa [nbrs] using hlt
  have hSge : 1 ≤ S.card := by omega
  by_cases hS2 : S.card + 2 ≤ Fintype.card U
  · have hNS : S.card + 2 ≤ (nbrs G S).card := by
      simpa [nbrs] using hb.2 S (Finset.card_pos.mp hSge) hS2
    have hle := Finset.card_le_card hSsub
    omega
  · have hU3 : 3 ≤ Fintype.card U := by omega
    have hS_sub_exists : ∃ S' ⊆ S, S'.card = Fintype.card U - 2 :=
      Finset.exists_subset_card_eq (by omega)
    rcases hS_sub_exists with ⟨S', hS'sub, hS'card⟩
    have hNS' : S'.card + 2 ≤ (nbrs G S').card := by
      simpa [nbrs] using hb.2 S' (Finset.card_pos.mp (by omega)) (by omega)
    have hNS'sub : nbrs G S' ⊆ Finset.univ \ T := by
      intro w hw
      refine hSsub ?_
      rw [mem_nbrs] at hw ⊢
      rcases hw with ⟨u, hu, hadj⟩
      exact ⟨u, hS'sub hu, hadj⟩
    have hle := Finset.card_le_card hNS'sub
    omega

/-- In a brace, a tight set S with |S| + 3 ≤ |U| has dual-tight complement W \ N(S)
with exact dual neighborhood U \ S. -/
theorem isTightSet_compl_nbrs_dual {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {S : Finset U} (hS : IsTightSet G S) (hS3 : S.card + 3 ≤ Fintype.card U) :
    IsTightSet G.dual (Finset.univ \ nbrs G S) ∧
    nbrs G.dual (Finset.univ \ nbrs G S) = Finset.univ \ S := by
  letI := G.decAdj
  let T : Finset W := Finset.univ \ nbrs G S
  have hTcard : T.card + (nbrs G S).card = Fintype.card W := by
    simpa [T] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (nbrs G S))
  have hT1 : 1 ≤ T.card := by
    have := hS.2.2; have := hb.1; omega
  have hT2 : T.card + 2 ≤ Fintype.card W := by
    have := hS.1; have := hS.2.2; have := hb.1; omega
  have hNsub : nbrs G.dual T ⊆ Finset.univ \ S := by
    intro u hu
    rw [mem_nbrs] at hu
    rcases hu with ⟨w, hwT, huw⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS ↦ ?_⟩
    exact (Finset.mem_sdiff.mp hwT).2 (mem_nbrs.mpr ⟨u, huS, huw⟩)
  have hNge : T.card + 2 ≤ (nbrs G.dual T).card := by
    have := (isBrace_dual hb).2 T (Finset.card_pos.mp hT1) hT2
    simpa [nbrs] using this
  have hScompl : (Finset.univ \ S).card + S.card = Fintype.card U := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hNle := Finset.card_le_card hNsub
  have hNeq_card : (nbrs G.dual T).card = (Finset.univ \ S).card := by
    have := hS.2.2; have := hb.1; omega
  have hNeq : nbrs G.dual T = Finset.univ \ S := Finset.eq_of_subset_of_card_le hNsub hNeq_card.ge
  exact ⟨⟨Finset.card_pos.mp hT1, hT2, by
    change (nbrs G.dual T).card = T.card + 2
    have := hS.2.2; have := hb.1; omega⟩, hNeq⟩

/-- Every non-removable edge in a brace admits a blocking tight set of minimum cardinality. -/
theorem exists_minimal_blocking_tightSet {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {u₀ : U} {w₀ : W} (hadj : G.adj u₀ w₀) (hnot : ¬ IsRemovableEdge G u₀ w₀) :
    ∃ S : Finset U, IsBlockingTightSet G u₀ w₀ S ∧
      ∀ S' : Finset U, IsBlockingTightSet G u₀ w₀ S' → S.card ≤ S'.card := by
  classical
  have hex := (not_isRemovableEdge_iff_exists_blocking_tightSet hb hadj).mp hnot
  let C : Finset (Finset U) := Finset.univ.filter (fun S ↦ IsBlockingTightSet G u₀ w₀ S)
  have hCne : C.Nonempty := by
    rcases hex with ⟨S, hS⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
  rcases Finset.exists_min_image C Finset.card hCne with ⟨S, hSC, hSmin⟩
  exact ⟨S, (Finset.mem_filter.mp hSC).2, fun S' hS' ↦
    hSmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hS'⟩)⟩

/-- Every brace with |U| = 3 is complete (isomorphic to K_{3,3}). -/
theorem isComplete_of_isBrace_of_card_eq_three {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (hcard : Fintype.card U = 3) :
    ∀ u : U, ∀ w : W, G.adj u w := by
  letI := G.decAdj
  intro u w
  have hN : 3 ≤ (nbrs G {u}).card := by
    have := hb.2 {u} (by simp) (by simp [hcard])
    simpa [nbrs] using this
  have hW : Fintype.card W = 3 := by rw [← hb.1, hcard]
  have hle : (nbrs G {u}).card ≤ Fintype.card W := Finset.card_le_univ (nbrs G {u})
  have hEq : nbrs G {u} = Finset.univ :=
    Finset.eq_univ_of_card _ (by omega)
  have hw : w ∈ nbrs G {u} := by rw [hEq]; exact Finset.mem_univ w
  rw [mem_nbrs] at hw
  rcases hw with ⟨u', hu', hadj⟩
  rw [Finset.mem_singleton.mp hu'] at hadj
  exact hadj

/-- Base case |U| = 3: every brace with |U| = 3 is isomorphic to mobiusLadder 3 (K_{3,3}),
hence is a McCuaig primitive brace. -/
theorem isMcCuaigPrimitiveBrace_of_card_eq_three {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (hcard : Fintype.card U = 3) :
    IsMcCuaigPrimitiveBrace G := by
  have hcomp := isComplete_of_isBrace_of_card_eq_three hb hcard
  have hW : Fintype.card W = 3 := by rw [← hb.1, hcard]
  have eU : Fin 3 ≃ U := (Fintype.equivFinOfCardEq hcard).symm
  have eW : Fin 3 ≃ W := (Fintype.equivFinOfCardEq hW).symm
  right; left
  refine ⟨3, le_refl 3, ⟨1, rfl⟩, ⟨{
    eU := eU
    eW := eW
    map_adj := fun i j ↦ by
      simp only [hcomp (eU i) (eW j), iff_true]
      fin_cases i <;> fin_cases j <;> simp [mobiusLadder, finPred]
  }⟩⟩

/-- In a brace with |U| = 4, if u₀ and w₀ both have degree 4 (i.e., are adjacent to every vertex
on the opposite side), then the edge (u₀, w₀) is removable. -/
private lemma isRemovableEdge_of_deg_four_card_four {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (hcard : Fintype.card U = 4) {u₀ : U} {w₀ : W}
    (hu₀ : ∀ w : W, G.adj u₀ w) (hw₀ : ∀ u : U, G.adj u w₀) :
    IsRemovableEdge G u₀ w₀ := by
  letI := G.decAdj
  refine ⟨hu₀ w₀, ?_⟩
  refine ⟨hb.1, fun S hS1 hS2 ↦ ?_⟩
  have hW : Fintype.card W = 4 := by rw [← hb.1, hcard]
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hS1
  have hS_cases : S.card = 1 ∨ S.card = 2 := by rw [hcard] at hS2; omega
  rcases hS_cases with hS_eq1 | hS_eq2
  · rcases Finset.card_eq_one.mp hS_eq1 with ⟨u, hSu⟩
    subst hSu
    by_cases hu : u = u₀
    · subst hu
      have hN : Finset.univ.erase w₀ ⊆ nbrs (deleteEdge G u w₀) {u} := by
        intro w hw
        rw [mem_nbrs]
        exact ⟨u, Finset.mem_singleton_self u, hu₀ w, fun h ↦ (Finset.mem_erase.mp hw).1 h.2⟩
      have hle := Finset.card_le_card hN
      have her : (Finset.univ.erase w₀).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, hW]
      simpa [nbrs] using (by omega : 1 + 2 ≤ (nbrs (deleteEdge G u w₀) {u}).card)
    · have hN : nbrs G {u} ⊆ nbrs (deleteEdge G u₀ w₀) {u} := by
        intro w hw
        rw [mem_nbrs] at hw ⊢
        rcases hw with ⟨u', hu', hadj⟩
        rw [Finset.mem_singleton.mp hu'] at hadj
        exact ⟨u, Finset.mem_singleton_self u, hadj, fun h ↦ hu h.1⟩
      have hGe : 3 ≤ (nbrs G {u}).card := by
        simpa [nbrs] using hb.2 {u} (by simp) (by simp [hcard])
      have hle := Finset.card_le_card hN
      simpa [nbrs] using (by omega : 1 + 2 ≤ (nbrs (deleteEdge G u₀ w₀) {u}).card)
  · have hEq : nbrs (deleteEdge G u₀ w₀) S = Finset.univ := by
      ext w
      simp only [Finset.mem_univ, iff_true, mem_nbrs]
      by_cases hw : w = w₀
      · subst hw
        have hex : ∃ u ∈ S, u ≠ u₀ := by
          by_contra hno; push Not at hno
          have hsub : S ⊆ {u₀} := fun u hu ↦ Finset.mem_singleton.mpr (hno u hu)
          have := Finset.card_le_card hsub; simp at this; omega
        rcases hex with ⟨u, huS, hune⟩
        exact ⟨u, huS, hw₀ u, fun h ↦ hune h.1⟩
      · have hNG : 4 ≤ (nbrs G S).card := by
          have := hb.2 S (by omega) (by omega)
          rw [hS_eq2] at this
          simpa [nbrs] using this
        have hleNG : (nbrs G S).card ≤ Fintype.card W := Finset.card_le_univ (nbrs G S)
        have hNGuniv : nbrs G S = Finset.univ := Finset.eq_univ_of_card _ (by omega)
        have hwG : w ∈ nbrs G S := by rw [hNGuniv]; exact Finset.mem_univ w
        rw [mem_nbrs] at hwG
        rcases hwG with ⟨u, huS, hadj⟩
        exact ⟨u, huS, hadj, fun h ↦ hw h.2⟩
    have hcardN : (nbrs (deleteEdge G u₀ w₀) S).card = 4 := by
      rw [hEq, Finset.card_univ, hW]
    simpa [nbrs, hS_eq2] using (by omega : 4 ≤ (nbrs (deleteEdge G u₀ w₀) S).card)

/-- A 3-regular bipartite graph on |U| = |W| = 4 is isomorphic to bipartitePrism 2 (Q_3). -/
private lemma iso_bipartitePrism_two_of_cubic_card_four {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hU : Fintype.card U = 4) (hW : Fintype.card W = 4)
    (hdegU : ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) :
    Nonempty (BipGraph.Iso (bipartitePrism 2 (le_refl 2)) G) := by
  letI := G.decAdj
  -- Each u ∈ U has a unique non-neighbor f u ∈ W, and f is a bijection U ≃ W
  have hexU : ∀ u : U, ∃! w : W, ¬ G.adj u w := by
    intro u
    have hcompl : (Finset.univ.filter (fun w : W ↦ ¬ G.adj u w)).card = 1 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
        (p := fun w : W ↦ G.adj u w)
      rw [hdegU u, Finset.card_univ, hW] at hsum
      omega
    rcases Finset.card_eq_one.mp hcompl with ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · have : w ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj u w) := by rw [hw]; simp
      exact (Finset.mem_filter.mp this).2
    · intro w' hw'
      have : w' ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj u w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw'⟩
      rw [hw] at this; exact Finset.mem_singleton.mp this
  have hexW : ∀ w : W, ∃! u : U, ¬ G.adj u w := by
    intro w
    have hcompl : (Finset.univ.filter (fun u : U ↦ ¬ G.adj u w)).card = 1 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
        (p := fun u : U ↦ G.adj u w)
      rw [hdegW w, Finset.card_univ, hU] at hsum
      omega
    rcases Finset.card_eq_one.mp hcompl with ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · have : u ∈ Finset.univ.filter (fun u : U ↦ ¬ G.adj u w) := by rw [hu]; simp
      exact (Finset.mem_filter.mp this).2
    · intro u' hu'
      have : u' ∈ Finset.univ.filter (fun u : U ↦ ¬ G.adj u w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩
      rw [hu] at this; exact Finset.mem_singleton.mp this
  let f : U ≃ W :=
    { toFun := fun u ↦ (hexU u).choose
      invFun := fun w ↦ (hexW w).choose
      left_inv := fun u ↦ ((hexW (hexU u).choose).choose_spec.2 u (hexU u).choose_spec.1).symm
      right_inv := fun w ↦ ((hexU (hexW w).choose).choose_spec.2 w (hexW w).choose_spec.1).symm }
  have hf_adj : ∀ u : U, ∀ w : W, G.adj u w ↔ w ≠ f u := by
    intro u w
    constructor
    · intro hadj heq; subst heq; exact (hexU u).choose_spec.1 hadj
    · intro hne; by_contra hnot
      exact hne ((hexU u).choose_spec.2 w hnot)
  -- In bipartitePrism 2, the unique non-neighbor of (i, b) is ((i + 1) % 2, !b)
  let eU : Fin 2 × Bool ≃ U :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card (Fin 2 × Bool) = 4)).trans
      (Fintype.equivFinOfCardEq hU).symm
  let g : Fin 2 × Bool ≃ Fin 2 × Bool :=
    { toFun := fun ⟨i, b⟩ ↦ (⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩, !b)
      invFun := fun ⟨i, b⟩ ↦ (⟨(i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩, !b)
      left_inv := fun ⟨i, b⟩ ↦ by cases b <;> fin_cases i <;> rfl
      right_inv := fun ⟨i, b⟩ ↦ by cases b <;> fin_cases i <;> rfl }
  let eW : Fin 2 × Bool ≃ W := g.symm.trans (eU.trans f)
  refine ⟨{
    eU := eU
    eW := eW
    map_adj := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ↦ by
      rw [hf_adj]
      have hiff : eW (i₂, b₂) ≠ f (eU (i₁, b₁)) ↔ (i₂, b₂) ≠ g (i₁, b₁) := by
        constructor
        · intro h heq; apply h; simp only [eW, Equiv.trans_apply, heq, g.symm_apply_apply]
        · intro h heq; apply h
          have h1 : g.symm (i₂, b₂) = (i₁, b₁) := eU.injective (f.injective heq)
          have h2 := congrArg g h1
          simpa using h2
      rw [hiff]
      cases b₁ <;> cases b₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
        simp [bipartitePrism, g, finPred, finSucc]
  }⟩

/-- **Base case |U| = 4 (strong form):**
Every brace G with |U| = 4 is either isomorphic to Q_3 (bipartitePrism 2, hence primitive)
or admits a removable edge (u₀, w₀). -/
theorem isMcCuaigPrimitiveBrace_or_removable_of_card_eq_four {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W)
    (hcard : Fintype.card U = 4) (hb : G.IsBrace) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsRemovableEdge G u₀ w₀ := by
  letI := G.decAdj
  have hW : Fintype.card W = 4 := by rw [← hb.1, hcard]
  have hdegU_ge : ∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    intro u
    have h := hb.2 {u} (by simp) (by simp [hcard])
    have heq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
        Finset.univ.filter (fun w : W ↦ G.adj u w) := by ext w; simp
    rw [heq] at h; simpa using h
  have hdegW_ge : ∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
    intro w
    have h := (isBrace_dual hb).2 {w} (by simp) (by simp [hW])
    have heq : (Finset.univ.filter (fun u : U ↦ ∃ y ∈ ({w} : Finset W), G.dual.adj y u)) =
        Finset.univ.filter (fun u : U ↦ G.adj u w) := by ext u; simp [BipGraph.dual]
    rw [heq] at h; simpa using h
  by_cases hallU : ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3
  · -- Sum of degrees on U is 12, hence every w ∈ W also has degree 3
    have hsum_eq : ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card =
        ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsumU : ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 12 := by
      simp [hallU, hcard]
    have hallW : ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3 := by
      intro w
      by_contra hne
      have hge4 : 4 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
        have := hdegW_ge w; omega
      have hsum_gt : 13 ≤ ∑ w' : W, (Finset.univ.filter (fun u : U ↦ G.adj u w')).card := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
        have hrest : 9 ≤ ∑ w' ∈ Finset.univ.erase w,
            (Finset.univ.filter (fun u : U ↦ G.adj u w')).card := by
          have h1 : ∑ w' ∈ Finset.univ.erase w, 3 ≤
              ∑ w' ∈ Finset.univ.erase w, (Finset.univ.filter (fun u : U ↦ G.adj u w')).card :=
            Finset.sum_le_sum (fun w' _ ↦ hdegW_ge w')
          have h2 : (Finset.univ.erase w).card = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hW]
          simp [h2] at h1; exact h1
        omega
      omega
    exact Or.inl (Or.inl ⟨2, le_refl 2,
      iso_bipartitePrism_two_of_cubic_card_four hcard hW hallU hallW⟩)
  · -- Some u₀ has degree 4; by double counting some w₀ also has degree 4, so (u₀, w₀) is removable
    push Not at hallU
    rcases hallU with ⟨u₀, hu₀ne⟩
    have hu₀4 : (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 4 := by
      have h1 := hdegU_ge u₀
      have h2 : (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card ≤ 4 := by
        rw [← hW]; exact Finset.card_le_univ _
      omega
    have hsum_eq : ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card =
        ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsum_ge13 : 13 ≤ ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
      rw [← hsum_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀), hu₀4]
      have h1 : ∑ u' ∈ Finset.univ.erase u₀, 3 ≤
          ∑ u' ∈ Finset.univ.erase u₀, (Finset.univ.filter (fun w : W ↦ G.adj u' w)).card :=
        Finset.sum_le_sum (fun u' _ ↦ hdegU_ge u')
      have h2 : (Finset.univ.erase u₀).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, hcard]
      simp [h2] at h1; omega
    have hexW : ∃ w₀ : W, (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 4 := by
      by_contra hno; push Not at hno
      have hle3 : ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≤ 3 := by
        intro w
        have hle4 : (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≤ 4 := by
          rw [← hcard]; exact Finset.card_le_univ _
        have := hno w; omega
      have hsum_le : ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≤ 12 := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun w _ ↦ hle3 w)
        simpa [hW] using this
      omega
    rcases hexW with ⟨w₀, hw₀4⟩
    have hu₀_all : ∀ w : W, G.adj u₀ w := by
      intro w
      have huniv : Finset.univ.filter (fun w : W ↦ G.adj u₀ w) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hu₀4, hW])
      have : w ∈ Finset.univ.filter (fun w : W ↦ G.adj u₀ w) := by rw [huniv]; exact Finset.mem_univ w
      exact (Finset.mem_filter.mp this).2
    have hw₀_all : ∀ u : U, G.adj u w₀ := by
      intro u
      have huniv : Finset.univ.filter (fun u : U ↦ G.adj u w₀) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hw₀4, hcard])
      have : u ∈ Finset.univ.filter (fun u : U ↦ G.adj u w₀) := by rw [huniv]; exact Finset.mem_univ u
      exact (Finset.mem_filter.mp this).2
    exact Or.inr ⟨u₀, w₀, isRemovableEdge_of_deg_four_card_four hb hcard hu₀_all hw₀_all⟩

/-- **Base case |U| = 4 of McCuaig's Brace Generation Theorem:**
Every brace G with |U| = 4 is either primitive (Q_3) or admits a McCuaigBraceReductionStep. -/
theorem mcCuaigBraceGeneration_of_card_eq_four {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W)
    (hcard : Fintype.card U = 4) (hb : G.IsBrace) :
    IsMcCuaigPrimitiveBrace G ∨ McCuaigBraceReductionStep G := by
  rcases isMcCuaigPrimitiveBrace_or_removable_of_card_eq_four G hcard hb with hprim | ⟨u₀, w₀, hrem⟩
  · exact Or.inl hprim
  · exact Or.inr (mcCuaigBraceReductionStep_of_removable (by omega) hrem)

/-- A 1-step McCuaig brace retraction from G to a smaller brace H (separate from
McCuaigBraceReductionStep, which requires D1's HasMatchingMinor). -/
def McCuaigRetractStep {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) : Prop :=
  ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
    (H : BipGraph U' W'),
    H.IsBrace ∧ BraceRetractStep G H

/-- A thin edge immediately yields a McCuaigRetractStep. -/
theorem mcCuaigRetractStep_of_isThinEdge {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W}
    (hthin : IsThinEdge G u₀ w₀) :
    McCuaigRetractStep G := by
  rcases hthin with ⟨_, U', W', _, _, _, _, H, hstep, hH⟩
  exact ⟨U', W', inferInstance, inferInstance, inferInstance, inferInstance,
    H, hH, ⟨u₀, w₀, hstep⟩⟩

/-- Reflexive-transitive closure of brace retractions (keeping IsBrace at every intermediate graph). -/
inductive HasBraceRetract :
    ∀ {U W U' W' : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W'],
      BipGraph U W → BipGraph U' W' → Prop
  | refl {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W) :
      HasBraceRetract G G
  | step {U W U₁ W₁ U₂ W₂ : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      {G : BipGraph U W} {H₁ : BipGraph U₁ W₁} {H₂ : BipGraph U₂ W₂}
      (hstep : BraceRetractStep G H₁) (hH₁ : H₁.IsBrace) (hrest : HasBraceRetract H₁ H₂) :
      HasBraceRetract G H₂

/-- Pfaffian signings are inherited along any finite sequence of brace retractions. -/
theorem hasBipartitePfaffianSigning_of_hasBraceRetract {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {H : BipGraph U' W'}
    (hr : HasBraceRetract G H) (hpf : HasBipartitePfaffianSigning G) :
    HasBipartitePfaffianSigning H := by
  induction hr with
  | refl _ => exact hpf
  | step hstep _ _ ih => exact ih (hasBipartitePfaffianSigning_of_retract hstep hpf)

/-- Any bipartite graph that retracts to mobiusLadder 3 (K_{3,3}) is non-Pfaffian. -/
theorem not_pfaffian_of_hasBraceRetract_mobiusLadder_three {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hr : HasBraceRetract G (mobiusLadder 3 (le_refl 3))) :
    ¬ HasBipartitePfaffianSigning G :=
  fun hpf ↦ not_pfaffian_mobiusLadder_three
    (hasBipartitePfaffianSigning_of_hasBraceRetract hr hpf)

/-- **Explicit remaining Prop boundary for D3-4 (never an axiom):**
Every bipartite brace G with 5 ≤ |U| is either one of McCuaig's three primitive brace families
or has a thin edge (u₀, w₀) (under the faithful edge-indexed IsThinEdge definition). -/
def McCuaigThinEdgeDichotomy : Prop :=
  ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W),
    5 ≤ Fintype.card U →
    G.IsBrace →
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀

/-- Any brace obtained by a BraceRetractStepAt from a brace with 5 ≤ |U| still has 3 ≤ |U'|. -/
private lemma three_le_card_of_retractAt {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {u₀ : U} {w₀ : W} {H : BipGraph U' W'}
    (hr : BraceRetractStepAt G u₀ w₀ H) (hcard : 5 ≤ Fintype.card U) :
    3 ≤ Fintype.card U' := by
  cases hr with
  | del _ => exact by omega
  | delBicontractW _ _ =>
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  | delBicontractU _ _ _ =>
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  | delBicontractBoth _ _ _ _ _ _ _ =>
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega

/-- **Well-founded brace-retraction induction (D3-3 main assembly):**
Assuming McCuaigThinEdgeDichotomy for |U| ≥ 5, every bipartite brace G with 3 ≤ |U| retracts
in finitely many McCuaig brace retraction steps to one of McCuaig's three primitive brace families. -/
theorem exists_primitive_hasBraceRetract_of_thinEdge_dichotomy
    (hdich : McCuaigThinEdgeDichotomy) :
    ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W),
      3 ≤ Fintype.card U →
      G.IsBrace →
      ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
        (P : BipGraph U' W'),
        IsMcCuaigPrimitiveBrace P ∧ HasBraceRetract G P := by
  suffices h : ∀ n : ℕ, ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W),
      braceMeasure G = n →
      3 ≤ Fintype.card U →
      G.IsBrace →
      ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
        (P : BipGraph U' W'),
        IsMcCuaigPrimitiveBrace P ∧ HasBraceRetract G P by
    intro U W _ _ _ _ G h3 hb
    exact h (braceMeasure G) G rfl h3 hb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U W _ _ _ _ G hn h3 hb
    by_cases h3eq : Fintype.card U = 3
    · exact ⟨U, W, inferInstance, inferInstance, inferInstance, inferInstance, G,
        isMcCuaigPrimitiveBrace_of_card_eq_three hb h3eq, HasBraceRetract.refl G⟩
    · by_cases h4eq : Fintype.card U = 4
      · rcases isMcCuaigPrimitiveBrace_or_removable_of_card_eq_four G h4eq hb with
          hprim | ⟨u₀, w₀, hr⟩
        · exact ⟨U, W, inferInstance, inferInstance, inferInstance, inferInstance, G,
            hprim, HasBraceRetract.refl G⟩
        · have hlt' : braceMeasure (deleteEdge G u₀ w₀) < n := by
            rw [← hn]; exact braceMeasure_deleteEdge_lt hr.1
          rcases ih (braceMeasure (deleteEdge G u₀ w₀)) hlt' (deleteEdge G u₀ w₀) rfl h3 hr.2 with
            ⟨Up, Wp, _, _, _, _, P, hP, hret⟩
          exact ⟨Up, Wp, inferInstance, inferInstance, inferInstance, inferInstance, P, hP,
            HasBraceRetract.step ⟨u₀, w₀, BraceRetractStepAt.del hr.1⟩ hr.2 hret⟩
      · have h5 : 5 ≤ Fintype.card U := by omega
        rcases hdich G h5 hb with hprim | ⟨u₀, w₀, _, U₁, W₁, _, _, _, _, H, hstep, hHb⟩
        · exact ⟨U, W, inferInstance, inferInstance, inferInstance, inferInstance, G,
            hprim, HasBraceRetract.refl G⟩
        · have hlt : braceMeasure H < n := by
            rw [← hn]; exact braceMeasure_lt_of_retractAt hstep
          have h3' : 3 ≤ Fintype.card U₁ := three_le_card_of_retractAt hstep h5
          rcases ih (braceMeasure H) hlt H rfl h3' hHb with
            ⟨Up, Wp, _, _, _, _, P, hP, hret⟩
          exact ⟨Up, Wp, inferInstance, inferInstance, inferInstance, inferInstance, P, hP,
            HasBraceRetract.step ⟨u₀, w₀, hstep⟩ hHb hret⟩

/-! ### 9. D3-4: Reduction to brace-minimal graphs and exact bicontraction-brace criteria -/

/-- Any non-brace-minimal brace immediately has a thin edge (via its removable edge). -/
theorem exists_thinEdge_of_not_isBraceMinimal {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (hnot : ¬ IsBraceMinimal G) :
    ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  have hrem : ∃ u₀ : U, ∃ w₀ : W, IsRemovableEdge G u₀ w₀ := by
    by_contra hno
    push Not at hno
    exact hnot ⟨hb, fun u₀ w₀ ↦ hno u₀ w₀⟩
  rcases hrem with ⟨u₀, w₀, hr⟩
  exact ⟨u₀, w₀, isThinEdge_of_isRemovableEdge hr⟩

/-- **Explicit remaining Prop boundary restricted to brace-minimal graphs (never an axiom):**
Every brace-minimal bipartite brace G with 5 ≤ |U| is either one of McCuaig's three primitive
families or has a thin edge (u₀, w₀). -/
def McCuaigMinimalThinEdgeDichotomy : Prop :=
  ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W),
    5 ≤ Fintype.card U →
    IsBraceMinimal G →
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀

/-- Reduction of McCuaigThinEdgeDichotomy to brace-minimal graphs. -/
theorem mcCuaigThinEdgeDichotomy_of_minimal
    (hmin : McCuaigMinimalThinEdgeDichotomy) :
    McCuaigThinEdgeDichotomy := by
  intro U W _ _ _ _ G h5 hb
  by_cases hm : IsBraceMinimal G
  · exact hmin G h5 hm
  · exact Or.inr (exists_thinEdge_of_not_isBraceMinimal hb hm)

/-- Composed retraction-generation theorem from the brace-minimal thin-edge dichotomy. -/
theorem exists_primitive_hasBraceRetract_of_minimal_dichotomy
    (hmin : McCuaigMinimalThinEdgeDichotomy) :
    ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W),
      3 ≤ Fintype.card U →
      G.IsBrace →
      ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
        (P : BipGraph U' W'),
        IsMcCuaigPrimitiveBrace P ∧ HasBraceRetract G P :=
  exists_primitive_hasBraceRetract_of_thinEdge_dichotomy
    (mcCuaigThinEdgeDichotomy_of_minimal hmin)

/-- Vertex w₀ ∈ W has degree exactly 3 in G, with pairwise distinct neighbors u₀, u₁, u₂ ∈ U. -/
def HasDegThreeW {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (w₀ : W) (u₀ u₁ u₂ : U) : Prop :=
  u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧ ∀ u : U, G.adj u w₀ ↔ u = u₀ ∨ u = u₁ ∨ u = u₂

/-- Dual: vertex u₀ ∈ U has degree exactly 3 in G, with pairwise distinct neighbors w₀, w₁, w₂ ∈ W. -/
def HasDegThreeU {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ w₁ w₂ : W) : Prop :=
  w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ ∧ ∀ w : W, G.adj u₀ w ↔ w = w₀ ∨ w = w₁ ∨ w = w₂

/-- Deleting (u₀, w₀) from a degree-3 vertex w₀ leaves w₀ with degree 2 and neighbors u₁, u₂. -/
theorem hasDegTwoW_deleteEdge_of_hasDegThreeW {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    {w₀ : W} {u₀ u₁ u₂ : U} (hdeg : HasDegThreeW G w₀ u₀ u₁ u₂) :
    HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂ := by
  refine ⟨hdeg.2.2.1, fun u ↦ ?_⟩
  change G.adj u w₀ ∧ ¬ (u = u₀ ∧ w₀ = w₀) ↔ u = u₁ ∨ u = u₂
  rw [hdeg.2.2.2 u]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · exact (hne ⟨rfl, rfl⟩).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), fun h ↦ hdeg.1 h.1.symm⟩
    · exact ⟨Or.inr (Or.inr rfl), fun h ↦ hdeg.2.1 h.1.symm⟩

/-- Dual: deleting (u₀, w₀) from a degree-3 vertex u₀ leaves u₀ with degree 2 and neighbors w₁, w₂. -/
theorem hasDegTwoU_deleteEdge_of_hasDegThreeU {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    {u₀ : U} {w₀ w₁ w₂ : W} (hdeg : HasDegThreeU G u₀ w₀ w₁ w₂) :
    HasDegTwoU (deleteEdge G u₀ w₀) u₀ w₁ w₂ := by
  refine ⟨hdeg.2.2.1, fun w ↦ ?_⟩
  change G.adj u₀ w ∧ ¬ (u₀ = u₀ ∧ w = w₀) ↔ w = w₁ ∨ w = w₂
  rw [hdeg.2.2.2 w]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · exact (hne ⟨rfl, rfl⟩).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), fun h ↦ hdeg.1 h.2.symm⟩
    · exact ⟨Or.inr (Or.inr rfl), fun h ↦ hdeg.2.1 h.2.symm⟩

/-- **Exact McCuaig criterion for single-sided bicontraction at a degree-3 vertex w₀ ∈ W:**
In a brace G where w₀ has degree 3 with neighbors u₀, u₁, u₂, the graph
H = bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂ is a brace if and only if there is no tight set S
of G with u₀ ∈ S, u₁ ∉ S, u₂ ∉ S, and |S| + 3 ≤ |U|. -/
theorem isBrace_bicontractW_deleteEdge_iff {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {w₀ : W} {u₀ u₁ u₂ : U} (hdeg : HasDegThreeW G w₀ u₀ u₁ u₂) :
    (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace ↔
      ¬ ∃ S : Finset U, IsTightSet G S ∧ u₀ ∈ S ∧ u₁ ∉ S ∧ u₂ ∉ S ∧
        S.card + 3 ≤ Fintype.card U := by
  letI := G.decAdj
  let G' := deleteEdge G u₀ w₀
  let H := bicontractW G' w₀ u₁ u₂
  have hu01 : u₀ ≠ u₁ := hdeg.1
  have hu02 : u₀ ≠ u₂ := hdeg.2.1
  have hu12 : u₁ ≠ u₂ := hdeg.2.2.1
  have hcardH : Fintype.card {u : U // u ≠ u₂} = Fintype.card {w : W // w ≠ w₀} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_subtype_eq, hb.1]
  have hUpos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨u₀⟩
  have hcardU' : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  -- Helper: cardinality of nbrs H S' via lifting S' to U
  have hlift_not_u1 : ∀ S' : Finset {u : U // u ≠ u₂}, ⟨u₁, hu12⟩ ∉ S' →
      let S : Finset U := S'.image Subtype.val
      (nbrs H S').card =
        if u₀ ∈ S then (nbrs G S).card - 1 else (nbrs G S).card := by
    intro S' hu1S'
    dsimp only
    let S : Finset U := S'.image Subtype.val
    have hno1 : u₁ ∉ S := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨x, hx, hxv⟩
      have hx' : x = ⟨u₁, hu12⟩ := Subtype.ext hxv
      exact hu1S' (hx' ▸ hx)
    have hno2 : u₂ ∉ S := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨x, _, hxv⟩
      exact x.prop hxv
    have himg : (nbrs H S').image Subtype.val = (nbrs G S).erase w₀ := by
      ext w
      simp only [Finset.mem_image, Finset.mem_erase, mem_nbrs]
      constructor
      · rintro ⟨⟨w', hw'⟩, ⟨⟨u, hu⟩, huS', hadj⟩, rfl⟩
        have hu1ne : u ≠ u₁ := fun h ↦ hno1 (Finset.mem_image.mpr ⟨⟨u, hu⟩, huS', h⟩)
        have hadj' : G.adj u w' := by
          have : G'.adj u w' := by simpa [H, bicontractW, hu1ne] using hadj
          exact this.1
        exact ⟨hw', u, Finset.mem_image.mpr ⟨⟨u, hu⟩, huS', rfl⟩, hadj'⟩
      · rintro ⟨hwne, u, huS, hadj⟩
        rcases Finset.mem_image.mp huS with ⟨⟨u', hu'⟩, hu'S', rfl⟩
        have hu1ne : u' ≠ u₁ := fun h ↦ hno1 (Finset.mem_image.mpr ⟨⟨u', hu'⟩, hu'S', h⟩)
        refine ⟨⟨w, hwne⟩, ⟨⟨u', hu'⟩, hu'S', ?_⟩, rfl⟩
        have hG' : G'.adj u' w := ⟨hadj, fun h ↦ hwne h.2⟩
        simpa [H, bicontractW, hu1ne] using hG'
    have hcard_img : (nbrs H S').card = ((nbrs G S).erase w₀).card := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard_img]
    by_cases hu0S : u₀ ∈ S
    · rw [if_pos hu0S]
      have hw0mem : w₀ ∈ nbrs G S :=
        mem_nbrs.mpr ⟨u₀, hu0S, (hdeg.2.2.2 u₀).mpr (Or.inl rfl)⟩
      exact Finset.card_erase_of_mem hw0mem
    · rw [if_neg hu0S]
      have hw0not : w₀ ∉ nbrs G S := by
        intro hw0
        rcases mem_nbrs.mp hw0 with ⟨u, huS, hadj⟩
        rcases (hdeg.2.2.2 u).mp hadj with rfl | rfl | rfl
        · exact hu0S huS
        · exact hno1 huS
        · exact hno2 huS
      rw [Finset.erase_eq_of_notMem hw0not]
  have hlift_mem_u1 : ∀ S' : Finset {u : U // u ≠ u₂}, ⟨u₁, hu12⟩ ∈ S' →
      let S : Finset U := insert u₂ (S'.image Subtype.val)
      (nbrs H S').card = (nbrs G S).card - 1 := by
    intro S' hu1S'
    dsimp only
    let S : Finset U := insert u₂ (S'.image Subtype.val)
    have himg : (nbrs H S').image Subtype.val = (nbrs G S).erase w₀ := by
      ext w
      simp only [Finset.mem_image, Finset.mem_erase, mem_nbrs]
      constructor
      · rintro ⟨⟨w', hw'⟩, ⟨⟨u, hu⟩, huS', hadj⟩, rfl⟩
        refine ⟨hw', ?_⟩
        by_cases hu1 : u = u₁
        · have hor : G'.adj u₁ w' ∨ G'.adj u₂ w' := by simpa [H, bicontractW, hu1] using hadj
          rcases hor with h1 | h2
          · exact ⟨u₁, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨u₁, hu12⟩, hu1S', rfl⟩), h1.1⟩
          · exact ⟨u₂, Finset.mem_insert_self u₂ _, h2.1⟩
        · have hG' : G'.adj u w' := by simpa [H, bicontractW, hu1] using hadj
          exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨u, hu⟩, huS', rfl⟩), hG'.1⟩
      · rintro ⟨hwne, u, huS, hadj⟩
        refine ⟨⟨w, hwne⟩, ?_, rfl⟩
        rcases Finset.mem_insert.mp huS with hu_eq | huImg
        · rw [hu_eq] at hadj
          refine ⟨⟨u₁, hu12⟩, hu1S', ?_⟩
          have hG' : G'.adj u₂ w := ⟨hadj, fun h ↦ hwne h.2⟩
          simpa [H, bicontractW] using Or.inr hG'
        · rcases Finset.mem_image.mp huImg with ⟨⟨u', hu'⟩, hu'S', rfl⟩
          refine ⟨⟨u', hu'⟩, hu'S', ?_⟩
          have hG' : G'.adj u' w := ⟨hadj, fun h ↦ hwne h.2⟩
          by_cases hu1 : u' = u₁
          · subst hu1; simpa [H, bicontractW] using Or.inl hG'
          · simpa [H, bicontractW, hu1] using hG'
    have hcard_img : (nbrs H S').card = ((nbrs G S).erase w₀).card := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hw0mem : w₀ ∈ nbrs G S :=
      mem_nbrs.mpr ⟨u₂, Finset.mem_insert_self u₂ _, (hdeg.2.2.2 u₂).mpr (Or.inr (Or.inr rfl))⟩
    rw [hcard_img, Finset.card_erase_of_mem hw0mem]
  constructor
  · intro hHb ⟨S, hStight, hu0S, hu1S, hu2S, hS3⟩
    let S' : Finset {u : U // u ≠ u₂} := Finset.univ.filter (fun x : {u : U // u ≠ u₂} ↦ x.val ∈ S)
    have hS'img : S'.image Subtype.val = S := by
      ext u
      simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hu; exact ⟨⟨u, fun h ↦ hu2S (h ▸ hu)⟩, hu, rfl⟩
    have hS'card : S'.card = S.card := by
      rw [← hS'img, Finset.card_image_of_injective _ Subtype.val_injective]
    have hu1S' : ⟨u₁, hu12⟩ ∉ S' := by
      simp [S', hu1S]
    have hN := hlift_not_u1 S' hu1S'
    dsimp only at hN
    rw [hS'img, if_pos hu0S, hStight.2.2] at hN
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by rw [hS'card]; exact Finset.card_pos.mpr hStight.1)
    have hS'le : S'.card + 2 ≤ Fintype.card {u : U // u ≠ u₂} := by rw [hS'card, hcardU']; omega
    have hHge : S'.card + 2 ≤ (nbrs H S').card := by
      simpa [nbrs] using hHb.2 S' hS'ne hS'le
    omega
  · intro hno
    refine ⟨hcardH, fun S' hS'ne hS'le ↦ ?_⟩
    by_cases hu1S' : ⟨u₁, hu12⟩ ∈ S'
    · let S : Finset U := insert u₂ (S'.image Subtype.val)
      have hN : (nbrs H S').card = (nbrs G S).card - 1 := hlift_mem_u1 S' hu1S'
      have hu2not : u₂ ∉ S'.image Subtype.val := by
        intro h; rcases Finset.mem_image.mp h with ⟨x, _, hxv⟩; exact x.prop hxv
      have hScard : S.card = S'.card + 1 := by
        rw [Finset.card_insert_of_notMem hu2not, Finset.card_image_of_injective _ Subtype.val_injective]
      have hSne : S.Nonempty := ⟨u₂, Finset.mem_insert_self u₂ _⟩
      have hS'le' : S'.card + 2 ≤ Fintype.card U - 1 := by rwa [hcardU'] at hS'le
      have hSle : S.card + 2 ≤ Fintype.card U := by omega
      have hGge : S.card + 2 ≤ (nbrs G S).card := by simpa [nbrs] using hb.2 S hSne hSle
      have : S'.card + 2 ≤ (nbrs H S').card := by omega
      simpa [nbrs] using this
    · let S : Finset U := S'.image Subtype.val
      have hN : (nbrs H S').card =
          if u₀ ∈ S then (nbrs G S).card - 1 else (nbrs G S).card := hlift_not_u1 S' hu1S'
      have hScard : S.card = S'.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hSne : S.Nonempty := hS'ne.image Subtype.val
      have hS'le' : S'.card + 2 ≤ Fintype.card U - 1 := by rwa [hcardU'] at hS'le
      have hS3 : S.card + 3 ≤ Fintype.card U := by omega
      have hGge : S.card + 2 ≤ (nbrs G S).card := by
        simpa [nbrs] using hb.2 S hSne (by omega)
      by_cases hu0S : u₀ ∈ S
      · rw [if_pos hu0S] at hN
        have hno1 : u₁ ∉ S := fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨x, hx, hxv⟩
          have hx' : x = ⟨u₁, hu12⟩ := Subtype.ext hxv
          exact hu1S' (hx' ▸ hx)
        have hno2 : u₂ ∉ S := fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨x, _, hxv⟩; exact x.prop hxv
        have hgt : S.card + 2 < (nbrs G S).card := by
          by_contra hle
          have heq : (nbrs G S).card = S.card + 2 := by omega
          exact hno ⟨S, ⟨hSne, by omega, heq⟩, hu0S, hno1, hno2, hS3⟩
        have : S'.card + 2 ≤ (nbrs H S').card := by omega
        simpa [nbrs] using this
      · rw [if_neg hu0S] at hN
        have : S'.card + 2 ≤ (nbrs H S').card := by omega
        simpa [nbrs] using this

/-- Corollary: if w₀ has degree 3 (neighbors u₀, u₁, u₂) in a brace G and no tight set S with
|S| + 3 ≤ |U| contains u₀ and avoids u₁, u₂, then (u₀, w₀) is a thin edge. -/
theorem isThinEdge_of_hasDegThreeW_of_no_small_tight {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {w₀ : W} {u₀ u₁ u₂ : U} (hdeg : HasDegThreeW G w₀ u₀ u₁ u₂)
    (hno : ¬ ∃ S : Finset U, IsTightSet G S ∧ u₀ ∈ S ∧ u₁ ∉ S ∧ u₂ ∉ S ∧
      S.card + 3 ≤ Fintype.card U) :
    IsThinEdge G u₀ w₀ := by
  have hadj : G.adj u₀ w₀ := (hdeg.2.2.2 u₀).mpr (Or.inl rfl)
  have hdeg2 := hasDegTwoW_deleteEdge_of_hasDegThreeW hdeg
  have hHb := (isBrace_bicontractW_deleteEdge_iff hb hdeg).mpr hno
  exact ⟨hadj, {u : U // u ≠ u₂}, {w : W // w ≠ w₀},
    inferInstance, inferInstance, inferInstance, inferInstance,
    bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂,
    BraceRetractStepAt.delBicontractW hadj hdeg2, hHb⟩

/-- Dual corollary: if u₀ has degree 3 (neighbors w₀, w₁, w₂) in a brace G and no dual-tight set
T ⊆ W with |T| + 3 ≤ |W| contains w₀ and avoids w₁, w₂, then (u₀, w₀) is a thin edge. -/
theorem isThinEdge_of_hasDegThreeU_of_no_small_tight {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {u₀ : U} {w₀ w₁ w₂ : W} (hdeg : HasDegThreeU G u₀ w₀ w₁ w₂)
    (hno : ¬ ∃ T : Finset W, IsTightSet G.dual T ∧ w₀ ∈ T ∧ w₁ ∉ T ∧ w₂ ∉ T ∧
      T.card + 3 ≤ Fintype.card W) :
    IsThinEdge G u₀ w₀ := by
  have hadj : G.adj u₀ w₀ := (hdeg.2.2.2 w₀).mpr (Or.inl rfl)
  have hdeg2 := hasDegTwoU_deleteEdge_of_hasDegThreeU hdeg
  have hdegDual : HasDegThreeW G.dual u₀ w₀ w₁ w₂ := hdeg
  have hHbDual : (bicontractW (deleteEdge G.dual w₀ u₀) u₀ w₁ w₂).IsBrace :=
    (isBrace_bicontractW_deleteEdge_iff (isBrace_dual hb) hdegDual).mpr hno
  have hHb : (bicontractU (deleteEdge G u₀ w₀) u₀ w₁ w₂).IsBrace := by
    have hdeq : (deleteEdge G u₀ w₀).dual = deleteEdge G.dual w₀ u₀ := by
      apply bipGraph_ext; intro w u; simp [BipGraph.dual, deleteEdge, and_comm]
    have hb' : (bicontractW (deleteEdge G u₀ w₀).dual u₀ w₁ w₂).IsBrace := by
      rwa [hdeq]
    exact isBrace_dual hb'
  exact ⟨hadj, {u : U // u ≠ u₀}, {w : W // w ≠ w₂},
    inferInstance, inferInstance, inferInstance, inferInstance,
    bicontractU (deleteEdge G u₀ w₀) u₀ w₁ w₂,
    BraceRetractStepAt.delBicontractU hadj hb.1 hdeg2, hHb⟩

/-- **Partial case of McCuaigThinEdgeDichotomy for all |U| ≥ 5:**
In any brace G, if u₀ ∈ U is universal (adjacent to every w ∈ W) and w₀ ∈ W has degree 3,
then (u₀, w₀) is a thin edge. -/
theorem isThinEdge_of_universal_u_of_hasDegThreeW {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {w₀ : W} {u₀ u₁ u₂ : U} (hdeg : HasDegThreeW G w₀ u₀ u₁ u₂)
    (huniv : ∀ w : W, G.adj u₀ w) :
    IsThinEdge G u₀ w₀ := by
  letI := G.decAdj
  refine isThinEdge_of_hasDegThreeW_of_no_small_tight hb hdeg ?_
  rintro ⟨S, hStight, hu0S, _, _, hS3⟩
  have hN : nbrs G S = Finset.univ := by
    ext w
    simp only [Finset.mem_univ, iff_true, mem_nbrs]
    exact ⟨u₀, hu0S, huniv w⟩
  have hcardN : (nbrs G S).card = Fintype.card W := by rw [hN, Finset.card_univ]
  have := hStight.2.2; have := hb.1
  omega

/-- **Double bicontraction criterion (McCuaig 2001) for an edge (u₀, w₀) with both endpoints
of degree 3:**
If G is a brace, w₀ has degree 3 (neighbors u₀, u₁, u₂), u₀ has degree 3 (neighbors w₀, w₁, w₂),
and no tight set S ⊆ U \ {u₀} of G with |S| + 3 ≤ |U| has both w₁, w₂ ∈ nbrs G S (when u₁, u₂ ∉ S)
or contains {u₁, u₂} with w₁, w₂ ∈ nbrs G S (when |S| + 2 ≤ |U|), then retracting (u₀, w₀) by
bicontracting both endpoints yields a brace, so IsThinEdge G u₀ w₀ holds. -/
theorem isThinEdge_of_hasDegThree_both {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {u₀ u₁ u₂ : U} {w₀ w₁ w₂ : W}
    (hdegW : HasDegThreeW G w₀ u₀ u₁ u₂)
    (hdegU : HasDegThreeU G u₀ w₀ w₁ w₂)
    (hno1 : ¬ ∃ S : Finset U, IsTightSet G S ∧ u₀ ∉ S ∧ u₁ ∉ S ∧ u₂ ∉ S ∧
      w₁ ∈ nbrs G S ∧ w₂ ∈ nbrs G S ∧ S.card + 4 ≤ Fintype.card U)
    (hno2 : ¬ ∃ S : Finset U, IsTightSet G S ∧ u₀ ∉ S ∧ u₁ ∈ S ∧ u₂ ∈ S ∧
      w₁ ∈ nbrs G S ∧ w₂ ∈ nbrs G S ∧ S.card + 3 ≤ Fintype.card U) :
    IsThinEdge G u₀ w₀ := by
  letI := G.decAdj
  have hadj : G.adj u₀ w₀ := (hdegW.2.2.2 u₀).mpr (Or.inl rfl)
  have hu01 : u₀ ≠ u₁ := hdegW.1
  have hu02 : u₀ ≠ u₂ := hdegW.2.1
  have hu12 : u₁ ≠ u₂ := hdegW.2.2.1
  have hw01 : w₀ ≠ w₁ := hdegU.1
  have hw02 : w₀ ≠ w₂ := hdegU.2.1
  have hw12 : w₁ ≠ w₂ := hdegU.2.2.1
  let G' := deleteEdge G u₀ w₀
  let G₁ := bicontractW G' w₀ u₁ u₂
  let w₁' : {w : W // w ≠ w₀} := ⟨w₁, hw01.symm⟩
  let w₂' : {w : W // w ≠ w₀} := ⟨w₂, hw02.symm⟩
  have hdegW2 : HasDegTwoW G' w₀ u₁ u₂ := hasDegTwoW_deleteEdge_of_hasDegThreeW hdegW
  have hdegU2 : HasDegTwoU G₁ ⟨u₀, hu02⟩ w₁' w₂' := by
    refine ⟨fun h ↦ hw12 (congrArg Subtype.val h), fun w ↦ ?_⟩
    change G₁.adj ⟨u₀, hu02⟩ w ↔ w = w₁' ∨ w = w₂'
    have hadj_iff : G₁.adj ⟨u₀, hu02⟩ w ↔ G.adj u₀ w.val ∧ ¬ (u₀ = u₀ ∧ w.val = w₀) := by
      simp [G₁, bicontractW, hu01, G', deleteEdge]
    rw [hadj_iff, hdegU.2.2.2 w.val]
    constructor
    · rintro ⟨hw | hw | hw, _⟩
      · exact (w.prop hw).elim
      · exact Or.inl (Subtype.ext hw)
      · exact Or.inr (Subtype.ext hw)
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), fun h ↦ hw01 h.2.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), fun h ↦ hw02 h.2.symm⟩
  let H := bicontractU G₁ ⟨u₀, hu02⟩ w₁' w₂'
  have hcardH : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu02⟩} =
      Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_subtype_eq, hb.1]
  have hcardU2 : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu02⟩} = Fintype.card U - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  let embU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu02⟩} ↪ U :=
    ⟨fun x ↦ x.val.val, fun a b h ↦ Subtype.ext (Subtype.ext h)⟩
  let embW : {w : {w : W // w ≠ w₀} // w ≠ w₂'} ↪ W :=
    ⟨fun y ↦ y.val.val, fun a b h ↦ Subtype.ext (Subtype.ext h)⟩
  have hHb : H.IsBrace := by
    refine ⟨hcardH, fun S'' hS''ne hS''le ↦ ?_⟩
    have hu1_mem : (⟨⟨u₁, hu12⟩, fun h ↦ hu01 (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu02⟩}) ∈ S'' ∨
        (⟨⟨u₁, hu12⟩, fun h ↦ hu01 (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu02⟩}) ∉ S'' := em _
    rcases hu1_mem with hu1in | hu1out
    · -- Case 2: u₁ ∈ S''. Lift to S = insert u₂ (S''.map embU)
      let S : Finset U := insert u₂ (S''.map embU)
      have hu2not : u₂ ∉ S''.map embU := by
        intro h; rcases Finset.mem_map.mp h with ⟨x, _, hxv⟩; exact x.val.prop hxv
      have hScard : S.card = S''.card + 1 := by
        rw [Finset.card_insert_of_notMem hu2not, Finset.card_map]
      have hu0not : u₀ ∉ S := by
        intro h; rcases Finset.mem_insert.mp h with h1 | h2
        · exact hu02 h1
        · rcases Finset.mem_map.mp h2 with ⟨x, _, hxv⟩
          exact x.prop (Subtype.ext hxv)
      have hu1S : u₁ ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨⟨⟨u₁, hu12⟩, fun h ↦ hu01 (congrArg Subtype.val h).symm⟩, hu1in, rfl⟩)
      have hu2S : u₂ ∈ S := Finset.mem_insert_self u₂ _
      -- Compare nbrs H S'' (mapped via embW) with (nbrs G S) \ {w₀, w₂}
      have hsub_compl : ((nbrs G S).erase w₀).erase w₂ ⊆ (nbrs H S'').map embW := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hw2ne, hw'⟩
        rcases Finset.mem_erase.mp hw' with ⟨hw0ne, hwN⟩
        rcases mem_nbrs.mp hwN with ⟨u, huS, hadj_uw⟩
        have hw'2ne : (⟨w, hw0ne⟩ : {w : W // w ≠ w₀}) ≠ w₂' := fun h ↦ hw2ne (congrArg Subtype.val h)
        refine Finset.mem_map.mpr ⟨⟨⟨w, hw0ne⟩, hw'2ne⟩, ?_, rfl⟩
        rw [mem_nbrs]
        rcases Finset.mem_insert.mp huS with hu_eq | huMap
        · rw [hu_eq] at hadj_uw
          refine ⟨⟨⟨u₁, hu12⟩, fun h ↦ hu01 (congrArg Subtype.val h).symm⟩, hu1in, ?_⟩
          have hG' : G'.adj u₂ w := ⟨hadj_uw, fun h ↦ hw0ne h.2⟩
          have hG1 : G₁.adj ⟨u₁, hu12⟩ ⟨w, hw0ne⟩ := by simpa [G₁, bicontractW] using Or.inr hG'
          by_cases hw1 : (⟨w, hw0ne⟩ : {w : W // w ≠ w₀}) = w₁'
          · simpa [H, bicontractU, BipGraph.dual, bicontractW, hw1] using Or.inl hG1
          · simpa [H, bicontractU, BipGraph.dual, bicontractW, hw1] using hG1
        · rcases Finset.mem_map.mp huMap with ⟨x, hxS'', rfl⟩
          refine ⟨x, hxS'', ?_⟩
          have hG' : G'.adj x.val.val w := ⟨hadj_uw, fun h ↦ hw0ne h.2⟩
          have hG1 : G₁.adj x.val ⟨w, hw0ne⟩ := by
            by_cases hx1 : x.val.val = u₁
            · simpa [G₁, bicontractW, hx1] using Or.inl (hx1 ▸ hG')
            · simpa [G₁, bicontractW, hx1] using hG'
          by_cases hw1 : (⟨w, hw0ne⟩ : {w : W // w ≠ w₀}) = w₁'
          · simpa [H, bicontractU, BipGraph.dual, bicontractW, hw1] using Or.inl hG1
          · simpa [H, bicontractU, BipGraph.dual, bicontractW, hw1] using hG1
      have hw0mem : w₀ ∈ nbrs G S :=
        mem_nbrs.mpr ⟨u₂, hu2S, (hdegW.2.2.2 u₂).mpr (Or.inr (Or.inr rfl))⟩
      have hSne : S.Nonempty := ⟨u₂, hu2S⟩
      have hUge2 : 2 ≤ Fintype.card U := by
        have h1 : ({u₀, u₂} : Finset U).card ≤ Fintype.card U := Finset.card_le_univ _
        rw [Finset.card_pair hu02] at h1; exact h1
      have hS3 : S.card + 3 ≤ Fintype.card U := by rw [hScard]; rw [hcardU2] at hS''le; omega
      have hGge : S.card + 2 ≤ (nbrs G S).card := by simpa [nbrs] using hb.2 S hSne (by omega)
      have hcard_le : (((nbrs G S).erase w₀).erase w₂).card ≤ (nbrs H S'').card := by
        have := Finset.card_le_card hsub_compl
        rwa [Finset.card_map] at this
      by_cases hw2mem : w₂ ∈ nbrs G S
      · by_cases hw1mem : w₁ ∈ nbrs G S
        · -- Both w₁, w₂ ∈ nbrs G S: by hno2, S is not tight, so |nbrs G S| ≥ |S| + 3
          have hgt : S.card + 2 < (nbrs G S).card := by
            by_contra hle
            exact hno2 ⟨S, ⟨hSne, by omega, by omega⟩, hu0not, hu1S, hu2S, hw1mem, hw2mem, hS3⟩
          have hw2er : w₂ ∈ (nbrs G S).erase w₀ := Finset.mem_erase.mpr ⟨hw02.symm, hw2mem⟩
          rw [Finset.card_erase_of_mem hw2er, Finset.card_erase_of_mem hw0mem] at hcard_le
          have : S''.card + 2 ≤ (nbrs H S'').card := by omega
          simpa [nbrs] using this
        · -- w₂ ∈ nbrs G S, w₁ ∉ nbrs G S: w₁' IS in nbrs H S'' (via w₂)!
          have hw1'_in : (⟨w₁', fun h ↦ hw12 (congrArg Subtype.val h)⟩ :
              {w : {w : W // w ≠ w₀} // w ≠ w₂'}) ∈ nbrs H S'' := by
            rcases mem_nbrs.mp hw2mem with ⟨u, huS, hadj_uw2⟩
            rw [mem_nbrs]
            rcases Finset.mem_insert.mp huS with hu_eq | huMap
            · rw [hu_eq] at hadj_uw2
              refine ⟨⟨⟨u₁, hu12⟩, fun h ↦ hu01 (congrArg Subtype.val h).symm⟩, hu1in, ?_⟩
              have hG' : G'.adj u₂ w₂ := ⟨hadj_uw2, fun h ↦ hw02 h.2.symm⟩
              have hG1 : G₁.adj ⟨u₁, hu12⟩ w₂' := by simpa [G₁, bicontractW] using Or.inr hG'
              simpa [H, bicontractU, BipGraph.dual, bicontractW] using Or.inr hG1
            · rcases Finset.mem_map.mp huMap with ⟨x, hxS'', rfl⟩
              refine ⟨x, hxS'', ?_⟩
              have hG' : G'.adj x.val.val w₂ := ⟨hadj_uw2, fun h ↦ hw02 h.2.symm⟩
              have hG1 : G₁.adj x.val w₂' := by
                by_cases hx1 : x.val.val = u₁
                · simpa [G₁, bicontractW, hx1] using Or.inl (hx1 ▸ hG')
                · simpa [G₁, bicontractW, hx1] using hG'
              simpa [H, bicontractU, BipGraph.dual, bicontractW] using Or.inr hG1
          have hsub_ins : insert w₁ (((nbrs G S).erase w₀).erase w₂) ⊆ (nbrs H S'').map embW := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_map.mpr ⟨⟨w₁', fun h ↦ hw12 (congrArg Subtype.val h)⟩, hw1'_in, rfl⟩
            · exact hsub_compl hw'
          have hw1not_er : w₁ ∉ ((nbrs G S).erase w₀).erase w₂ := fun h ↦
            hw1mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
          have hcard_ins := Finset.card_le_card hsub_ins
          rw [Finset.card_insert_of_notMem hw1not_er, Finset.card_map] at hcard_ins
          have hw2er : w₂ ∈ (nbrs G S).erase w₀ := Finset.mem_erase.mpr ⟨hw02.symm, hw2mem⟩
          rw [Finset.card_erase_of_mem hw2er, Finset.card_erase_of_mem hw0mem] at hcard_ins
          have : S''.card + 2 ≤ (nbrs H S'').card := by omega
          simpa [nbrs] using this
      · -- w₂ ∉ nbrs G S
        have hw2not_er : w₂ ∉ (nbrs G S).erase w₀ := fun h ↦ hw2mem (Finset.mem_of_mem_erase h)
        rw [Finset.erase_eq_of_notMem hw2not_er, Finset.card_erase_of_mem hw0mem] at hcard_le
        have : S''.card + 2 ≤ (nbrs H S'').card := by omega
        simpa [nbrs] using this
    · -- Case 1: u₁ ∉ S''. Lift to S = S''.map embU (so u₀, u₁, u₂ ∉ S and w₀ ∉ nbrs G S)
      let S : Finset U := S''.map embU
      have hScard : S.card = S''.card := Finset.card_map embU
      have hu0not : u₀ ∉ S := by
        intro h; rcases Finset.mem_map.mp h with ⟨x, _, hxv⟩; exact x.prop (Subtype.ext hxv)
      have hu1not : u₁ ∉ S := by
        intro h; rcases Finset.mem_map.mp h with ⟨x, hxS'', hxv⟩
        have hx' : x = ⟨⟨u₁, hu12⟩, fun h ↦ hu01 (congrArg Subtype.val h).symm⟩ :=
          Subtype.ext (Subtype.ext hxv)
        exact hu1out (hx' ▸ hxS'')
      have hu2not : u₂ ∉ S := by
        intro h; rcases Finset.mem_map.mp h with ⟨x, _, hxv⟩; exact x.val.prop hxv
      have hw0not : w₀ ∉ nbrs G S := by
        intro h; rcases mem_nbrs.mp h with ⟨u, huS, hadj_uw0⟩
        rcases (hdegW.2.2.2 u).mp hadj_uw0 with rfl | rfl | rfl
        · exact hu0not huS
        · exact hu1not huS
        · exact hu2not huS
      have hsub_compl : (nbrs G S).erase w₂ ⊆ (nbrs H S'').map embW := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hw2ne, hwN⟩
        have hw0ne : w ≠ w₀ := fun h ↦ hw0not (h ▸ hwN)
        rcases mem_nbrs.mp hwN with ⟨u, huS, hadj_uw⟩
        rcases Finset.mem_map.mp huS with ⟨x, hxS'', rfl⟩
        have hw'2ne : (⟨w, hw0ne⟩ : {w : W // w ≠ w₀}) ≠ w₂' := fun h ↦ hw2ne (congrArg Subtype.val h)
        refine Finset.mem_map.mpr ⟨⟨⟨w, hw0ne⟩, hw'2ne⟩, ?_, rfl⟩
        rw [mem_nbrs]
        refine ⟨x, hxS'', ?_⟩
        have hx1 : x.val.val ≠ u₁ := fun h ↦ hu1not (Finset.mem_map.mpr ⟨x, hxS'', h⟩)
        have hG' : G'.adj x.val.val w := ⟨hadj_uw, fun h ↦ hw0ne h.2⟩
        have hG1 : G₁.adj x.val ⟨w, hw0ne⟩ := by simpa [G₁, bicontractW, hx1] using hG'
        by_cases hw1 : (⟨w, hw0ne⟩ : {w : W // w ≠ w₀}) = w₁'
        · simpa [H, bicontractU, BipGraph.dual, bicontractW, hw1] using Or.inl hG1
        · simpa [H, bicontractU, BipGraph.dual, bicontractW, hw1] using hG1
      have hSne : S.Nonempty := hS''ne.map (f := embU)
      have hUge2 : 2 ≤ Fintype.card U := by
        have h1 : ({u₀, u₂} : Finset U).card ≤ Fintype.card U := Finset.card_le_univ _
        rw [Finset.card_pair hu02] at h1; exact h1
      have hS4 : S.card + 4 ≤ Fintype.card U := by rw [hScard]; rw [hcardU2] at hS''le; omega
      have hGge : S.card + 2 ≤ (nbrs G S).card := by simpa [nbrs] using hb.2 S hSne (by omega)
      have hcard_le : ((nbrs G S).erase w₂).card ≤ (nbrs H S'').card := by
        have := Finset.card_le_card hsub_compl
        rwa [Finset.card_map] at this
      by_cases hw2mem : w₂ ∈ nbrs G S
      · by_cases hw1mem : w₁ ∈ nbrs G S
        · have hgt : S.card + 2 < (nbrs G S).card := by
            by_contra hle
            exact hno1 ⟨S, ⟨hSne, by omega, by omega⟩, hu0not, hu1not, hu2not, hw1mem, hw2mem, hS4⟩
          rw [Finset.card_erase_of_mem hw2mem] at hcard_le
          have : S''.card + 2 ≤ (nbrs H S'').card := by omega
          simpa [nbrs] using this
        · have hw1'_in : (⟨w₁', fun h ↦ hw12 (congrArg Subtype.val h)⟩ :
              {w : {w : W // w ≠ w₀} // w ≠ w₂'}) ∈ nbrs H S'' := by
            rcases mem_nbrs.mp hw2mem with ⟨u, huS, hadj_uw2⟩
            rcases Finset.mem_map.mp huS with ⟨x, hxS'', rfl⟩
            rw [mem_nbrs]
            refine ⟨x, hxS'', ?_⟩
            have hx1 : x.val.val ≠ u₁ := fun h ↦ hu1not (Finset.mem_map.mpr ⟨x, hxS'', h⟩)
            have hG' : G'.adj x.val.val w₂ := ⟨hadj_uw2, fun h ↦ hw02 h.2.symm⟩
            have hG1 : G₁.adj x.val w₂' := by simpa [G₁, bicontractW, hx1] using hG'
            simpa [H, bicontractU, BipGraph.dual, bicontractW] using Or.inr hG1
          have hsub_ins : insert w₁ ((nbrs G S).erase w₂) ⊆ (nbrs H S'').map embW := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_map.mpr ⟨⟨w₁', fun h ↦ hw12 (congrArg Subtype.val h)⟩, hw1'_in, rfl⟩
            · exact hsub_compl hw'
          have hw1not_er : w₁ ∉ (nbrs G S).erase w₂ := fun h ↦ hw1mem (Finset.mem_of_mem_erase h)
          have hcard_ins := Finset.card_le_card hsub_ins
          rw [Finset.card_insert_of_notMem hw1not_er, Finset.card_map,
              Finset.card_erase_of_mem hw2mem] at hcard_ins
          have : S''.card + 2 ≤ (nbrs H S'').card := by omega
          simpa [nbrs] using this
      · rw [Finset.erase_eq_of_notMem hw2mem] at hcard_le
        have : S''.card + 2 ≤ (nbrs H S'').card := by omega
        simpa [nbrs] using this
  exact ⟨hadj,
    {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu02⟩},
    {w : {w : W // w ≠ w₀} // w ≠ w₂'},
    inferInstance, inferInstance, inferInstance, inferInstance,
    H, BraceRetractStepAt.delBicontractBoth hadj hb.1 hdegW2 hu02 w₁' w₂' hdegU2, hHb⟩

/-! ### 10. D3-5: Duality of minimality, degree-3 existence at |U| = 5, and cubic |U| = 5 classification -/

/-- Duality preserves IsRemovableEdge. -/
theorem isRemovableEdge_dual {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W} :
    IsRemovableEdge G u₀ w₀ ↔ IsRemovableEdge G.dual w₀ u₀ := by
  have hdeq : (deleteEdge G u₀ w₀).dual = deleteEdge G.dual w₀ u₀ := by
    apply bipGraph_ext; intro w u; simp [BipGraph.dual, deleteEdge, and_comm]
  constructor
  · rintro ⟨hadj, hb⟩
    refine ⟨hadj, ?_⟩
    rw [← hdeq]
    exact isBrace_dual hb
  · rintro ⟨hadj, hb⟩
    refine ⟨hadj, ?_⟩
    rw [← hdeq] at hb
    have := isBrace_dual hb
    simpa [BipGraph.dual] using this

/-- Duality preserves IsBraceMinimal. -/
theorem isBraceMinimal_dual {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} :
    IsBraceMinimal G ↔ IsBraceMinimal G.dual := by
  constructor
  · rintro ⟨hb, hmin⟩
    exact ⟨isBrace_dual hb, fun w u hr ↦ hmin u w (isRemovableEdge_dual.mpr hr)⟩
  · rintro ⟨hb, hmin⟩
    have hb' : G.IsBrace := by simpa [BipGraph.dual] using isBrace_dual hb
    exact ⟨hb', fun u w hr ↦ hmin w u (isRemovableEdge_dual.mp hr)⟩

/-- In any brace with 3 ≤ |U|, every vertex u ∈ U has degree at least 3. -/
theorem three_le_degU_of_isBrace {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) (u : U) :
    letI := G.decAdj
    3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
  letI := G.decAdj
  have h := hb.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
  have heq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
      Finset.univ.filter (fun w : W ↦ G.adj u w) := by ext w; simp
  rw [heq] at h
  simpa using h

/-- In any brace with 3 ≤ |U|, every vertex w ∈ W has degree at least 3. -/
theorem three_le_degW_of_isBrace {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) (w : W) :
    letI := G.decAdj
    3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
  letI := G.decAdj
  have h3W : 3 ≤ Fintype.card W := by rw [← hb.1]; exact h3
  have h := (isBrace_dual hb).2 {w} (Finset.singleton_nonempty w) (by simp; omega)
  have heq : (Finset.univ.filter (fun u : U ↦ ∃ y ∈ ({w} : Finset W), G.dual.adj y u)) =
      Finset.univ.filter (fun u : U ↦ G.adj u w) := by ext u; simp [BipGraph.dual]
  rw [heq] at h
  simpa using h

/-- In any brace with 4 ≤ |U|, an edge between two universal vertices (deg = |W| and deg = |U|)
is always removable. -/
theorem isRemovableEdge_of_universal_both {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h4 : 4 ≤ Fintype.card U) {u₀ : U} {w₀ : W}
    (hu₀ : ∀ w : W, G.adj u₀ w) (hw₀ : ∀ u : U, G.adj u w₀) :
    IsRemovableEdge G u₀ w₀ := by
  letI := G.decAdj
  refine (isRemovableEdge_iff_no_blocking_tightSet hb (hu₀ w₀)).mpr ?_
  rintro S ⟨hStight, hu0S, huniq⟩
  by_cases hS1 : S.card = 1
  · rcases Finset.card_eq_one.mp hS1 with ⟨u, hSu⟩
    subst hSu
    have hu : u₀ = u := Finset.mem_singleton.mp hu0S
    subst hu
    have hN : nbrs G {u₀} = Finset.univ := by
      ext w; simp only [Finset.mem_univ, iff_true, mem_nbrs]
      exact ⟨u₀, Finset.mem_singleton_self u₀, hu₀ w⟩
    have hcardN : (nbrs G {u₀}).card = Fintype.card W := by rw [hN, Finset.card_univ]
    have htight := hStight.2.2
    have hUW := hb.1
    rw [Finset.card_singleton] at htight
    omega
  · have hSge2 : 2 ≤ S.card := by
      have := Finset.card_pos.mpr hStight.1; omega
    have hex : ∃ u ∈ S, u ≠ u₀ := by
      by_contra hno; push Not at hno
      have hsub : S ⊆ {u₀} := fun u hu ↦ Finset.mem_singleton.mpr (hno u hu)
      have := Finset.card_le_card hsub; simp at this; omega
    rcases hex with ⟨u, huS, hune⟩
    exact huniq u huS hune (hw₀ u)

/-- No brace-minimal brace with 4 ≤ |U| has universal vertices on both sides. -/
theorem not_universal_both_of_isBraceMinimal {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hmin : IsBraceMinimal G)
    (h4 : 4 ≤ Fintype.card U) :
    ¬ ((∃ u₀ : U, ∀ w : W, G.adj u₀ w) ∧ (∃ w₀ : W, ∀ u : U, G.adj u w₀)) := by
  rintro ⟨⟨u₀, hu₀⟩, ⟨w₀, hw₀⟩⟩
  exact hmin.2 u₀ w₀ (isRemovableEdge_of_universal_both hmin.1 h4 hu₀ hw₀)

/-- If S is a blocking tight set for (u₀, w₀) and w₀ has degree at least d,
then |S| + d ≤ |U| + 1. In particular, deg(w₀) ≥ 4 forces |S| + 3 ≤ |U|. -/
theorem card_blocking_tightSet_le_of_degW_ge {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W}
    {S : Finset U} (hblk : IsBlockingTightSet G u₀ w₀ S) {d : ℕ}
    (hd : letI := G.decAdj; d ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card) :
    S.card + d ≤ Fintype.card U + 1 := by
  letI := G.decAdj
  let NW : Finset U := Finset.univ.filter (fun u : U ↦ G.adj u w₀)
  have hsub : NW.erase u₀ ⊆ Finset.univ \ S := by
    intro u hu
    rcases Finset.mem_erase.mp hu with ⟨hune, huNW⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS ↦ ?_⟩
    exact hblk.2.2 u huS hune (Finset.mem_filter.mp huNW).2
  have hle := Finset.card_le_card hsub
  have her : NW.card - 1 ≤ (NW.erase u₀).card := Finset.pred_card_le_card_erase
  have hScompl : (Finset.univ \ S).card + S.card = Fintype.card U := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hd' : d ≤ NW.card := hd
  omega

/-- **Unconditional degree-3 existence in brace-minimal graphs at |U| = 5:**
Every brace-minimal bipartite brace G with |U| = 5 has at least one vertex of degree 3
(either in U or in W). -/
theorem exists_degThree_of_isBraceMinimal_card_five {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5) :
    letI := G.decAdj
    (∃ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3) ∨
    (∃ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) := by
  letI := G.decAdj
  by_contra hno
  push Not at hno
  rcases hno with ⟨hnoU, hnoW⟩
  have hdegU4 : ∀ u : U, 4 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    intro u
    have h3 := three_le_degU_of_isBrace hmin.1 (by omega) u
    have hne := hnoU u; omega
  have hdegW4 : ∀ w : W, 4 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
    intro w
    have h3 := three_le_degW_of_isBrace hmin.1 (by omega) w
    have hne := hnoW w; omega
  -- Every edge has a blocking tight set T with |T| ≤ 2; since deg(u) ≥ 4, |T| ≠ 1, so |T| = 2.
  have hblk_card2 : ∀ u₀ : U, ∀ w₀ : W, G.adj u₀ w₀ →
      ∃ T : Finset U, IsBlockingTightSet G u₀ w₀ T ∧ T.card = 2 := by
    intro u₀ w₀ hadj
    rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 hadj).mp (hmin.2 u₀ w₀) with ⟨T, hT⟩
    have hle : T.card + 4 ≤ Fintype.card U + 1 :=
      card_blocking_tightSet_le_of_degW_ge hT (hdegW4 w₀)
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT.1.1
    have hne1 : T.card ≠ 1 := by
      intro h1
      rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
      have hN : (nbrs G {u}).card = 3 := by simpa using hT.1.2.2
      have hEq : nbrs G {u} = Finset.univ.filter (fun w : W ↦ G.adj u w) := by
        ext w; simp [mem_nbrs]
      rw [hEq] at hN
      have := hdegU4 u; omega
    exact ⟨T, hT, by omega⟩
  -- Pick any edge to obtain a tight set S of cardinality 2.
  have hU_ne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  rcases hU_ne with ⟨u_init⟩
  have hdeg_pos : 0 < (Finset.univ.filter (fun w : W ↦ G.adj u_init w)).card := by
    have := hdegU4 u_init; omega
  rcases Finset.card_pos.mp hdeg_pos with ⟨w_init, hw_init⟩
  rcases hblk_card2 u_init w_init (Finset.mem_filter.mp hw_init).2 with ⟨S, hSblk, hScard⟩
  -- Double count edges between S (|S| = 2) and nbrs G S (|nbrs G S| = 4):
  -- sum_{u ∈ S} deg(u) ≥ 8 > 4, so some w₀ ∈ nbrs G S has two distinct neighbors u₀, u₁ ∈ S.
  have hS_edges : 8 ≤ ∑ u ∈ S, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    have h1 : ∑ u ∈ S, 4 ≤ ∑ u ∈ S, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card :=
      Finset.sum_le_sum (fun u _ ↦ hdegU4 u)
    simpa [hScard] using h1
  have hsum_swap : ∑ u ∈ S, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card =
      ∑ w ∈ nbrs G S, (S.filter (fun u : U ↦ G.adj u w)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_subset (Finset.subset_univ (nbrs G S)) ?_).symm
    intro w _ hw_not
    refine Finset.sum_eq_zero (fun u huS ↦ ?_)
    have : ¬ G.adj u w := fun hadj ↦ hw_not (mem_nbrs.mpr ⟨u, huS, hadj⟩)
    simp [this]
  have hex_w0 : ∃ w₀ ∈ nbrs G S, 2 ≤ (S.filter (fun u : U ↦ G.adj u w₀)).card := by
    by_contra hno_w; push Not at hno_w
    have hle4 : ∑ w ∈ nbrs G S, (S.filter (fun u : U ↦ G.adj u w)).card ≤ 4 := by
      have h1 : ∑ w ∈ nbrs G S, (S.filter (fun u : U ↦ G.adj u w)).card ≤
          ∑ w ∈ nbrs G S, 1 := Finset.sum_le_sum (fun w hw ↦ by have := hno_w w hw; omega)
      have hN4 : (nbrs G S).card = 4 := by have := hSblk.1.2.2; omega
      simpa [hN4] using h1
    omega
  rcases hex_w0 with ⟨w₀, _, hw0_ge2⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun u : U ↦ G.adj u w₀)).card) with
    ⟨u₀, hu0f, u₁, hu1f, hu01⟩
  have hu0S : u₀ ∈ S := (Finset.mem_filter.mp hu0f).1
  have hu0adj : G.adj u₀ w₀ := (Finset.mem_filter.mp hu0f).2
  have hu1S : u₁ ∈ S := (Finset.mem_filter.mp hu1f).1
  have hu1adj : G.adj u₁ w₀ := (Finset.mem_filter.mp hu1f).2
  -- Blocking tight set T for (u₀, w₀) has |T| = 2, u₀ ∈ S ∩ T, and u₁ ∉ T.
  rcases hblk_card2 u₀ w₀ hu0adj with ⟨T, hTblk, hTcard⟩
  have hu1notT : u₁ ∉ T := fun hu1T ↦ hTblk.2.2 u₁ hu1T hu01.symm hu1adj
  have hinter_ne : (S ∩ T).Nonempty := ⟨u₀, Finset.mem_inter.mpr ⟨hu0S, hTblk.2.1⟩⟩
  have hinter_card : (S ∩ T).card = 1 := by
    have hsub : S ∩ T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun heq ↦ hu1notT (Finset.mem_inter.mp (heq ▸ hu1S)).2⟩
    have hlt := Finset.card_lt_card hsub
    have hpos := Finset.card_pos.mpr hinter_ne
    omega
  have hunion_le : (S ∪ T).card + 2 ≤ Fintype.card U := by
    have := Finset.card_union_add_card_inter S T
    omega
  -- Uncrossing gives IsTightSet G (S ∩ T), contradicting deg(u₀) ≥ 4!
  have hunc := (isTightSet_inter_and_union hmin.1 hSblk.1 hTblk.1 hinter_ne hunion_le).1
  rcases Finset.card_eq_one.mp hinter_card with ⟨u, huEq⟩
  have hN3 : (nbrs G {u}).card = 3 := by
    have := hunc.2.2; rw [huEq] at this; simpa using this
  have hEq : nbrs G {u} = Finset.univ.filter (fun w : W ↦ G.adj u w) := by
    ext w; simp [mem_nbrs]
  rw [hEq] at hN3
  have := hdegU4 u; omega

/-- Helper: in a 3-regular brace on |U| = |W| = 5, every vertex has exactly 2 non-neighbors,
and the complement graph has no 4-cycle. -/
private lemma no_c4_compl_of_isBrace_card_five {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h5 : Fintype.card U = 5) {u₁ u₂ : U} {w₁ w₂ : W}
    (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂)
    (h11 : ¬ G.adj u₁ w₁) (h12 : ¬ G.adj u₁ w₂)
    (h21 : ¬ G.adj u₂ w₁) (h22 : ¬ G.adj u₂ w₂) : False := by
  letI := G.decAdj
  have hW5 : Fintype.card W = 5 := by rw [← hb.1, h5]
  have hNge : 4 ≤ (nbrs G {u₁, u₂}).card := by
    have h := hb.2 {u₁, u₂} (by simp) (by rw [Finset.card_pair hu, h5]; decide)
    rw [Finset.card_pair hu] at h
    simpa [nbrs] using h
  have hsub : nbrs G {u₁, u₂} ⊆ Finset.univ \ {w₁, w₂} := by
    intro w hwN
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hww ↦ ?_⟩
    rcases mem_nbrs.mp hwN with ⟨u, huS, hadj⟩
    rcases Finset.mem_insert.mp huS with rfl | hu2
    · rcases Finset.mem_insert.mp hww with rfl | hw2
      · exact h11 hadj
      · rw [Finset.mem_singleton.mp hw2] at hadj; exact h12 hadj
    · rw [Finset.mem_singleton.mp hu2] at hadj
      rcases Finset.mem_insert.mp hww with rfl | hw2
      · exact h21 hadj
      · rw [Finset.mem_singleton.mp hw2] at hadj; exact h22 hadj
  have hle := Finset.card_le_card hsub
  have hcompl : (Finset.univ \ ({w₁, w₂} : Finset W)).card + ({w₁, w₂} : Finset W).card = 5 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({w₁, w₂} : Finset W))
    simpa [hW5] using this
  rw [Finset.card_pair hw] at hcompl
  omega

/-- **Unconditional classification of 3-regular braces at |U| = 5:**
Every 3-regular bipartite brace G with |U| = 5 is isomorphic to mobiusLadder 5. -/
theorem iso_mobiusLadder_five_of_cubic_isBrace {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h5 : Fintype.card U = 5)
    (hdegU : letI := G.decAdj; ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) :
    Nonempty (BipGraph.Iso (mobiusLadder 5 (by decide)) G) := by
  letI := G.decAdj
  have hW5 : Fintype.card W = 5 := by rw [← hb.1, h5]
  -- Every u ∈ U has exactly 2 non-neighbors in W, and every w ∈ W has exactly 2 non-neighbors in U.
  have hcomplU : ∀ u : U, (Finset.univ.filter (fun w : W ↦ ¬ G.adj u w)).card = 2 := by
    intro u
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun w : W ↦ G.adj u w)
    rw [hdegU u, Finset.card_univ, hW5] at hsum; omega
  have hcomplW : ∀ w : W, (Finset.univ.filter (fun u : U ↦ ¬ G.adj u w)).card = 2 := by
    intro w
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
      (p := fun u : U ↦ G.adj u w)
    rw [hdegW w, Finset.card_univ, h5] at hsum; omega
  have hotherW : ∀ u : U, ∀ w : W, ¬ G.adj u w →
      ∃ w' : W, w' ≠ w ∧ ¬ G.adj u w' ∧ ∀ w'' : W, ¬ G.adj u w'' ↔ w'' = w ∨ w'' = w' := by
    intro u w hnw
    rcases Finset.card_eq_two.mp (hcomplU u) with ⟨a, b, hab, heq⟩
    have hmem : ∀ x : W, ¬ G.adj u x ↔ x = a ∨ x = b := by
      intro x
      have : x ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj u w) ↔ x = a ∨ x = b := by
        rw [heq]; simp
      simpa using this
    rcases (hmem w).mp hnw with rfl | rfl
    · exact ⟨b, hab.symm, (hmem b).mpr (Or.inr rfl), hmem⟩
    · exact ⟨a, hab, (hmem a).mpr (Or.inl rfl), fun x ↦ by rw [hmem x, or_comm]⟩
  have hotherU : ∀ w : W, ∀ u : U, ¬ G.adj u w →
      ∃ u' : U, u' ≠ u ∧ ¬ G.adj u' w ∧ ∀ u'' : U, ¬ G.adj u'' w ↔ u'' = u ∨ u'' = u' := by
    intro w u hnw
    rcases Finset.card_eq_two.mp (hcomplW w) with ⟨a, b, hab, heq⟩
    have hmem : ∀ x : U, ¬ G.adj x w ↔ x = a ∨ x = b := by
      intro x
      have : x ∈ Finset.univ.filter (fun u : U ↦ ¬ G.adj u w) ↔ x = a ∨ x = b := by
        rw [heq]; simp
      simpa using this
    rcases (hmem u).mp hnw with rfl | rfl
    · exact ⟨b, hab.symm, (hmem b).mpr (Or.inr rfl), hmem⟩
    · exact ⟨a, hab, (hmem a).mpr (Or.inl rfl), fun x ↦ by rw [hmem x, or_comm]⟩
  -- Walk the 10-cycle in the complement graph: u₀ - w₀ - u₁ - w₁ - u₂ - w₂ - u₃ - w₃ - u₄ - w₄ - u₀
  have hU_ne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  rcases hU_ne with ⟨u₀⟩
  rcases Finset.card_eq_two.mp (hcomplU u₀) with ⟨w₀, w₄, hw04, hU0set⟩
  have hU0 : ∀ w : W, ¬ G.adj u₀ w ↔ w = w₀ ∨ w = w₄ := by
    intro w; have : w ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj u₀ w) ↔ w = w₀ ∨ w = w₄ := by
      rw [hU0set]; simp
    simpa using this
  have h00 : ¬ G.adj u₀ w₀ := (hU0 w₀).mpr (Or.inl rfl)
  have h04 : ¬ G.adj u₀ w₄ := (hU0 w₄).mpr (Or.inr rfl)
  rcases hotherU w₀ u₀ h00 with ⟨u₁, hu10, h10, hW0⟩
  rcases hotherW u₁ w₀ h10 with ⟨w₁, hw10, h11, hU1⟩
  have hw14 : w₁ ≠ w₄ := fun h ↦
    no_c4_compl_of_isBrace_card_five hb h5 hu10.symm hw04 h00 h04 h10 (h ▸ h11)
  rcases hotherU w₁ u₁ h11 with ⟨u₂, hu21, h21, hW1⟩
  have hu20 : u₂ ≠ u₀ := fun h ↦ by
    have : w₁ = w₀ ∨ w₁ = w₄ := (hU0 w₁).mp (h ▸ h21)
    rcases this with rfl | rfl
    · exact hw10 rfl
    · exact hw14 rfl
  rcases hotherW u₂ w₁ h21 with ⟨w₂, hw21, h22, hU2⟩
  have hw20 : w₂ ≠ w₀ := fun h ↦ by
    have : u₂ = u₀ ∨ u₂ = u₁ := (hW0 u₂).mp (h ▸ h22)
    rcases this with rfl | rfl
    · exact hu20 rfl
    · exact hu21 rfl
  -- w₂ ≠ w₄: otherwise {u₀, u₁, u₂} and {w₀, w₁, w₄} form a C_6 in Gᶜ, so the remaining 2+2 vertices form a C_4!
  have hw24 : w₂ ≠ w₄ := by
    intro h
    let Urem : Finset U := Finset.univ \ {u₀, u₁, u₂}
    let Wrem : Finset W := Finset.univ \ {w₀, w₁, w₂}
    have hUrem_card : Urem.card = 2 := by
      have h3 : ({u₀, u₁, u₂} : Finset U).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu10.symm, hu20.symm]),
            Finset.card_pair hu21.symm]
      have hsum : Urem.card + ({u₀, u₁, u₂} : Finset U).card = Fintype.card U := by
        simpa [Urem] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u₀, u₁, u₂} : Finset U))
      omega
    have hWrem_card : Wrem.card = 2 := by
      have h3 : ({w₀, w₁, w₂} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hw10.symm, hw20.symm]),
            Finset.card_pair hw21.symm]
      have hsum : Wrem.card + ({w₀, w₁, w₂} : Finset W).card = Fintype.card W := by
        simpa [Wrem] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({w₀, w₁, w₂} : Finset W))
      omega
    rcases Finset.card_eq_two.mp hUrem_card with ⟨a₁, a₂, ha12, hUrem_eq⟩
    rcases Finset.card_eq_two.mp hWrem_card with ⟨b₁, b₂, hb12, hWrem_eq⟩
    have hUrem_sub : ∀ a ∈ Urem, Finset.univ.filter (fun w : W ↦ ¬ G.adj a w) = Wrem := by
      intro a ha
      have ha_not : a ≠ u₀ ∧ a ≠ u₁ ∧ a ≠ u₂ := by
        have := (Finset.mem_sdiff.mp ha).2; simp at this; exact this
      have hsub : Finset.univ.filter (fun w : W ↦ ¬ G.adj a w) ⊆ Wrem := by
        intro w hw
        have hnw : ¬ G.adj a w := (Finset.mem_filter.mp hw).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hww ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hww
        rcases hww with rfl | rfl | hww2
        · rcases (hW0 a).mp hnw with rfl | rfl <;> tauto
        · rcases (hW1 a).mp hnw with rfl | rfl <;> tauto
        · rw [hww2] at hnw
          have hW2 : ∀ u : U, ¬ G.adj u w₂ ↔ u = u₀ ∨ u = u₂ := by
            rcases hotherU w₂ u₀ (h.symm ▸ h04) with ⟨u', hu'0, _, hW2'⟩
            have hu'eq : u' = u₂ := by
              rcases (hW2' u₂).mp h22 with h0 | h1
              · exact (hu20 h0).elim
              · exact h1.symm
            subst hu'eq; exact hW2'
          rcases (hW2 a).mp hnw with rfl | rfl <;> tauto
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcomplU a, hWrem_card])
    have ha1_in : a₁ ∈ Urem := by rw [hUrem_eq]; simp
    have ha2_in : a₂ ∈ Urem := by rw [hUrem_eq]; simp
    have hb1_in : b₁ ∈ Wrem := by rw [hWrem_eq]; simp
    have hb2_in : b₂ ∈ Wrem := by rw [hWrem_eq]; simp
    have h11' : ¬ G.adj a₁ b₁ := by
      have hm : b₁ ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj a₁ w) := by
        rw [hUrem_sub a₁ ha1_in]; exact hb1_in
      exact (Finset.mem_filter.mp hm).2
    have h12' : ¬ G.adj a₁ b₂ := by
      have hm : b₂ ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj a₁ w) := by
        rw [hUrem_sub a₁ ha1_in]; exact hb2_in
      exact (Finset.mem_filter.mp hm).2
    have h21' : ¬ G.adj a₂ b₁ := by
      have hm : b₁ ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj a₂ w) := by
        rw [hUrem_sub a₂ ha2_in]; exact hb1_in
      exact (Finset.mem_filter.mp hm).2
    have h22' : ¬ G.adj a₂ b₂ := by
      have hm : b₂ ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj a₂ w) := by
        rw [hUrem_sub a₂ ha2_in]; exact hb2_in
      exact (Finset.mem_filter.mp hm).2
    exact no_c4_compl_of_isBrace_card_five hb h5 ha12 hb12 h11' h12' h21' h22'
  rcases hotherU w₂ u₂ h22 with ⟨u₃, hu32, h32, hW2⟩
  have hu30 : u₃ ≠ u₀ := fun h ↦ by
    rcases (hU0 w₂).mp (h ▸ h32) with rfl | rfl
    · exact hw20 rfl
    · exact hw24 rfl
  have hu31 : u₃ ≠ u₁ := fun h ↦ by
    rcases (hU1 w₂).mp (h ▸ h32) with rfl | rfl
    · exact hw20 rfl
    · exact hw21 rfl
  rcases hotherW u₃ w₂ h32 with ⟨w₃, hw32, h33, hU3⟩
  have hw30 : w₃ ≠ w₀ := fun h ↦ by
    rcases (hW0 u₃).mp (h ▸ h33) with rfl | rfl
    · exact hu30 rfl
    · exact hu31 rfl
  have hw31 : w₃ ≠ w₁ := fun h ↦ by
    rcases (hW1 u₃).mp (h ▸ h33) with rfl | rfl
    · exact hu31 rfl
    · exact hu32 rfl
  -- w₃ ≠ w₄: otherwise {u₀, u₁, u₂, u₃} × {w₀, w₁, w₂, w₄} leaves 1+1 vertices with deg 2 in Gᶜ, impossible!
  have hw34 : w₃ ≠ w₄ := by
    intro h
    have hU4_card : ({u₀, u₁, u₂, u₃} : Finset U).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hu10.symm, hu20.symm, hu30.symm]),
          Finset.card_insert_of_notMem (by simp [hu21.symm, hu31.symm]),
          Finset.card_pair hu32.symm]
    have hrem_card : (Finset.univ \ ({u₀, u₁, u₂, u₃} : Finset U)).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u₀, u₁, u₂, u₃} : Finset U))
      rw [hU4_card, Finset.card_univ, h5] at this; omega
    rcases Finset.card_eq_one.mp hrem_card with ⟨u₄, hu4eq⟩
    have hu4_not : u₄ ≠ u₀ ∧ u₄ ≠ u₁ ∧ u₄ ≠ u₂ ∧ u₄ ≠ u₃ := by
      have : u₄ ∈ Finset.univ \ ({u₀, u₁, u₂, u₃} : Finset U) := by rw [hu4eq]; simp
      have := (Finset.mem_sdiff.mp this).2; simp at this; exact this
    have hW4_card : ({w₀, w₁, w₂, w₃} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hw10.symm, hw20.symm, hw30.symm]),
          Finset.card_insert_of_notMem (by simp [hw21.symm, hw31.symm]),
          Finset.card_pair hw32.symm]
    have hsub : Finset.univ.filter (fun w : W ↦ ¬ G.adj u₄ w) ⊆
        Finset.univ \ ({w₀, w₁, w₂, w₃} : Finset W) := by
      intro w hw
      have hnw := (Finset.mem_filter.mp hw).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hww ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hww
      rcases hww with rfl | rfl | rfl | hww3
      · rcases (hW0 u₄).mp hnw with rfl | rfl <;> tauto
      · rcases (hW1 u₄).mp hnw with rfl | rfl <;> tauto
      · rcases (hW2 u₄).mp hnw with rfl | rfl <;> tauto
      · rw [hww3] at hnw
        rcases hotherU w₃ u₀ (h.symm ▸ h04) with ⟨u', hu'0, _, hW3'⟩
        have hu'eq : u' = u₃ := by
          rcases (hW3' u₃).mp h33 with h0 | h1
          · exact (hu30 h0).elim
          · exact h1.symm
        subst hu'eq
        rcases (hW3' u₄).mp hnw with rfl | rfl <;> tauto
    have hle := Finset.card_le_card hsub
    have hWrem : (Finset.univ \ ({w₀, w₁, w₂, w₃} : Finset W)).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({w₀, w₁, w₂, w₃} : Finset W))
      rw [hW4_card, Finset.card_univ, hW5] at this; omega
    rw [hcomplU u₄, hWrem] at hle; omega
  rcases hotherU w₃ u₃ h33 with ⟨u₄, hu43, h43, hW3⟩
  have hu40 : u₄ ≠ u₀ := fun h ↦ by
    rcases (hU0 w₃).mp (h ▸ h43) with rfl | rfl
    · exact hw30 rfl
    · exact hw34 rfl
  have hu41 : u₄ ≠ u₁ := fun h ↦ by
    rcases (hU1 w₃).mp (h ▸ h43) with rfl | rfl
    · exact hw30 rfl
    · exact hw31 rfl
  have hu42 : u₄ ≠ u₂ := fun h ↦ by
    rcases (hU2 w₃).mp (h ▸ h43) with rfl | rfl
    · exact hw31 rfl
    · exact hw32 rfl
  -- Now u₀, u₁, u₂, u₃, u₄ are all 5 elements of U, and w₀, w₁, w₂, w₃, w₄ are all 5 elements of W.
  -- Since w₄ has 2 non-neighbors in U (u₀ and some u ≠ u₀, u₁, u₂, u₃), it must be u₄!
  have h44 : ¬ G.adj u₄ w₄ := by
    rcases hotherU w₄ u₀ h04 with ⟨u', hu'0, hu'4, _⟩
    have hu'1 : u' ≠ u₁ := fun h ↦ by
      rcases (hU1 w₄).mp (h ▸ hu'4) with rfl | rfl
      · exact hw04 rfl
      · exact hw14 rfl
    have hu'2 : u' ≠ u₂ := fun h ↦ by
      rcases (hU2 w₄).mp (h ▸ hu'4) with rfl | rfl
      · exact hw14 rfl
      · exact hw24 rfl
    have hu'3 : u' ≠ u₃ := fun h ↦ by
      rcases (hU3 w₄).mp (h ▸ hu'4) with rfl | rfl
      · exact hw24 rfl
      · exact hw34 rfl
    have hUall : ({u₀, u₁, u₂, u₃, u₄} : Finset U) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [hu10.symm, hu20.symm, hu30.symm, hu40.symm]),
          Finset.card_insert_of_notMem (by simp [hu21.symm, hu31.symm, hu41.symm]),
          Finset.card_insert_of_notMem (by simp [hu32.symm, hu42.symm]),
          Finset.card_pair hu43.symm, h5]
    have hu'mem : u' ∈ ({u₀, u₁, u₂, u₃, u₄} : Finset U) := by rw [hUall]; exact Finset.mem_univ u'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'mem
    rcases hu'mem with rfl | rfl | rfl | rfl | rfl
    · exact (hu'0 rfl).elim
    · exact (hu'1 rfl).elim
    · exact (hu'2 rfl).elim
    · exact (hu'3 rfl).elim
    · exact hu'4
  have hU4 : ∀ w : W, ¬ G.adj u₄ w ↔ w = w₃ ∨ w = w₄ := by
    rcases hotherW u₄ w₃ h43 with ⟨w', hw'3, _, hU4'⟩
    have hw'eq : w' = w₄ := by
      rcases (hU4' w₄).mp h44 with h3 | h4
      · exact (hw34 h3.symm).elim
      · exact h4.symm
    subst hw'eq; exact hU4'
  -- Build bijections Fin 5 ≃ U and Fin 5 ≃ W matching mobiusLadder 5 via i ↦ 3*i, j ↦ 3*j + 1
  let fU : Fin 5 → U := ![u₀, u₁, u₂, u₃, u₄]
  let fW : Fin 5 → W := ![w₀, w₁, w₂, w₃, w₄]
  have hfU_inj : Function.Injective fU := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [fU] at hij ⊢ <;>
      first | exact absurd hij hu10.symm | exact absurd hij hu20.symm | exact absurd hij hu30.symm
            | exact absurd hij hu40.symm | exact absurd hij hu10 | exact absurd hij hu21.symm
            | exact absurd hij hu31.symm | exact absurd hij hu41.symm | exact absurd hij hu20
            | exact absurd hij hu21 | exact absurd hij hu32.symm | exact absurd hij hu42.symm
            | exact absurd hij hu30 | exact absurd hij hu31 | exact absurd hij hu32
            | exact absurd hij hu43.symm | exact absurd hij hu40 | exact absurd hij hu41
            | exact absurd hij hu42 | exact absurd hij hu43
  have hfW_inj : Function.Injective fW := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [fW] at hij ⊢ <;>
      first | exact absurd hij hw10.symm | exact absurd hij hw20.symm | exact absurd hij hw30.symm
            | exact absurd hij hw04 | exact absurd hij hw10 | exact absurd hij hw21.symm
            | exact absurd hij hw31.symm | exact absurd hij hw14 | exact absurd hij hw20
            | exact absurd hij hw21 | exact absurd hij hw32.symm | exact absurd hij hw24
            | exact absurd hij hw30 | exact absurd hij hw31 | exact absurd hij hw32
            | exact absurd hij hw34 | exact absurd hij hw04.symm | exact absurd hij hw14.symm
            | exact absurd hij hw24.symm | exact absurd hij hw34.symm
  let eU0 : Fin 5 ≃ U := Equiv.ofBijective fU
    ((Fintype.bijective_iff_injective_and_card fU).mpr ⟨hfU_inj, by rw [Fintype.card_fin, h5]⟩)
  let eW0 : Fin 5 ≃ W := Equiv.ofBijective fW
    ((Fintype.bijective_iff_injective_and_card fW).mpr ⟨hfW_inj, by rw [Fintype.card_fin, hW5]⟩)
  -- Permutations of Fin 5 mapping mobiusLadder 5's non-edges {i+1, i+3} to {i, i-1}
  let pU : Fin 5 ≃ Fin 5 :=
    { toFun := fun i ↦ ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
      invFun := fun i ↦ ⟨(3 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  let pW : Fin 5 ≃ Fin 5 :=
    { toFun := fun j ↦ ⟨(2 * j.val + 3) % 5, Nat.mod_lt _ (by decide)⟩
      invFun := fun j ↦ ⟨(3 * j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      left_inv := fun j ↦ by fin_cases j <;> decide
      right_inv := fun j ↦ by fin_cases j <;> decide }
  have hnonadj : ∀ i j : Fin 5, ¬ G.adj (fU i) (fW j) ↔ j = i ∨ j = finPred (by decide) i := by
    intro i j
    have heqW : ∀ a b : Fin 5, fW a = fW b ↔ a = b := fun a b ↦ hfW_inj.eq_iff
    fin_cases i
    · change ¬ G.adj u₀ (fW j) ↔ _
      rw [hU0]
      change fW j = fW 0 ∨ fW j = fW 4 ↔ _
      rw [heqW, heqW]; fin_cases j <;> decide
    · change ¬ G.adj u₁ (fW j) ↔ _
      rw [hU1]
      change fW j = fW 0 ∨ fW j = fW 1 ↔ _
      rw [heqW, heqW]; fin_cases j <;> decide
    · change ¬ G.adj u₂ (fW j) ↔ _
      rw [hU2]
      change fW j = fW 1 ∨ fW j = fW 2 ↔ _
      rw [heqW, heqW]; fin_cases j <;> decide
    · change ¬ G.adj u₃ (fW j) ↔ _
      rw [hU3]
      change fW j = fW 2 ∨ fW j = fW 3 ↔ _
      rw [heqW, heqW]; fin_cases j <;> decide
    · change ¬ G.adj u₄ (fW j) ↔ _
      rw [hU4]
      change fW j = fW 3 ∨ fW j = fW 4 ↔ _
      rw [heqW, heqW]; fin_cases j <;> decide
  refine ⟨{
    eU := pU.trans eU0
    eW := pW.trans eW0
    map_adj := fun i j ↦ by
      have h1 : (pU.trans eU0) i = fU (pU i) := rfl
      have h2 : (pW.trans eW0) j = fW (pW j) := rfl
      rw [h1, h2, ← not_iff_not, hnonadj (pU i) (pW j)]
      fin_cases i <;> fin_cases j <;> decide
  }⟩

/-- Every 3-regular brace with |U| = 5 is a McCuaig primitive brace (mobiusLadder 5). -/
theorem isMcCuaigPrimitiveBrace_of_cubic_card_five {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h5 : Fintype.card U = 5)
    (hdegU : letI := G.decAdj; ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) :
    IsMcCuaigPrimitiveBrace G :=
  Or.inr (Or.inl ⟨5, by decide, ⟨2, rfl⟩,
    iso_mobiusLadder_five_of_cubic_isBrace hb h5 hdegU hdegW⟩)

/-- **Unconditional partial case of McCuaigMinimalThinEdgeDichotomy:**
Every 3-regular brace-minimal brace with |U| = 5 satisfies the dichotomy
(specifically, it is a McCuaig primitive brace, isomorphic to mobiusLadder 5). -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_cubic_card_five {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hmin : IsBraceMinimal G)
    (h5 : Fintype.card U = 5)
    (hdegU : letI := G.decAdj; ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ :=
  Or.inl (isMcCuaigPrimitiveBrace_of_cubic_card_five hmin.1 h5 hdegU hdegW)

/-! ### 11. Relation between HasBraceRetract, D1's HasMatchingMinor (with bicontractions),
and McCuaigBraceGenerationTheorem -/

/-- The Heawood retraction H ≅ biwheel 4 used previously as a counterexample to
"BraceRetractStep → HasMatchingMinor" under D1's OLD HasMatchingMinor (without bicontraction
constructors).  Under the current D1 definition (with bicontraction constructors) the negative
conjunct is false, so only the positive structural facts are kept. -/
theorem heawood_retract_biwheel_four :
    ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
      (H : BipGraph U' W'),
      HeawoodGraph.toBipGraph.IsBrace ∧
      H.IsBrace ∧
      Nonempty (BipGraph.Iso (biwheel 4 (by decide)) H) ∧
      BraceRetractStepAt HeawoodGraph.toBipGraph (0 : Fin 7) (0 : Fin 7) H ∧
      HasBraceRetract HeawoodGraph.toBipGraph H := by
  have hsc : DigraphStronglyConnected (HeawoodGraph.digraph (Equiv.refl (Fin 7))) := by
    have hstep : ∀ x : Fin 7,
        HeawoodGraph.digraph (Equiv.refl (Fin 7)) x (x - 1) := by
      intro x; fin_cases x <;> decide
    have hwalk : ∀ (n : ℕ) (x : Fin 7),
        Relation.ReflTransGen (HeawoodGraph.digraph (Equiv.refl (Fin 7))) x (x - Fin.ofNat 7 n) := by
      intro n
      induction n with
      | zero => intro x; simpa using Relation.ReflTransGen.refl (a := x)
      | succ n ih =>
        intro x
        have h1 : x - Fin.ofNat 7 (n + 1) = (x - Fin.ofNat 7 n) - 1 := by
          have hof : Fin.ofNat 7 (n + 1) = Fin.ofNat 7 n + 1 := by
            apply Fin.ext; change (n + 1) % 7 = (n % 7 + 1 % 7) % 7; exact Nat.add_mod n 1 7
          rw [hof, sub_add_eq_sub_sub]
        rw [h1]
        exact Relation.ReflTransGen.tail (ih x) (hstep (x - Fin.ofNat 7 n))
    intro u v
    have hex : ∃ n : Fin 7, v = u - Fin.ofNat 7 n.val := by
      fin_cases u <;> fin_cases v <;> decide
    rcases hex with ⟨n, rfl⟩
    exact hwalk n.val u
  have hGb : HeawoodGraph.toBipGraph.IsBrace :=
    isBrace_of_isCubicBrace_of_stronglyConnected heawoodGraph_isCubicBrace
      (Equiv.refl (Fin 7)) (fun u ↦ by fin_cases u <;> decide) hsc
  have hadj : HeawoodGraph.toBipGraph.adj (0 : Fin 7) (0 : Fin 7) := by decide
  have hdegW : HasDegTwoW (deleteEdge HeawoodGraph.toBipGraph (0 : Fin 7) (0 : Fin 7))
      (0 : Fin 7) (4 : Fin 7) (6 : Fin 7) := by
    refine ⟨by decide, fun u ↦ ?_⟩
    fin_cases u <;> decide
  have hdegU : HasDegTwoU
      (bicontractW (deleteEdge HeawoodGraph.toBipGraph (0 : Fin 7) (0 : Fin 7)) (0 : Fin 7) (4 : Fin 7) (6 : Fin 7))
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ := by
    refine ⟨by decide, fun w ↦ ?_⟩
    rcases w with ⟨w, hw⟩
    fin_cases w
    · exact (hw rfl).elim
    all_goals
      simp only [bicontractW, deleteEdge, CubicBip.toBipGraph, HeawoodGraph, Subtype.ext_iff]
      decide
  let H := bicontractU
    (bicontractW (deleteEdge HeawoodGraph.toBipGraph (0 : Fin 7) (0 : Fin 7)) (0 : Fin 7) (4 : Fin 7) (6 : Fin 7))
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
  have hstep : BraceRetractStepAt HeawoodGraph.toBipGraph (0 : Fin 7) (0 : Fin 7) H :=
    BraceRetractStepAt.delBicontractBoth hadj rfl hdegW (by decide) ⟨1, by decide⟩ ⟨3, by decide⟩ hdegU
  let uH : Option (Fin 4) → {u : {u : Fin 7 // u ≠ (6 : Fin 7)} // u ≠ ⟨0, by decide⟩}
    | none => ⟨⟨4, by decide⟩, by decide⟩
    | some 0 => ⟨⟨1, by decide⟩, by decide⟩
    | some 1 => ⟨⟨2, by decide⟩, by decide⟩
    | some 2 => ⟨⟨5, by decide⟩, by decide⟩
    | some 3 => ⟨⟨3, by decide⟩, by decide⟩
  let wH : Option (Fin 4) → {w : {w : Fin 7 // w ≠ (0 : Fin 7)} // w ≠ ⟨3, by decide⟩}
    | none => ⟨⟨1, by decide⟩, by decide⟩
    | some 0 => ⟨⟨2, by decide⟩, by decide⟩
    | some 1 => ⟨⟨5, by decide⟩, by decide⟩
    | some 2 => ⟨⟨6, by decide⟩, by decide⟩
    | some 3 => ⟨⟨4, by decide⟩, by decide⟩
  have huH_inj : Function.Injective uH := by
    intro a b hab
    cases a with
    | none => cases b with | none => rfl | some j => fin_cases j <;> cases hab
    | some i =>
      cases b with
      | none => fin_cases i <;> cases hab
      | some j => fin_cases i <;> fin_cases j <;> first | rfl | cases hab
  have hwH_inj : Function.Injective wH := by
    intro a b hab
    cases a with
    | none => cases b with | none => rfl | some j => fin_cases j <;> cases hab
    | some i =>
      cases b with
      | none => fin_cases i <;> cases hab
      | some j => fin_cases i <;> fin_cases j <;> first | rfl | cases hab
  have hcardU' : Fintype.card {u : {u : Fin 7 // u ≠ (6 : Fin 7)} // u ≠ ⟨0, by decide⟩} = 5 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hcardW' : Fintype.card {w : {w : Fin 7 // w ≠ (0 : Fin 7)} // w ≠ ⟨3, by decide⟩} = 5 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let eU : Option (Fin 4) ≃ {u : {u : Fin 7 // u ≠ (6 : Fin 7)} // u ≠ ⟨0, by decide⟩} :=
    Equiv.ofBijective uH ((Fintype.bijective_iff_injective_and_card uH).mpr
      ⟨huH_inj, by rw [hcardU']; decide⟩)
  let eW : Option (Fin 4) ≃ {w : {w : Fin 7 // w ≠ (0 : Fin 7)} // w ≠ ⟨3, by decide⟩} :=
    Equiv.ofBijective wH ((Fintype.bijective_iff_injective_and_card wH).mpr
      ⟨hwH_inj, by rw [hcardW']; decide⟩)
  let hiso : BipGraph.Iso (biwheel 4 (by decide)) H :=
    { eU := eU
      eW := eW
      map_adj := fun a b ↦ by
        cases a with
        | none =>
          cases b with
          | none =>
            dsimp only [eU, eW, Equiv.ofBijective_apply, uH, wH, H,
              biwheel, bicontractU, bicontractW, deleteEdge, BipGraph.dual,
              CubicBip.toBipGraph, HeawoodGraph]
            decide
          | some j =>
            fin_cases j <;>
              (dsimp only [eU, eW, Equiv.ofBijective_apply, uH, wH, H,
                biwheel, bicontractU, bicontractW, deleteEdge, BipGraph.dual,
                CubicBip.toBipGraph, HeawoodGraph]; decide)
        | some i =>
          cases b with
          | none =>
            fin_cases i <;>
              (dsimp only [eU, eW, Equiv.ofBijective_apply, uH, wH, H,
                biwheel, bicontractU, bicontractW, deleteEdge, BipGraph.dual,
                CubicBip.toBipGraph, HeawoodGraph]; decide)
          | some j =>
            fin_cases i <;> fin_cases j <;>
              (dsimp only [eU, eW, Equiv.ofBijective_apply, uH, wH, H,
                biwheel, bicontractU, bicontractW, deleteEdge, BipGraph.dual,
                CubicBip.toBipGraph, HeawoodGraph, finPred]; decide) }
  have hHb : H.IsBrace := isBrace_of_iso hiso (biwheel_isBrace 4 (by decide))
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, H,
    hGb, hHb, ⟨hiso⟩, hstep,
    HasBraceRetract.step ⟨0, 0, hstep⟩ hHb (HasBraceRetract.refl H)⟩

/-- Every edge-indexed brace retraction step yields D1's HasMatchingMinor (which now includes
the two bicontraction constructors): deletion is a conformal (spanning) subgraph, and each
bicontraction in the step is performed at a vertex of degree exactly 2. -/
theorem hasMatchingMinor_of_retractAt {U W U' W' : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {u₀ : U} {w₀ : W} {H : BipGraph U' W'}
    (hr : BraceRetractStepAt G u₀ w₀ H) :
    HasMatchingMinor H G := by
  cases hr with
  | del _ => exact hasMatchingMinor_of_deleteEdge G u₀ w₀
  | delBicontractW _ hdeg =>
    exact HasMatchingMinor.trans (HasMatchingMinor.bicontractW _ _ _ _ hdeg)
      (hasMatchingMinor_of_deleteEdge G u₀ w₀)
  | delBicontractU _ _ hdeg =>
    exact HasMatchingMinor.trans (HasMatchingMinor.bicontractU _ _ _ _ hdeg)
      (hasMatchingMinor_of_deleteEdge G u₀ w₀)
  | @delBicontractBoth _ _ _ _ _ u₀ u₁ u₂ w₀ _ _ hdegW hu₀ w₁ w₂ hdegU =>
    exact HasMatchingMinor.trans (HasMatchingMinor.bicontractU _ _ _ _ hdegU)
      (HasMatchingMinor.trans (HasMatchingMinor.bicontractW _ _ _ _ hdegW)
        (hasMatchingMinor_of_deleteEdge G u₀ w₀))

/-- Every 1-step brace retraction yields D1's HasMatchingMinor. -/
theorem hasMatchingMinor_of_braceRetractStep {U W U' W' : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {H : BipGraph U' W'} (hr : BraceRetractStep G H) :
    HasMatchingMinor H G := by
  rcases hr with ⟨_, _, h⟩
  exact hasMatchingMinor_of_retractAt h

/-- Every finite chain of brace retractions yields D1's HasMatchingMinor. -/
theorem hasMatchingMinor_of_hasBraceRetract {U W U' W' : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {H : BipGraph U' W'} (hr : HasBraceRetract G H) :
    HasMatchingMinor H G := by
  induction hr with
  | refl G =>
    exact HasMatchingMinor.iso
      { eU := Equiv.refl _
        eW := Equiv.refl _
        map_adj := fun _ _ ↦ Iff.rfl }
  | step hstep _ _ ih =>
    exact HasMatchingMinor.trans ih (hasMatchingMinor_of_braceRetractStep hstep)

/-- The Heawood retraction to H ≅ biwheel 4 IS a D1 matching minor under the current
HasMatchingMinor (via the bicontraction constructors). -/
theorem heawood_retract_hasMatchingMinor :
    ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
      (H : BipGraph U' W'),
      HeawoodGraph.toBipGraph.IsBrace ∧
      H.IsBrace ∧
      Nonempty (BipGraph.Iso (biwheel 4 (by decide)) H) ∧
      BraceRetractStepAt HeawoodGraph.toBipGraph (0 : Fin 7) (0 : Fin 7) H ∧
      HasBraceRetract HeawoodGraph.toBipGraph H ∧
      HasMatchingMinor H HeawoodGraph.toBipGraph := by
  rcases heawood_retract_biwheel_four with
    ⟨U', W', _, _, _, _, H, hGb, hHb, hiso, hstep, hret⟩
  exact ⟨U', W', inferInstance, inferInstance, inferInstance, inferInstance, H,
    hGb, hHb, hiso, hstep, hret, hasMatchingMinor_of_hasBraceRetract hret⟩

/-- Positive case 1: the deletion constructor of BraceRetractStepAt always gives D1's
HasMatchingMinor. -/
theorem hasMatchingMinor_of_retractAt_del {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W} :
    HasMatchingMinor (deleteEdge G u₀ w₀) G :=
  hasMatchingMinor_of_deleteEdge G u₀ w₀

/-- Positive case 2: single-sided W-bicontraction after deleting (u₀, w₀) gives D1's
HasMatchingMinor under the additional degree-2 hypothesis on u₂ from D3-2. -/
theorem hasMatchingMinor_of_retractAt_delBicontractW_of_degTwoU {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ w₁ : W}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (deleteEdge G u₀ w₀) u₂ w₀ w₁)
    (hnot : ¬ (deleteEdge G u₀ w₀).adj u₁ w₁) :
    HasMatchingMinor (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) G :=
  HasMatchingMinor.trans
    (hasMatchingMinor_bicontractW_of_degTwoU hdegW hdegU hnot)
    (hasMatchingMinor_of_deleteEdge G u₀ w₀)

/-- Any BraceRetractStepAt yielding a brace H that also satisfies D1's HasMatchingMinor H G
gives a McCuaigBraceReductionStep G. -/
theorem mcCuaigBraceReductionStep_of_retractAt_hasMatchingMinor {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {u₀ : U} {w₀ : W} {H : BipGraph U' W'}
    (hr : BraceRetractStepAt G u₀ w₀ H) (hHb : H.IsBrace)
    (hcard : 3 ≤ Fintype.card U') (hmm : HasMatchingMinor H G) :
    McCuaigBraceReductionStep G :=
  ⟨U', W', inferInstance, inferInstance, inferInstance, inferInstance,
    H, hcard, hHb, braceMeasure_lt_of_retractAt hr, hmm⟩

/-- Conditional link to the original McCuaigBraceGenerationTheorem:
combining the verified |U| = 4 base case with the explicit (open) hypothesis that every
non-primitive brace with 5 ≤ |U| admits a brace retraction that is also a D1 matching minor
yields McCuaigBraceGenerationTheorem. -/
theorem mcCuaigBraceGenerationTheorem_of_matchingMinor_retract_dichotomy
    (h5 : ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W),
      5 ≤ Fintype.card U → G.IsBrace →
      IsMcCuaigPrimitiveBrace G ∨
      ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
        (H : BipGraph U' W') (u₀ : U) (w₀ : W),
        BraceRetractStepAt G u₀ w₀ H ∧ H.IsBrace ∧ HasMatchingMinor H G) :
    McCuaigBraceGenerationTheorem := by
  intro U W _ _ _ _ G h4 hb
  by_cases h4eq : Fintype.card U = 4
  · exact mcCuaigBraceGeneration_of_card_eq_four G h4eq hb
  · rcases h5 G (by omega) hb with hprim | ⟨U', W', _, _, _, _, H, u₀, w₀, hr, hHb, hmm⟩
    · exact Or.inl hprim
    · exact Or.inr (mcCuaigBraceReductionStep_of_retractAt_hasMatchingMinor hr hHb
        (three_le_card_of_retractAt hr (by omega)) hmm)


/-! ### 11. Pfaffian signing analysis across bicontractions and HasBraceRetract -/

/-- Isomorphism invariance of HasBipartitePfaffianSigning (backward along iso). -/
theorem hasBipartitePfaffianSigning_of_iso {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {G : BipGraph U₁ W₁} {H : BipGraph U₂ W₂}
    (e : BipGraph.Iso G H) (hpf : HasBipartitePfaffianSigning H) :
    HasBipartitePfaffianSigning G := by
  let cs : ConformalSubgraph G H :=
    { ιU := e.eU.toEmbedding
      ιW := e.eW.toEmbedding
      map_adj := fun u w h ↦ (e.map_adj u w).mpr h
      M_rest :=
        { toFun := fun u ↦ False.elim (u.prop ⟨e.eU.symm u.val, e.eU.apply_symm_apply u.val⟩)
          invFun := fun w ↦ False.elim (w.prop ⟨e.eW.symm w.val, e.eW.apply_symm_apply w.val⟩)
          left_inv := fun u ↦ False.elim (u.prop ⟨e.eU.symm u.val, e.eU.apply_symm_apply u.val⟩)
          right_inv := fun w ↦ False.elim (w.prop ⟨e.eW.symm w.val, e.eW.apply_symm_apply w.val⟩) }
      M_rest_adj := fun u ↦ False.elim (u.prop ⟨e.eU.symm u.val, e.eU.apply_symm_apply u.val⟩) }
  exact hasBipartitePfaffianSigning_of_conformalSubgraph cs hpf

/-- Isomorphism invariance of HasBipartitePfaffianSigning (biconditional). -/
theorem hasBipartitePfaffianSigning_iff_of_iso {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {G : BipGraph U₁ W₁} {H : BipGraph U₂ W₂}
    (e : BipGraph.Iso G H) :
    HasBipartitePfaffianSigning G ↔ HasBipartitePfaffianSigning H := by
  refine ⟨fun hG ↦ ?_, hasBipartitePfaffianSigning_of_iso e⟩
  let eSymm : BipGraph.Iso H G :=
    { eU := e.eU.symm
      eW := e.eW.symm
      map_adj := fun u w ↦ by
        have := e.map_adj (e.eU.symm u) (e.eW.symm w)
        simpa using this.symm }
  exact hasBipartitePfaffianSigning_of_iso eSymm hG

/-- **Reverse Pfaffian transfer under degree-2 W-bicontraction:**
If w₀ has degree 2 in G with distinct neighbors u₁ ≠ u₂, then any bipartite Pfaffian signing
of bicontractW G w₀ u₁ u₂ lifts to a bipartite Pfaffian signing of G. -/
theorem hasBipartitePfaffianSigning_of_bicontractW_degTwo {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {w₀ : W} {u₁ u₂ : U}
    (hdeg : HasDegTwoW G w₀ u₁ u₂)
    (hpfH : HasBipartitePfaffianSigning (bicontractW G w₀ u₁ u₂)) :
    HasBipartitePfaffianSigning G := by
  classical
  have hne : u₁ ≠ u₂ := hdeg.1
  let H := bicontractW G w₀ u₁ u₂
  rcases hpfH with ⟨σH, hσH⟩
  let π : U → {u : U // u ≠ u₂} := fun u ↦ if hu : u = u₂ then ⟨u₁, hne⟩ else ⟨u, hu⟩
  have hπ_u₁ : π u₁ = ⟨u₁, hne⟩ := by simp [π, hne]
  have hπ_u₂ : π u₂ = ⟨u₁, hne⟩ := by simp [π]
  have hπ_ne : ∀ u : U, (hu : u ≠ u₂) → π u = ⟨u, hu⟩ := fun u hu ↦ by simp [π, hu]
  have hπ_adj : ∀ u (w : {w : W // w ≠ w₀}), G.adj u w.val → H.adj (π u) w := by
    intro u w hadj
    by_cases hu2 : u = u₂
    · rw [hu2] at hadj ⊢
      rw [hπ_u₂]
      simpa [H, bicontractW] using Or.inr hadj
    · rw [hπ_ne u hu2]
      by_cases hu1 : u = u₁
      · simpa [H, bicontractW, hu1] using Or.inl (hu1 ▸ hadj)
      · simpa [H, bicontractW, hu1] using hadj
  let σG : U → W → Bool := fun u w ↦
    if hw : w = w₀ then decide (u = u₂) else σH (π u) ⟨w, hw⟩
  refine ⟨σG, fun k hk fU fW hconf ↦ ?_⟩
  rcases hconf with ⟨h1, h2, ⟨⟨M_rest, hM_rest⟩⟩⟩
  by_cases hw0 : w₀ ∈ Set.range fW
  · -- Case 2: w₀ lies on the conformal cycle C at some index i₀
    rcases hw0 with ⟨i₀, hi₀⟩
    let i₁ : Fin k := ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hi01 : i₀ ≠ i₁ := by
      intro h
      have hv : i₀.val = (i₀.val + 1) % k := congrArg Fin.val h
      by_cases hlt : i₀.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : i₀.val + 1 = k := by omega
        rw [heq, Nat.mod_self] at hv; omega
    have hfu_ne : fU i₀ ≠ fU i₁ := fun h ↦ hi01 (fU.injective h)
    have hadj0 : G.adj (fU i₀) w₀ := hi₀ ▸ h1 i₀
    have hadj1 : G.adj (fU i₁) w₀ := hi₀ ▸ h2 i₀
    have hpair : (fU i₀ = u₁ ∧ fU i₁ = u₂) ∨ (fU i₀ = u₂ ∧ fU i₁ = u₁) := by
      rcases (hdeg.2 (fU i₀)).mp hadj0 with h0 | h0 <;>
        rcases (hdeg.2 (fU i₁)).mp hadj1 with h1' | h1'
      · exact False.elim (hfu_ne (h0.trans h1'.symm))
      · exact Or.inl ⟨h0, h1'⟩
      · exact Or.inr ⟨h0, h1'⟩
      · exact False.elim (hfu_ne (h0.trans h1'.symm))
    have hπ_i0 : π (fU i₀) = ⟨u₁, hne⟩ := by
      rcases hpair with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [h0, hπ_u₁, hπ_u₂]
    have hπ_i1 : π (fU i₁) = ⟨u₁, hne⟩ := by
      rcases hpair with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> simp [h1', hπ_u₁, hπ_u₂]
    have hterm_i0 :
        (if σG (fU i₀) (fW i₀) then 1 else 0) +
        (if σG (fU i₁) (fW i₀) then 1 else 0) = 1 := by
      rcases hpair with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ <;>
        simp [σG, hi₀, h0, h1', hne]
    by_cases hk2 : k = 2
    · -- Subcase 2a: k = 2
      subst hk2
      have hne_w1 : fW i₁ ≠ w₀ := fun h ↦ hi01.symm (fW.injective (h.trans hi₀.symm))
      have hi1_succ : (⟨(i₁.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = i₀ := by
        ext; dsimp [i₁]; omega
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {i₀, i₁} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hx : x.val = 0 ∨ x.val = 1 := by omega
        have h0v : i₀.val = 0 ∨ i₀.val = 1 := by omega
        rcases h0v with h0v | h0v <;> rcases hx with hx | hx
        · left; ext; omega
        · right; ext; dsimp [i₁]; omega
        · right; ext; dsimp [i₁]; omega
        · left; ext; omega
      have hsum2 : bipCycleSignSum σG (by omega) fU fW =
          ((if σG (fU i₀) (fW i₀) then 1 else 0) +
           (if σG (fU i₁) (fW i₀) then 1 else 0)) +
          ((if σG (fU i₁) (fW i₁) then 1 else 0) +
           (if σG (fU i₀) (fW i₁) then 1 else 0)) := by
        unfold bipCycleSignSum
        rw [huniv2, Finset.sum_pair hi01]
        congr 2
        rw [hi1_succ]
      have hterm_i1_eq : σG (fU i₁) (fW i₁) = σG (fU i₀) (fW i₁) := by
        simp [σG, hne_w1, hπ_i0, hπ_i1]
      rw [hsum2, hterm_i0, hterm_i1_eq]
      omega
    · -- Subcase 2b: 3 ≤ k; collapse (fU i₀, w₀, fU i₁) into ⟨u₁, hne⟩ to get a (k-1)-cycle in H
      have hk3 : 3 ≤ k := by omega
      let shift : Fin (k - 1) → Fin k :=
        fun j ↦ ⟨(i₀.val + 1 + j.val) % k, Nat.mod_lt _ (by omega)⟩
      have hshift_inj : Function.Injective shift := by
        intro j₁ j₂ h
        have hv : (i₀.val + 1 + j₁.val) % k = (i₀.val + 1 + j₂.val) % k := congrArg Fin.val h
        ext
        have hlt1 : j₁.val < k - 1 := j₁.isLt
        have hlt2 : j₂.val < k - 1 := j₂.isLt
        have hi0lt : i₀.val < k := i₀.isLt
        have hmod : ∀ a b : ℕ, a < k → b < k →
            (i₀.val + 1 + a) % k = (i₀.val + 1 + b) % k → a = b := by
          intro a b ha hb hmod
          by_cases h1a : i₀.val + 1 + a < k <;> by_cases h1b : i₀.val + 1 + b < k
          · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b] at hmod; omega
          · have h2b : i₀.val + 1 + b - k < k := by omega
            have hrb : (i₀.val + 1 + b) % k = i₀.val + 1 + b - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2b]
            rw [Nat.mod_eq_of_lt h1a, hrb] at hmod; omega
          · have h2a : i₀.val + 1 + a - k < k := by omega
            have hra : (i₀.val + 1 + a) % k = i₀.val + 1 + a - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2a]
            rw [hra, Nat.mod_eq_of_lt h1b] at hmod; omega
          · have h2a : i₀.val + 1 + a - k < k := by omega
            have h2b : i₀.val + 1 + b - k < k := by omega
            have hra : (i₀.val + 1 + a) % k = i₀.val + 1 + a - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2a]
            have hrb : (i₀.val + 1 + b) % k = i₀.val + 1 + b - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2b]
            rw [hra, hrb] at hmod; omega
        exact hmod j₁.val j₂.val (by omega) (by omega) hv
      have hshift_ne_i0 : ∀ j : Fin (k - 1), shift j ≠ i₀ := by
        intro j h
        have hv : (i₀.val + 1 + j.val) % k = i₀.val := congrArg Fin.val h
        have hjlt : j.val < k - 1 := j.isLt
        have hi0lt : i₀.val < k := i₀.isLt
        by_cases hlt : i₀.val + 1 + j.val < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have h2 : i₀.val + 1 + j.val - k < k := by omega
          have hr : (i₀.val + 1 + j.val) % k = i₀.val + 1 + j.val - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
          rw [hr] at hv; omega
      have hshift_zero : shift ⟨0, by omega⟩ = i₁ := by
        ext; dsimp [shift, i₁]
      have hshift_mem : ∀ i : Fin k, i ≠ i₀ → ∃ j : Fin (k - 1), shift j = i := by
        intro i hi
        have hvne : i.val ≠ i₀.val := fun h ↦ hi (Fin.ext h)
        by_cases hlt : i₀.val < i.val
        · refine ⟨⟨i.val - i₀.val - 1, by omega⟩, ?_⟩
          ext; dsimp [shift]
          rw [show i₀.val + 1 + (i.val - i₀.val - 1) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        · refine ⟨⟨k - 1 - i₀.val + i.val, by omega⟩, ?_⟩
          ext; dsimp [shift]
          rw [show i₀.val + 1 + (k - 1 - i₀.val + i.val) = i.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      let gW : Fin (k - 1) ↪ {w : W // w ≠ w₀} :=
        ⟨fun j ↦ ⟨fW (shift j), fun h ↦ hshift_ne_i0 j (fW.injective (h.trans hi₀.symm))⟩,
          fun j₁ j₂ h ↦ hshift_inj (fW.injective (congrArg Subtype.val h))⟩
      let gU : Fin (k - 1) ↪ {u : U // u ≠ u₂} :=
        ⟨fun j ↦ π (fU (shift j)), by
          intro j₁ j₂ h
          dsimp only at h
          by_cases h1u2 : fU (shift j₁) = u₂ <;> by_cases h2u2 : fU (shift j₂) = u₂
          · exact hshift_inj (fU.injective (h1u2.trans h2u2.symm))
          · rw [h1u2, hπ_u₂, hπ_ne _ h2u2] at h
            have h2u1 : fU (shift j₂) = u₁ := (congrArg Subtype.val h).symm
            rcases hpair with ⟨hi0u1, _⟩ | ⟨hi0u2, _⟩
            · exact False.elim (hshift_ne_i0 j₂ (fU.injective (h2u1.trans hi0u1.symm)))
            · exact False.elim (hshift_ne_i0 j₁ (fU.injective (h1u2.trans hi0u2.symm)))
          · rw [hπ_ne _ h1u2, h2u2, hπ_u₂] at h
            have h1u1 : fU (shift j₁) = u₁ := congrArg Subtype.val h
            rcases hpair with ⟨hi0u1, _⟩ | ⟨hi0u2, _⟩
            · exact False.elim (hshift_ne_i0 j₁ (fU.injective (h1u1.trans hi0u1.symm)))
            · exact False.elim (hshift_ne_i0 j₂ (fU.injective (h2u2.trans hi0u2.symm)))
          · rw [hπ_ne _ h1u2, hπ_ne _ h2u2] at h
            exact hshift_inj (fU.injective (congrArg Subtype.val h))⟩
      have hsucc_eq : ∀ j : Fin (k - 1),
          gU ⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ =
          π (fU ⟨((shift j).val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
        intro j
        by_cases hlast : j.val + 1 < k - 1
        · have hidx : (⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (k - 1)) =
              ⟨j.val + 1, hlast⟩ := Fin.ext (Nat.mod_eq_of_lt hlast)
          rw [hidx]
          change π (fU (shift ⟨j.val + 1, hlast⟩)) = _
          congr 2; ext; dsimp [shift]
          rw [Nat.mod_add_mod]; congr 1
        · have hidx0 : (⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (k - 1)) =
              ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp
            rw [show j.val + 1 = k - 1 by omega, Nat.mod_self]
          have hnext_i0 : (⟨((shift j).val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ := by
            apply Fin.ext; dsimp [shift]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show i₀.val + 1 + j.val + 1 = i₀.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
          rw [hidx0, hnext_i0]
          change π (fU (shift ⟨0, by omega⟩)) = π (fU i₀)
          rw [hshift_zero, hπ_i1, hπ_i0]
      have hconfH : IsConformalCycle H gU gW := by
        refine ⟨fun j ↦ hπ_adj _ _ (h1 (shift j)), fun j ↦ ?_, ?_⟩
        · rw [hsucc_eq j]
          exact hπ_adj _ _ (h2 (shift j))
        · have hu1_mem : u₁ ∈ Set.range fU := by
            rcases hpair with ⟨h0, _⟩ | ⟨_, h1'⟩
            · exact ⟨i₀, h0⟩
            · exact ⟨i₁, h1'⟩
          have hu2_mem : u₂ ∈ Set.range fU := by
            rcases hpair with ⟨_, h1'⟩ | ⟨h0, _⟩
            · exact ⟨i₁, h1'⟩
            · exact ⟨i₀, h0⟩
          have hrangeU : ∀ u : {u : U // u ≠ u₂}, u ∈ Set.range gU ↔ u.val ∈ Set.range fU := by
            intro u
            constructor
            · rintro ⟨j, hj⟩
              by_cases hju2 : fU (shift j) = u₂
              · have hv : (gU j).val = u₁ := by change (π (fU (shift j))).val = u₁; rw [hju2, hπ_u₂]
                rw [← hj, hv]; exact hu1_mem
              · have hv : (gU j).val = fU (shift j) := by
                  change (π (fU (shift j))).val = _; rw [hπ_ne _ hju2]
                rw [← hj, hv]; exact ⟨shift j, rfl⟩
            · rintro ⟨i, hi⟩
              by_cases hi_eq : i = i₀
              · subst hi_eq
                refine ⟨⟨0, by omega⟩, ?_⟩
                change π (fU (shift ⟨0, by omega⟩)) = u
                rw [hshift_zero, hπ_i1]
                ext; dsimp
                rcases hpair with ⟨h0, _⟩ | ⟨h0, _⟩
                · exact h0.symm.trans hi
                · exact False.elim (u.prop (hi.symm.trans h0))
              · rcases hshift_mem i hi_eq with ⟨j, rfl⟩
                refine ⟨j, ?_⟩
                change π (fU (shift j)) = u
                have hne2 : fU (shift j) ≠ u₂ := fun h ↦ u.prop (hi.symm.trans h)
                rw [hπ_ne _ hne2]
                exact Subtype.ext hi
          have hrangeW : ∀ w : {w : W // w ≠ w₀}, w ∈ Set.range gW ↔ w.val ∈ Set.range fW := by
            intro w
            constructor
            · rintro ⟨j, hj⟩; exact ⟨shift j, congrArg Subtype.val hj⟩
            · rintro ⟨i, hi⟩
              have hi_ne : i ≠ i₀ := fun h ↦ w.prop (hi.symm.trans (h ▸ hi₀))
              rcases hshift_mem i hi_ne with ⟨j, rfl⟩
              exact ⟨j, Subtype.ext hi⟩
          let eU_rest : {u : {u : U // u ≠ u₂} // u ∉ Set.range gU} ≃
              {u : U // u ∉ Set.range fU} :=
            { toFun := fun u ↦ ⟨u.val.val, fun h ↦ u.prop ((hrangeU u.val).mpr h)⟩
              invFun := fun u ↦ ⟨⟨u.val, fun h ↦ u.prop (h ▸ hu2_mem)⟩,
                fun h ↦ u.prop ((hrangeU _).mp h)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let eW_rest : {w : {w : W // w ≠ w₀} // w ∉ Set.range gW} ≃
              {w : W // w ∉ Set.range fW} :=
            { toFun := fun w ↦ ⟨w.val.val, fun h ↦ w.prop ((hrangeW w.val).mpr h)⟩
              invFun := fun w ↦ ⟨⟨w.val, fun h ↦ w.prop (h ▸ ⟨i₀, hi₀⟩)⟩,
                fun h ↦ w.prop ((hrangeW _).mp h)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let M_H := eU_rest.trans (M_rest.trans eW_rest.symm)
          refine ⟨⟨M_H, fun u ↦ ?_⟩⟩
          have hadj := hM_rest (eU_rest u)
          have hne_u1 : u.val.val ≠ u₁ := fun h ↦ (eU_rest u).prop (h ▸ hu1_mem)
          simpa [M_H, eU_rest, eW_rest, H, bicontractW, hne_u1] using hadj
      have hH_par := hσH (k - 1) (by omega) gU gW hconfH
      have hsum_eq : bipCycleSignSum σG (by omega) fU fW =
          1 + bipCycleSignSum σH (by omega) gU gW := by
        unfold bipCycleSignSum
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        have herase : Finset.univ.erase i₀ = Finset.univ.image shift := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
          constructor
          · exact hshift_mem i
          · rintro ⟨j, rfl⟩; exact hshift_ne_i0 j
        rw [herase, Finset.sum_image (fun a _ b _ h ↦ hshift_inj h)]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        have hfw_ne : fW (shift j) ≠ w₀ := (gW j).prop
        have h1s : σG (fU (shift j)) (fW (shift j)) = σH (gU j) (gW j) := by
          simp only [σG, hfw_ne, ↓reduceDIte]; rfl
        have h2s : σG (fU ⟨((shift j).val + 1) % k, Nat.mod_lt _ (by omega)⟩) (fW (shift j)) =
            σH (gU ⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩) (gW j) := by
          rw [hsucc_eq j]
          simp only [σG, hfw_ne, ↓reduceDIte]; rfl
        rw [h1s, h2s]
      rw [hsum_eq]
      omega
  · -- Case 1: w₀ ∉ Set.range fW
    let uStar : {u : U // u ∉ Set.range fU} := M_rest.symm ⟨w₀, hw0⟩
    have huStar_w0 : M_rest uStar = ⟨w₀, hw0⟩ := M_rest.apply_symm_apply ⟨w₀, hw0⟩
    have huStar_adj : G.adj uStar.val w₀ := by
      have := hM_rest uStar; rwa [huStar_w0] at this
    have huStar_eq : uStar.val = u₁ ∨ uStar.val = u₂ := (hdeg.2 uStar.val).mp huStar_adj
    have hnot_both : ¬ (u₁ ∈ Set.range fU ∧ u₂ ∈ Set.range fU) := by
      rintro ⟨h1m, h2m⟩
      rcases huStar_eq with h | h
      · exact uStar.prop (h ▸ h1m)
      · exact uStar.prop (h ▸ h2m)
    let gU : Fin k ↪ {u : U // u ≠ u₂} :=
      ⟨fun i ↦ π (fU i), by
        intro i j h
        dsimp only at h
        by_cases h1u2 : fU i = u₂ <;> by_cases h2u2 : fU j = u₂
        · exact fU.injective (h1u2.trans h2u2.symm)
        · rw [h1u2, hπ_u₂, hπ_ne _ h2u2] at h
          exact False.elim (hnot_both ⟨⟨j, (congrArg Subtype.val h).symm⟩, ⟨i, h1u2⟩⟩)
        · rw [hπ_ne _ h1u2, h2u2, hπ_u₂] at h
          exact False.elim (hnot_both ⟨⟨i, congrArg Subtype.val h⟩, ⟨j, h2u2⟩⟩)
        · rw [hπ_ne _ h1u2, hπ_ne _ h2u2] at h
          exact fU.injective (congrArg Subtype.val h)⟩
    let gW : Fin k ↪ {w : W // w ≠ w₀} :=
      ⟨fun i ↦ ⟨fW i, fun h ↦ hw0 ⟨i, h⟩⟩,
        fun i j h ↦ fW.injective (congrArg Subtype.val h)⟩
    have hrangeW : ∀ w : {w : W // w ≠ w₀}, w ∈ Set.range gW ↔ w.val ∈ Set.range fW := by
      intro w
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, congrArg Subtype.val hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
    let eW_rest : {w : {w : W // w ≠ w₀} // w ∉ Set.range gW} ≃
        {w : {w : W // w ∉ Set.range fW} // w.val ≠ w₀} :=
      { toFun := fun w ↦ ⟨⟨w.val.val, fun h ↦ w.prop ((hrangeW w.val).mpr h)⟩, w.val.prop⟩
        invFun := fun w ↦ ⟨⟨w.val.val, w.prop⟩, fun h ↦ w.val.prop ((hrangeW _).mp h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hM_ne_w0 : ∀ u : {u : U // u ∉ Set.range fU}, u ≠ uStar → (M_rest u).val ≠ w₀ := by
      intro u hu h
      apply hu
      apply M_rest.injective
      rw [huStar_w0]
      exact Subtype.ext h
    have hM_inv_ne_uStar : ∀ w : {w : W // w ∉ Set.range fW}, w.val ≠ w₀ → M_rest.symm w ≠ uStar := by
      intro w hw h
      apply hw
      have := congrArg M_rest h
      rw [M_rest.apply_symm_apply, huStar_w0] at this
      exact congrArg Subtype.val this
    let M_sub : {u : {u : U // u ∉ Set.range fU} // u ≠ uStar} ≃
        {w : {w : W // w ∉ Set.range fW} // w.val ≠ w₀} :=
      { toFun := fun u ↦ ⟨M_rest u.val, hM_ne_w0 u.val u.prop⟩
        invFun := fun w ↦ ⟨M_rest.symm w.val, hM_inv_ne_uStar w.val w.prop⟩
        left_inv := fun u ↦ Subtype.ext (M_rest.symm_apply_apply u.val)
        right_inv := fun w ↦ Subtype.ext (M_rest.apply_symm_apply w.val) }
    have hconfH : IsConformalCycle H gU gW := by
      refine ⟨fun i ↦ hπ_adj _ _ (h1 i), fun i ↦ hπ_adj _ _ (h2 i), ?_⟩
      rcases huStar_eq with hu1 | hu2
      · -- Subcase 1b: uStar.val = u₁
        have hu1_not : u₁ ∉ Set.range fU := hu1 ▸ uStar.prop
        let τ : {u : {u : U // u ≠ u₂} // u ∉ Set.range gU} ≃
            {u : {u : U // u ∉ Set.range fU} // u ≠ uStar} :=
          { toFun := fun u ↦
              if h : u.val.val = u₁ then
                ⟨⟨u₂, fun ⟨i, hi⟩ ↦ u.prop ⟨i, by
                  change π (fU i) = u.val
                  rw [hi, hπ_u₂]
                  exact Subtype.ext h.symm⟩⟩,
                  fun h' ↦ hne (hu1.symm.trans (congrArg Subtype.val h').symm)⟩
              else
                ⟨⟨u.val.val, fun ⟨i, hi⟩ ↦ u.prop ⟨i, by
                  change π (fU i) = u.val
                  have hne2 : fU i ≠ u₂ := fun h2' ↦ u.val.prop (hi.symm.trans h2')
                  rw [hπ_ne _ hne2]
                  exact Subtype.ext hi⟩⟩,
                  fun h' ↦ h ((congrArg Subtype.val h').trans hu1)⟩
            invFun := fun x ↦
              if h : x.val.val = u₂ then
                ⟨⟨u₁, hne⟩, fun ⟨i, hi⟩ ↦ by
                  change π (fU i) = ⟨u₁, hne⟩ at hi
                  by_cases hiu2 : fU i = u₂
                  · exact x.val.prop ⟨i, hiu2.trans h.symm⟩
                  · rw [hπ_ne _ hiu2] at hi
                    exact hu1_not ⟨i, congrArg Subtype.val hi⟩⟩
              else
                ⟨⟨x.val.val, h⟩, fun ⟨i, hi⟩ ↦ by
                  change π (fU i) = ⟨x.val.val, h⟩ at hi
                  by_cases hiu2 : fU i = u₂
                  · rw [hiu2, hπ_u₂] at hi
                    have hx1 : x.val.val = u₁ := (congrArg Subtype.val hi).symm
                    exact x.prop (Subtype.ext (hx1.trans hu1.symm))
                  · rw [hπ_ne _ hiu2] at hi
                    exact x.val.prop ⟨i, congrArg Subtype.val hi⟩⟩
            left_inv := fun u ↦ by
              by_cases h : u.val.val = u₁
              · simp [h]; ext; exact h.symm
              · simp [h, u.val.prop]
            right_inv := fun x ↦ by
              by_cases h : x.val.val = u₂
              · simp [h]; ext; exact h.symm
              · have hx1 : x.val.val ≠ u₁ := fun h1' ↦ x.prop (Subtype.ext (h1'.trans hu1.symm))
                simp [h, hx1] }
        let M_H := τ.trans (M_sub.trans eW_rest.symm)
        refine ⟨⟨M_H, fun u ↦ ?_⟩⟩
        have hadj := hM_rest (τ u).val
        by_cases h : u.val.val = u₁
        · have hτ : (τ u).val.val = u₂ := by simp [τ, h]
          rw [hτ] at hadj
          simpa [M_H, M_sub, eW_rest, H, bicontractW, h] using Or.inr hadj
        · have hτ : (τ u).val.val = u.val.val := by simp [τ, h]
          rw [hτ] at hadj
          simpa [M_H, M_sub, eW_rest, H, bicontractW, h] using hadj
      · -- Subcase 1a: uStar.val = u₂
        have hu2_not : u₂ ∉ Set.range fU := hu2 ▸ uStar.prop
        have hrangeU : ∀ u : {u : U // u ≠ u₂}, u ∈ Set.range gU ↔ u.val ∈ Set.range fU := by
          intro u
          constructor
          · rintro ⟨i, hi⟩
            have hiu2 : fU i ≠ u₂ := fun h ↦ hu2_not ⟨i, h⟩
            have hgi : (gU i).val = fU i := by change (π (fU i)).val = _; rw [hπ_ne _ hiu2]
            exact ⟨i, hgi.symm.trans (congrArg Subtype.val hi)⟩
          · rintro ⟨i, hi⟩
            have hiu2 : fU i ≠ u₂ := fun h ↦ hu2_not ⟨i, h⟩
            exact ⟨i, by change π (fU i) = u; rw [hπ_ne _ hiu2]; exact Subtype.ext hi⟩
        let τ : {u : {u : U // u ≠ u₂} // u ∉ Set.range gU} ≃
            {u : {u : U // u ∉ Set.range fU} // u ≠ uStar} :=
          { toFun := fun u ↦
              ⟨⟨u.val.val, fun h ↦ u.prop ((hrangeU u.val).mpr h)⟩,
                fun h ↦ u.val.prop ((congrArg Subtype.val h).trans hu2)⟩
            invFun := fun x ↦
              ⟨⟨x.val.val, fun h ↦ x.prop (Subtype.ext (h.trans hu2.symm))⟩,
                fun h ↦ x.val.prop ((hrangeU _).mp h)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let M_H := τ.trans (M_sub.trans eW_rest.symm)
        refine ⟨⟨M_H, fun u ↦ ?_⟩⟩
        have hadj := hM_rest (τ u).val
        have hτ : (τ u).val.val = u.val.val := rfl
        rw [hτ] at hadj
        by_cases h1u : u.val.val = u₁
        · simpa [M_H, M_sub, eW_rest, H, bicontractW, h1u] using Or.inl (h1u ▸ hadj)
        · simpa [M_H, M_sub, eW_rest, H, bicontractW, h1u] using hadj
    have hsum_eq : bipCycleSignSum σG (by omega) fU fW =
        bipCycleSignSum σH (by omega) gU gW := by
      unfold bipCycleSignSum
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      have hfw_ne : fW i ≠ w₀ := (gW i).prop
      have h1s : σG (fU i) (fW i) = σH (gU i) (gW i) := by
        simp only [σG, hfw_ne, ↓reduceDIte]; rfl
      have h2s : σG (fU ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (fW i) =
          σH (gU ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (gW i) := by
        simp only [σG, hfw_ne, ↓reduceDIte]; rfl
      rw [h1s, h2s]
    rw [hsum_eq]
    exact hσH k hk gU gW hconfH

/-- **Exact bidirectional Pfaffian invariance under degree-2 W-bicontraction:** -/
theorem hasBipartitePfaffianSigning_bicontractW_iff {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {w₀ : W} {u₁ u₂ : U}
    (hdeg : HasDegTwoW G w₀ u₁ u₂) :
    HasBipartitePfaffianSigning (bicontractW G w₀ u₁ u₂) ↔ HasBipartitePfaffianSigning G :=
  ⟨hasBipartitePfaffianSigning_of_bicontractW_degTwo hdeg,
   hasBipartitePfaffianSigning_of_bicontractW hdeg.1
     ((hdeg.2 u₁).mpr (Or.inl rfl)) ((hdeg.2 u₂).mpr (Or.inr rfl))⟩

/-- **Exact bidirectional Pfaffian invariance under degree-2 U-bicontraction:** -/
theorem hasBipartitePfaffianSigning_bicontractU_iff {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ : U} {w₁ w₂ : W}
    (hdeg : HasDegTwoU G u₀ w₁ w₂) :
    HasBipartitePfaffianSigning (bicontractU G u₀ w₁ w₂) ↔ HasBipartitePfaffianSigning G := by
  rw [bicontractU, ← hasBipartitePfaffianSigning_dual,
      hasBipartitePfaffianSigning_bicontractW_iff (G := G.dual) hdeg]
  exact hasBipartitePfaffianSigning_dual.symm

/-- **Exact characterization of BraceRetractStepAt on Pfaffian signings (all 4 constructors):**
Every bicontraction in a McCuaig retraction step is lossless for Pfaffian signings, so
H admits a bipartite Pfaffian signing iff deleteEdge G u₀ w₀ does. -/
theorem hasBipartitePfaffianSigning_iff_deleteEdge_of_retractAt {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {u₀ : U} {w₀ : W} {H : BipGraph U' W'}
    (hr : BraceRetractStepAt G u₀ w₀ H) :
    HasBipartitePfaffianSigning H ↔ HasBipartitePfaffianSigning (deleteEdge G u₀ w₀) := by
  cases hr with
  | del _ => exact Iff.rfl
  | delBicontractW _ hdeg =>
    exact hasBipartitePfaffianSigning_bicontractW_iff hdeg
  | delBicontractU _ _ hdeg =>
    exact hasBipartitePfaffianSigning_bicontractU_iff hdeg
  | delBicontractBoth _ _ hdegW _ _ _ hdegU =>
    exact (hasBipartitePfaffianSigning_bicontractU_iff hdegU).trans
      (hasBipartitePfaffianSigning_bicontractW_iff hdegW)

/-- No 6-step sequence in {1, 3} mod 7 summing to 0 has all 6 partial sums distinct. -/
private lemma heawood_six_step_repeat :
    ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      let d : Bool → Fin 7 := fun b ↦ if b then 3 else 1
      let s1 := d b0
      let s2 := s1 + d b1
      let s3 := s2 + d b2
      let s4 := s3 + d b3
      let s5 := s4 + d b4
      let s6 := s5 + d b5
      s6 = 0 →
      (s1 = 0 ∨ s2 = 0 ∨ s3 = 0 ∨ s4 = 0 ∨ s5 = 0 ∨
       s1 = s2 ∨ s1 = s3 ∨ s1 = s4 ∨ s1 = s5 ∨
       s2 = s3 ∨ s2 = s4 ∨ s2 = s5 ∨
       s3 = s4 ∨ s3 = s5 ∨ s4 = s5) := by
  decide

/-- HeawoodGraph.digraph (Equiv.refl (Fin 7)) has no even directed cycle. -/
theorem not_hasEvenDirectedCycle_heawoodGraph :
    ¬ HasEvenDirectedCycle (HeawoodGraph.digraph (Equiv.refl (Fin 7))) := by
  rintro ⟨m, hm, f, hf⟩
  have hle : 2 * m ≤ 7 := by
    have := Fintype.card_le_of_injective f f.injective
    simpa using this
  have hd : ∀ i : Fin (2 * m),
      f i - f ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = 1 ∨
      f i - f ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = 3 := by
    intro i
    rcases hf i with ⟨hne, hadj⟩
    rcases hadj with h0 | h1 | h3
    · exfalso; apply hne; exact sub_eq_zero.mp h0
    · exact Or.inl h1
    · exact Or.inr h3
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · have h0 := hd ⟨0, by omega⟩
    have h1 := hd ⟨1, by omega⟩
    have hsum : (f ⟨0, by omega⟩ - f ⟨1, by omega⟩) +
                (f ⟨1, by omega⟩ - f ⟨0, by omega⟩) = 0 := by abel
    have himp : ∀ a b : Fin 7, (a = 1 ∨ a = 3) → (b = 1 ∨ b = 3) → a + b ≠ 0 := by decide
    exact himp _ _ h0 h1 hsum
  · have h0 := hd ⟨0, by omega⟩
    have h1 := hd ⟨1, by omega⟩
    have h2 := hd ⟨2, by omega⟩
    have h3 := hd ⟨3, by omega⟩
    have hsum : (f ⟨0, by omega⟩ - f ⟨1, by omega⟩) +
                (f ⟨1, by omega⟩ - f ⟨2, by omega⟩) +
                (f ⟨2, by omega⟩ - f ⟨3, by omega⟩) +
                (f ⟨3, by omega⟩ - f ⟨0, by omega⟩) = 0 := by abel
    have himp : ∀ a b c d : Fin 7, (a = 1 ∨ a = 3) → (b = 1 ∨ b = 3) →
        (c = 1 ∨ c = 3) → (d = 1 ∨ d = 3) → a + b + c + d ≠ 0 := by decide
    exact himp _ _ _ _ h0 h1 h2 h3 hsum
  · let d : Fin 6 → Fin 7 := fun i ↦ f i - f ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
    let b : Fin 6 → Bool := fun i ↦ decide (d i = 3)
    have hdb : ∀ i : Fin 6, d i = (if b i then 3 else 1) := by
      intro i
      rcases hd i with h1 | h3
      · have hne13 : (1 : Fin 7) ≠ 3 := by decide
        simp [b, d, h1, hne13]
      · simp [b, d, h3]
    have hs1 : (if b 0 then (3 : Fin 7) else 1) = f 0 - f 1 := (hdb 0).symm
    have hs2 : (if b 0 then (3 : Fin 7) else 1) + (if b 1 then 3 else 1) = f 0 - f 2 := by
      rw [← hdb 0, ← hdb 1]; dsimp [d]; abel
    have hs3 : (if b 0 then (3 : Fin 7) else 1) + (if b 1 then 3 else 1) +
        (if b 2 then 3 else 1) = f 0 - f 3 := by
      rw [← hdb 0, ← hdb 1, ← hdb 2]; dsimp [d]; abel
    have hs4 : (if b 0 then (3 : Fin 7) else 1) + (if b 1 then 3 else 1) +
        (if b 2 then 3 else 1) + (if b 3 then 3 else 1) = f 0 - f 4 := by
      rw [← hdb 0, ← hdb 1, ← hdb 2, ← hdb 3]; dsimp [d]; abel
    have hs5 : (if b 0 then (3 : Fin 7) else 1) + (if b 1 then 3 else 1) +
        (if b 2 then 3 else 1) + (if b 3 then 3 else 1) +
        (if b 4 then 3 else 1) = f 0 - f 5 := by
      rw [← hdb 0, ← hdb 1, ← hdb 2, ← hdb 3, ← hdb 4]; dsimp [d]; abel
    have hs6 : (if b 0 then (3 : Fin 7) else 1) + (if b 1 then 3 else 1) +
        (if b 2 then 3 else 1) + (if b 3 then 3 else 1) +
        (if b 4 then 3 else 1) + (if b 5 then 3 else 1) = 0 := by
      rw [← hdb 0, ← hdb 1, ← hdb 2, ← hdb 3, ← hdb 4, ← hdb 5]; dsimp [d]; abel
    have hrep := heawood_six_step_repeat (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) hs6
    dsimp only at hrep
    rw [hs5, hs4, hs3, hs2, hs1] at hrep
    have hfin : ∀ i j : Fin 6, i ≠ j → f 0 - f i ≠ f 0 - f j := by
      intro i j hij h
      exact hij (f.injective (sub_right_injective h))
    have hfin0 : ∀ i : Fin 6, i ≠ 0 → f 0 - f i ≠ 0 := by
      intro i hi h
      exact hi (f.injective (sub_eq_zero.mp h).symm)
    rcases hrep with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hfin0 1 (by decide) h
    · exact hfin0 2 (by decide) h
    · exact hfin0 3 (by decide) h
    · exact hfin0 4 (by decide) h
    · exact hfin0 5 (by decide) h
    · exact hfin 1 2 (by decide) h
    · exact hfin 1 3 (by decide) h
    · exact hfin 1 4 (by decide) h
    · exact hfin 1 5 (by decide) h
    · exact hfin 2 3 (by decide) h
    · exact hfin 2 4 (by decide) h
    · exact hfin 2 5 (by decide) h
    · exact hfin 3 4 (by decide) h
    · exact hfin 3 5 (by decide) h
    · exact hfin 4 5 (by decide) h

/-- **HeawoodGraph.toBipGraph admits a bipartite Pfaffian signing:** -/
theorem hasBipartitePfaffianSigning_heawoodGraph :
    HasBipartitePfaffianSigning HeawoodGraph.toBipGraph := by
  have hM : ∀ u : Fin 7, HeawoodGraph.toBipGraph.adj u ((Equiv.refl (Fin 7)) u) := by
    intro u; left; simp
  rw [hasBipartitePfaffianSigning_iff_hasPfaffianSigning HeawoodGraph.toBipGraph
    (Equiv.refl (Fin 7)) hM]
  exact hasPfaffianSigning_of_no_even_dicycle not_hasEvenDirectedCycle_heawoodGraph

/-- **The Heawood retraction to H ≅ biwheel 4:** BOTH HeawoodGraph and H are Pfaffian braces,
and H is a D1 matching minor of HeawoodGraph (under the current HasMatchingMinor, which includes
bicontraction constructors). -/
theorem heawood_retract_pfaffian_hasMatchingMinor :
    ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
      (H : BipGraph U' W'),
      HeawoodGraph.toBipGraph.IsBrace ∧
      H.IsBrace ∧
      Nonempty (BipGraph.Iso (biwheel 4 (by omega)) H) ∧
      BraceRetractStepAt HeawoodGraph.toBipGraph 0 0 H ∧
      HasBraceRetract HeawoodGraph.toBipGraph H ∧
      HasMatchingMinor H HeawoodGraph.toBipGraph ∧
      HasBipartitePfaffianSigning HeawoodGraph.toBipGraph ∧
      HasBipartitePfaffianSigning H := by
  rcases heawood_retract_hasMatchingMinor with
    ⟨U', W', _, _, _, _, H, hGb, hHb, hiso, hstep, hret, hmm⟩
  exact ⟨U', W', inferInstance, inferInstance, inferInstance, inferInstance, H,
    hGb, hHb, hiso, hstep, hret, hmm,
    hasBipartitePfaffianSigning_heawoodGraph,
    hasBipartitePfaffianSigning_of_hasBraceRetract hret hasBipartitePfaffianSigning_heawoodGraph⟩

/-- Corollary: biwheel 4 admits a bipartite Pfaffian signing. -/
theorem hasBipartitePfaffianSigning_biwheel_four :
    HasBipartitePfaffianSigning (biwheel 4 (by omega)) := by
  rcases heawood_retract_pfaffian_hasMatchingMinor with
    ⟨_, _, _, _, _, _, H, _, _, ⟨hiso⟩, _, _, _, _, hpfH⟩
  exact hasBipartitePfaffianSigning_of_iso hiso hpfH

/-- Helper: biwheel 3 (Q₃) admits a bipartite Pfaffian signing. -/
theorem hasBipartitePfaffianSigning_biwheel_three :
    HasBipartitePfaffianSigning (biwheel 3 (le_refl 3)) := by
  let M : Option (Fin 3) ≃ Option (Fin 3) := Equiv.swap none (some 0)
  have hM : ∀ u : Option (Fin 3), (biwheel 3 (le_refl 3)).adj u (M u) := by
    intro u
    cases u with
    | none => simp [M, biwheel]
    | some i =>
      fin_cases i
      · simp [M, biwheel]
      · left; rfl
      · left; rfl
  rw [hasBipartitePfaffianSigning_iff_hasPfaffianSigning (biwheel 3 (le_refl 3)) M hM]
  let _ : DecidableRel (biwheel 3 (le_refl 3)).adj := (biwheel 3 (le_refl 3)).decAdj
  let s : Option (Fin 3) → Option (Fin 3) → Bool := fun u v ↦
    (v = none ∧ u = some 1) ∨ (v = some 0 ∧ u = some 2) ∨ (v = some 1 ∧ u = some 0)
  refine ⟨s, fun k hk f hf ↦ ?_⟩
  have hle : k ≤ 4 := by
    have := Fintype.card_le_of_injective f f.injective
    simpa using this
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hcheck : ∀ (g : Fin 2 → Option (Fin 3)),
        Function.Injective g →
        (∀ i : Fin 2, g i ≠ g ⟨(i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ ∧
          (biwheel 3 (le_refl 3)).adj (g ⟨(i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩) (M (g i))) →
        cycleSignSum s (by omega) g % 2 = (2 + 1) % 2 := by
      decide
    exact hcheck f f.injective hf
  · have hcheck : ∀ (g : Fin 3 → Option (Fin 3)),
        Function.Injective g →
        (∀ i : Fin 3, g i ≠ g ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ ∧
          (biwheel 3 (le_refl 3)).adj (g ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) (M (g i))) →
        cycleSignSum s (by omega) g % 2 = (3 + 1) % 2 := by
      decide
    exact hcheck f f.injective hf
  · have hcheck : ∀ (a b c d : Option (Fin 3)),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (biwheel 3 (le_refl 3)).adj b (M a) →
        (biwheel 3 (le_refl 3)).adj c (M b) →
        (biwheel 3 (le_refl 3)).adj d (M c) →
        (biwheel 3 (le_refl 3)).adj a (M d) →
        ((if s a b then 1 else 0) + (if s b c then 1 else 0) +
         (if s c d then 1 else 0) + (if s d a then 1 else 0)) % 2 = 1 := by
      intro a b c d h1 h2 h3 h4 h5 h6 ha hb hc hd
      fin_cases a <;> fin_cases b <;> (try exact absurd rfl h1) <;>
        fin_cases c <;> (try exact absurd rfl h2) <;> (try exact absurd rfl h4) <;>
        fin_cases d <;> (try exact absurd rfl h3) <;> (try exact absurd rfl h5) <;>
        (try exact absurd rfl h6) <;>
        simp [M, Equiv.swap_apply_def, biwheel, finPred, s] at ha hb hc hd ⊢
    have hpar := hcheck (f 0) (f 1) (f 2) (f 3)
      (fun h ↦ by have := f.injective h; omega)
      (fun h ↦ by have := f.injective h; omega)
      (fun h ↦ by have := f.injective h; omega)
      (fun h ↦ by have := f.injective h; omega)
      (fun h ↦ by have := f.injective h; omega)
      (fun h ↦ by have := f.injective h; omega)
      (hf 0).2 (hf 1).2 (hf 2).2 (hf 3).2
    unfold cycleSignSum
    rw [Fin.sum_univ_four]
    exact hpar

/-- Adding the hub-to-hub edge (none, none) to biwheel 3 produces a non-Pfaffian brace. -/
theorem not_hasBipartitePfaffianSigning_addEdge_biwheel_three :
    ¬ HasBipartitePfaffianSigning (addEdge (biwheel 3 (le_refl 3)) none none) := by
  let G := addEdge (biwheel 3 (le_refl 3)) none none
  have hM : ∀ u : Option (Fin 3), G.adj u ((Equiv.refl (Option (Fin 3))) u) := by
    intro u
    cases u with
    | none => right; exact ⟨rfl, rfl⟩
    | some i => left; exact Or.inl rfl
  rw [hasBipartitePfaffianSigning_iff_hasPfaffianSigning G (Equiv.refl (Option (Fin 3))) hM]
  rintro ⟨s, hs⟩
  let v0 : Option (Fin 3) := none
  let v1 : Option (Fin 3) := some 0
  let v2 : Option (Fin 3) := some 1
  let v3 : Option (Fin 3) := some 2
  let c1 : Fin 2 ↪ Option (Fin 3) :=
    ⟨![v1, v0], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [v0, v1]⟩
  let c2 : Fin 4 ↪ Option (Fin 3) :=
    ⟨![v2, v3, v1, v0], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [v0, v1, v2, v3]⟩
  let c3 : Fin 2 ↪ Option (Fin 3) :=
    ⟨![v2, v0], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [v0, v2]⟩
  let c4 : Fin 3 ↪ Option (Fin 3) :=
    ⟨![v1, v2, v0], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [v0, v1, v2]⟩
  let c5 : Fin 3 ↪ Option (Fin 3) :=
    ⟨![v2, v3, v1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [v1, v2, v3]⟩
  have hD : ∀ u v : Option (Fin 3),
      (G.digraph (Equiv.refl (Option (Fin 3)))) u v ↔ u ≠ v ∧ G.adj v u := fun _ _ ↦ Iff.rfl
  let _ : DecidableRel (biwheel 3 (le_refl 3)).adj := (biwheel 3 (le_refl 3)).decAdj
  have h1 := hs 2 (by omega) c1 (by
    intro i; rw [hD]; fin_cases i <;>
      exact ⟨by dsimp [c1, v0, v1]; decide, by left; dsimp [c1, v0, v1]; decide⟩)
  have h2 := hs 4 (by omega) c2 (by
    intro i; rw [hD]; fin_cases i <;>
      exact ⟨by dsimp [c2, v0, v1, v2, v3]; decide, by left; dsimp [c2, v0, v1, v2, v3]; decide⟩)
  have h3 := hs 2 (by omega) c3 (by
    intro i; rw [hD]; fin_cases i <;>
      exact ⟨by dsimp [c3, v0, v2]; decide, by left; dsimp [c3, v0, v2]; decide⟩)
  have h4 := hs 3 (by omega) c4 (by
    intro i; rw [hD]; fin_cases i <;>
      exact ⟨by dsimp [c4, v0, v1, v2]; decide, by left; dsimp [c4, v0, v1, v2]; decide⟩)
  have h5 := hs 3 (by omega) c5 (by
    intro i; rw [hD]; fin_cases i <;>
      exact ⟨by dsimp [c5, v1, v2, v3]; decide, by left; dsimp [c5, v1, v2, v3]; decide⟩)
  have h1' : ((if s v1 v0 then 1 else 0) + (if s v0 v1 then 1 else 0)) % 2 = 1 := by
    rw [cycleSignSum, Fin.sum_univ_two] at h1; exact h1
  have h2' : ((if s v2 v3 then 1 else 0) + (if s v3 v1 then 1 else 0) +
      (if s v1 v0 then 1 else 0) + (if s v0 v2 then 1 else 0)) % 2 = 1 := by
    rw [cycleSignSum, Fin.sum_univ_four] at h2; exact h2
  have h3' : ((if s v2 v0 then 1 else 0) + (if s v0 v2 then 1 else 0)) % 2 = 1 := by
    rw [cycleSignSum, Fin.sum_univ_two] at h3; exact h3
  have h4' : ((if s v1 v2 then 1 else 0) + (if s v2 v0 then 1 else 0) +
      (if s v0 v1 then 1 else 0)) % 2 = 0 := by
    rw [cycleSignSum, Fin.sum_univ_three] at h4; exact h4
  have h5' : ((if s v2 v3 then 1 else 0) + (if s v3 v1 then 1 else 0) +
      (if s v1 v2 then 1 else 0)) % 2 = 0 := by
    rw [cycleSignSum, Fin.sum_univ_three] at h5; exact h5
  omega

/-- **Disproof of the converse for BraceRetractStepAt (del constructor, restricted to braces):**
Even when BOTH G and H are braces (|U| = |U'| = 4), H being Pfaffian does NOT imply G is Pfaffian. -/
theorem not_forall_retractAt_converse_pfaffian :
    ¬ (∀ {U W U' W' : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
        [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
        (G : BipGraph U W) (u₀ : U) (w₀ : W) (H : BipGraph U' W'),
        G.IsBrace → H.IsBrace → BraceRetractStepAt G u₀ w₀ H →
        HasBipartitePfaffianSigning H → HasBipartitePfaffianSigning G) := by
  intro hall
  let H := biwheel 3 (le_refl 3)
  let G := addEdge H none none
  have hHb : H.IsBrace := biwheel_isBrace 3 (le_refl 3)
  have hGb : G.IsBrace := isBrace_addEdge hHb none none
  have hadj : G.adj none none := Or.inr ⟨rfl, rfl⟩
  have hdel : deleteEdge G none none = H := deleteEdge_addEdge_of_not_adj (by simp [H, biwheel])
  have hstep : BraceRetractStepAt G none none H := hdel ▸ BraceRetractStepAt.del hadj
  exact not_hasBipartitePfaffianSigning_addEdge_biwheel_three
    (hall G none none H hGb hHb hstep hasBipartitePfaffianSigning_biwheel_three)

/-- **Disproof of the converse for BraceRetractStep (restricted to braces):** -/
theorem not_forall_retractStep_converse_pfaffian :
    ¬ (∀ {U W U' W' : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
        [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
        (G : BipGraph U W) (H : BipGraph U' W'),
        G.IsBrace → H.IsBrace → BraceRetractStep G H →
        HasBipartitePfaffianSigning H → HasBipartitePfaffianSigning G) := by
  intro hall
  apply not_forall_retractAt_converse_pfaffian
  intro U W U' W' _ _ _ _ _ _ _ _ G u₀ w₀ H hGb hHb hr hpfH
  exact hall G H hGb hHb ⟨u₀, w₀, hr⟩ hpfH

/-- **Disproof of the converse for HasBraceRetract (restricted to braces):** -/
theorem not_forall_hasBraceRetract_converse_pfaffian :
    ¬ (∀ {U W U' W' : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
        [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
        (G : BipGraph U W) (H : BipGraph U' W'),
        G.IsBrace → H.IsBrace → HasBraceRetract G H →
        HasBipartitePfaffianSigning H → HasBipartitePfaffianSigning G) := by
  intro hall
  apply not_forall_retractStep_converse_pfaffian
  intro U W U' W' _ _ _ _ _ _ _ _ G H hGb hHb hstep hpfH
  exact hall G H hGb hHb (HasBraceRetract.step hstep hHb (HasBraceRetract.refl H)) hpfH

/-- Every bipartite graph with |U| ≤ 1 is vacuously Pfaffian (no 2k-cycle with k ≥ 2). -/
private lemma hasBipartitePfaffianSigning_of_card_le_one {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (hcard : Fintype.card U ≤ 1) :
    HasBipartitePfaffianSigning G := by
  refine ⟨fun _ _ ↦ false, fun k hk fU _ _ ↦ ?_⟩
  have := Fintype.card_le_of_injective fU fU.injective
  simp only [Fintype.card_fin] at this
  omega

/-- Every bipartite graph with |U| = |W| ≤ 2 is a brace (the Hall brace condition is vacuous). -/
private lemma isBrace_of_card_le_two {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (hUW : Fintype.card U = Fintype.card W) (hcard : Fintype.card U ≤ 2) :
    G.IsBrace := by
  refine ⟨hUW, fun S hSne hSle ↦ ?_⟩
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  omega

/-- **Disproof of the converse for all three bicontraction constructors**
(delBicontractW, delBicontractU, delBicontractBoth), even when both G and H are braces:
deleting (0, 0) from K₃,₃ = mobiusLadder 3 and bicontracting W, U, or both yields Pfaffian braces
(of orders 2, 2, 1 respectively), whereas mobiusLadder 3 is non-Pfaffian. -/
theorem k33_bicontraction_converse_counterexamples :
    let G := mobiusLadder 3 (le_refl 3)
    let G' := deleteEdge G 0 0
    have hdegW : HasDegTwoW G' 0 1 2 := by
      refine ⟨by decide, fun u ↦ ?_⟩
      fin_cases u <;> decide
    have hdegU : HasDegTwoU G' 0 1 2 := by
      refine ⟨by decide, fun w ↦ ?_⟩
      fin_cases w <;> decide
    let HW := bicontractW G' 0 1 2
    let HU := bicontractU G' 0 1 2
    have hdegU2 : HasDegTwoU HW ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ := by
      refine ⟨by decide, fun w ↦ ?_⟩
      rcases w with ⟨w, hw⟩; fin_cases w <;> simp_all [HW, bicontractW, G', deleteEdge, G, mobiusLadder, finPred]
    let HBoth := bicontractU HW ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    G.IsBrace ∧ ¬ HasBipartitePfaffianSigning G ∧
    (HW.IsBrace ∧ BraceRetractStepAt G 0 0 HW ∧ HasBipartitePfaffianSigning HW) ∧
    (HU.IsBrace ∧ BraceRetractStepAt G 0 0 HU ∧ HasBipartitePfaffianSigning HU) ∧
    (HBoth.IsBrace ∧ BraceRetractStepAt G 0 0 HBoth ∧ HasBipartitePfaffianSigning HBoth) := by
  intro G G' hdegW hdegU HW HU hdegU2 HBoth
  have hGb : G.IsBrace := mobiusLadder_isBrace 3 (le_refl 3) ⟨1, by omega⟩
  have hnotG : ¬ HasBipartitePfaffianSigning G := not_pfaffian_mobiusLadder_three
  have hadj00 : G.adj 0 0 := Or.inl rfl
  have hstepW : BraceRetractStepAt G 0 0 HW := BraceRetractStepAt.delBicontractW hadj00 hdegW
  have hstepU : BraceRetractStepAt G 0 0 HU := BraceRetractStepAt.delBicontractU hadj00 rfl hdegU
  have hstepBoth : BraceRetractStepAt G 0 0 HBoth :=
    BraceRetractStepAt.delBicontractBoth hadj00 rfl hdegW (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ hdegU2
  have hpfBoth : HasBipartitePfaffianSigning HBoth := by
    apply hasBipartitePfaffianSigning_of_card_le_one
    have h1 : Fintype.card {u : Fin 3 // u ≠ 2} = 2 := by decide
    have h2 : Fintype.card {u : {u : Fin 3 // u ≠ 2} // u ≠ ⟨0, by decide⟩} = 1 := by decide
    omega
  have hpfG' : HasBipartitePfaffianSigning G' :=
    (hasBipartitePfaffianSigning_iff_deleteEdge_of_retractAt hstepBoth).mp hpfBoth
  have hpfHW : HasBipartitePfaffianSigning HW :=
    (hasBipartitePfaffianSigning_iff_deleteEdge_of_retractAt hstepW).mpr hpfG'
  have hpfHU : HasBipartitePfaffianSigning HU :=
    (hasBipartitePfaffianSigning_iff_deleteEdge_of_retractAt hstepU).mpr hpfG'
  have hHWb : HW.IsBrace := isBrace_of_card_le_two HW (by decide) (by decide)
  have hHUb : HU.IsBrace := isBrace_of_card_le_two HU (by decide) (by decide)
  have hBothb : HBoth.IsBrace := isBrace_of_card_le_two HBoth (by decide) (by decide)
  exact ⟨hGb, hnotG, ⟨hHWb, hstepW, hpfHW⟩, ⟨hHUb, hstepU, hpfHU⟩, ⟨hBothb, hstepBoth, hpfBoth⟩⟩

/-- **Combined K₃,₃ obstruction:**
Any bipartite graph retracting via HasBraceRetract to a graph containing K₃,₃ as a D1 matching minor
is non-Pfaffian. -/
theorem not_pfaffian_of_hasBraceRetract_of_k33_minor {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {H : BipGraph U' W'}
    (hr : HasBraceRetract G H) (hmm : HasMatchingMinor K33.toBipGraph H) :
    ¬ HasBipartitePfaffianSigning G :=
  fun hpf ↦ not_pfaffian_of_k33_minor hmm (hasBipartitePfaffianSigning_of_hasBraceRetract hr hpf)

/-- Arithmetic helper: modular arithmetic for mobiusLadder (2*h + 3) adjacency. -/
private lemma mobius_adj_arith (h : ℕ) (u w : ℕ) (hu : u < 2 * h + 3) (hw : w < 2 * h + 3) :
    (w = u ∨ w = (u + (2 * h + 2)) % (2 * h + 3) ∨ w = (u + (h + 1)) % (2 * h + 3)) ↔
    (w = u ∨
     (if u = 0 then w = 2 * h + 2 else w = u - 1) ∨
     (if u < h + 2 then w = u + h + 1 else w = u - (h + 2))) := by
  have h1 : (u + (2 * h + 2)) % (2 * h + 3) = if u = 0 then 2 * h + 2 else u - 1 := by
    by_cases h0 : u = 0
    · subst h0; simp [Nat.mod_eq_of_lt (show 2 * h + 2 < 2 * h + 3 by omega)]
    · simp only [h0, ↓reduceIte]
      rw [show u + (2 * h + 2) = (u - 1) + (2 * h + 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (u + (h + 1)) % (2 * h + 3) = if u < h + 2 then u + h + 1 else u - (h + 2) := by
    by_cases hlt : u < h + 2
    · simp only [hlt, ↓reduceIte]
      rw [show u + (h + 1) = u + h + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · simp only [hlt, ↓reduceIte]
      rw [show u + (h + 1) = (u - (h + 2)) + (2 * h + 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  split_ifs <;> rfl

/-- Arithmetic helper: modular arithmetic for mobiusLadder (2*h + 1) adjacency at i = finSucc p. -/
private lemma mobius_small_adj_arith (h : ℕ) (p j : ℕ) (hp : p < 2 * h + 1) (hj : j < 2 * h + 1) :
    (j = (p + 1) % (2 * h + 1) ∨ j = p ∨ j = ((p + 1) % (2 * h + 1) + h) % (2 * h + 1)) ↔
    ((if p = 2 * h then j = 0 else j = p + 1) ∨
     j = p ∨
     (if p < h then j = p + h + 1 else if p = 2 * h then j = h else j = p - h)) := by
  have h1 : (p + 1) % (2 * h + 1) = if p = 2 * h then 0 else p + 1 := by
    by_cases hlast : p = 2 * h
    · subst hlast; simp [Nat.mod_self]
    · simp only [hlast, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((p + 1) % (2 * h + 1) + h) % (2 * h + 1) =
      if p < h then p + h + 1 else if p = 2 * h then h else p - h := by
    rw [h1]
    by_cases hlt : p < h
    · simp only [hlt, ↓reduceIte, show p ≠ 2 * h by omega]
      rw [show p + 1 + h = p + h + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · simp only [hlt, ↓reduceIte]
      by_cases hlast : p = 2 * h
      · simp only [hlast, ↓reduceIte, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [hlast, ↓reduceIte]
        rw [show p + 1 + h = (p - h) + (2 * h + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h2, h1]
  split_ifs <;> rfl

/-- Pure arithmetic helper for mobiusLadder_retract_step adjacency isomorphism. -/
private lemma mobius_retract_adj_arith (h p j : ℕ) (hh : 1 ≤ h)
    (hp : p < 2 * h + 1) (hj : j < 2 * h + 1) :
    let adj' (u w : ℕ) : Prop :=
      (w = u ∨ (if u = 0 then w = 2 * h + 2 else w = u - 1) ∨
       (if u < h + 2 then w = u + h + 1 else w = u - (h + 2))) ∧
      (u ≠ 0 ∨ w ≠ h + 1)
    let u := if p ≤ h then p + 1 else p + 2
    let w := if j ≤ h then j else j + 1
    (if j = 0 then
       (if p = h then adj' (h + 1) 0 ∨ adj' (h + 2) 0 else adj' u 0) ∨
       (if p = h then adj' (h + 1) (2 * h + 2) ∨ adj' (h + 2) (2 * h + 2) else adj' u (2 * h + 2))
     else
       (if p = h then adj' (h + 1) w ∨ adj' (h + 2) w else adj' u w)) ↔
    ((if p = 2 * h then j = 0 else j = p + 1) ∨
     j = p ∨
     (if p < h then j = p + h + 1 else if p = 2 * h then j = h else j = p - h)) := by
  intro adj' u w
  dsimp only [adj', u, w]
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hph : p = h
    · subst p; grind
    · by_cases hple : p ≤ h <;> grind
  · by_cases hph : p = h
    · subst p
      by_cases hjle : j ≤ h <;> grind
    · by_cases hple : p ≤ h <;> by_cases hjle : j ≤ h <;> grind

/-- **One-step retraction of odd Möbius ladders:**
For every h ≥ 1, deleting the spoke (0, h + 1) from mobiusLadder (2*h + 3) and bicontracting
both endpoints produces a brace isomorphic to mobiusLadder (2*h + 1). -/
theorem mobiusLadder_retract_step (h : ℕ) (hh : 1 ≤ h) :
    ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
      (H : BipGraph U' W'),
      BraceRetractStepAt (mobiusLadder (2 * h + 3) (by omega))
        ⟨0, by omega⟩ ⟨h + 1, by omega⟩ H ∧
      H.IsBrace ∧
      Nonempty (BipGraph.Iso (mobiusLadder (2 * h + 1) (by omega)) H) := by
  let k := 2 * h + 3
  let k' := 2 * h + 1
  let G := mobiusLadder k (by omega)
  let u₀ : Fin k := ⟨0, by omega⟩
  let w₀ : Fin k := ⟨h + 1, by omega⟩
  let u₁ : Fin k := ⟨h + 1, by omega⟩
  let u₂ : Fin k := ⟨h + 2, by omega⟩
  let G' := deleteEdge G u₀ w₀
  have hu0v : u₀.val = 0 := rfl
  have hw0v : w₀.val = h + 1 := rfl
  have hu1v : u₁.val = h + 1 := rfl
  have hu2v : u₂.val = h + 2 := rfl
  have hG_iff : ∀ u w : Fin k,
      G.adj u w ↔
      (w.val = u.val ∨
       (if u.val = 0 then w.val = 2 * h + 2 else w.val = u.val - 1) ∨
       (if u.val < h + 2 then w.val = u.val + h + 1 else w.val = u.val - (h + 2))) := by
    intro u w
    have hraw : G.adj u w ↔
        (w.val = u.val ∨ w.val = (u.val + (2 * h + 2)) % (2 * h + 3) ∨
         w.val = (u.val + (h + 1)) % (2 * h + 3)) := by
      simp [G, mobiusLadder, finPred, Fin.ext_iff, k]
    rw [hraw]
    exact mobius_adj_arith h u.val w.val u.isLt w.isLt
  have hadj0 : G.adj u₀ w₀ := by
    rw [hG_iff]; right; right; dsimp [u₀, w₀]; omega
  have hdegW : HasDegTwoW G' w₀ u₁ u₂ := by
    refine ⟨by intro heq; have := congrArg Fin.val heq; dsimp [u₁, u₂] at this; omega, fun u ↦ ?_⟩
    simp only [G', deleteEdge, hG_iff, not_and_or, Fin.ext_iff, hu0v, hw0v, hu1v, hu2v]
    have hult : u.val < 2 * h + 3 := u.isLt
    split_ifs <;> grind
  have hu0_ne_u2 : u₀ ≠ u₂ := by
    intro heq; have := congrArg Fin.val heq; dsimp [u₀, u₂] at this; omega
  let G₁ := bicontractW G' w₀ u₁ u₂
  let w₁ : {w : Fin k // w ≠ w₀} := ⟨⟨0, by omega⟩, by intro heq; have := congrArg Fin.val heq; dsimp [w₀] at this; omega⟩
  let w₂ : {w : Fin k // w ≠ w₀} := ⟨⟨2 * h + 2, by omega⟩, by intro heq; have := congrArg Fin.val heq; dsimp [w₀] at this; omega⟩
  have hw1v : w₁.val.val = 0 := rfl
  have hw2v : w₂.val.val = 2 * h + 2 := rfl
  have hdegU : HasDegTwoU G₁ ⟨u₀, hu0_ne_u2⟩ w₁ w₂ := by
    have hu0_ne_u1 : u₀ ≠ u₁ := by
      intro heq; have := congrArg Fin.val heq; dsimp [u₀, u₁] at this; omega
    refine ⟨by intro heq; have := congrArg (fun x ↦ x.val.val) heq; dsimp [w₁, w₂] at this; omega,
      fun w ↦ ?_⟩
    have hwne : w.val.val ≠ h + 1 := fun hv ↦ w.prop (Fin.ext hv)
    have hwlt : w.val.val < 2 * h + 3 := w.val.isLt
    simp only [G₁, bicontractW, hu0_ne_u1, ↓reduceIte, G', deleteEdge, hG_iff,
      not_and_or, ne_eq, Subtype.ext_iff, Fin.ext_iff, hu0v, hw0v, hw1v, hw2v]
    split_ifs <;> grind
  let H := bicontractU G₁ ⟨u₀, hu0_ne_u2⟩ w₁ w₂
  have hstep : BraceRetractStepAt G u₀ w₀ H :=
    BraceRetractStepAt.delBicontractBoth hadj0 rfl hdegW hu0_ne_u2 w₁ w₂ hdegU
  let pU : Fin k' → Fin k' := finPred (by omega)
  let toU : Fin k' → {u : {u : Fin k // u ≠ u₂} // u ≠ ⟨u₀, hu0_ne_u2⟩} := fun i ↦
    if hp : (pU i).val ≤ h then
      ⟨⟨⟨(pU i).val + 1, by omega⟩, by intro h'; have := congrArg Fin.val h'; dsimp [u₂] at this; omega⟩,
        by intro h'; have := congrArg (fun x ↦ x.val.val) h'; dsimp [u₀] at this; omega⟩
    else
      ⟨⟨⟨(pU i).val + 2, by omega⟩, by intro h'; have := congrArg Fin.val h'; dsimp [u₂] at this; omega⟩,
        by intro h'; have := congrArg (fun x ↦ x.val.val) h'; dsimp [u₀] at this; omega⟩
  let toW : Fin k' → {w : {w : Fin k // w ≠ w₀} // w ≠ w₂} := fun j ↦
    if hj : j.val ≤ h then
      ⟨⟨⟨j.val, by omega⟩, by intro h'; have := congrArg Fin.val h'; dsimp [w₀] at this; omega⟩,
        by intro h'; have := congrArg (fun x ↦ x.val.val) h'; dsimp [w₂] at this; omega⟩
    else
      ⟨⟨⟨j.val + 1, by omega⟩, by intro h'; have := congrArg Fin.val h'; dsimp [w₀] at this; omega⟩,
        by intro h'; have := congrArg (fun x ↦ x.val.val) h'; dsimp [w₂] at this; omega⟩
  have htoU_val : ∀ i : Fin k',
      (toU i).val.val.val = if (pU i).val ≤ h then (pU i).val + 1 else (pU i).val + 2 := by
    intro i; dsimp only [toU]; split_ifs <;> rfl
  have htoW_val : ∀ j : Fin k',
      (toW j).val.val.val = if j.val ≤ h then j.val else j.val + 1 := by
    intro j; dsimp only [toW]; split_ifs <;> rfl
  have htoU_inj : Function.Injective toU := by
    intro a b hab
    have hval := congrArg (fun x ↦ x.val.val.val) hab
    rw [htoU_val a, htoU_val b] at hval
    have hp : pU a = pU b := by
      ext; split_ifs at hval <;> omega
    exact finPred_injective (by omega) hp
  have htoW_inj : Function.Injective toW := by
    intro a b hab
    have hval := congrArg (fun x ↦ x.val.val.val) hab
    rw [htoW_val a, htoW_val b] at hval
    ext; split_ifs at hval <;> omega
  have hcardU : Fintype.card (Fin k') =
      Fintype.card {u : {u : Fin k // u ≠ u₂} // u ≠ ⟨u₀, hu0_ne_u2⟩} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin]
    omega
  have hcardW : Fintype.card (Fin k') =
      Fintype.card {w : {w : Fin k // w ≠ w₀} // w ≠ w₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin]
    omega
  let eU := Equiv.ofBijective toU ((Fintype.bijective_iff_injective_and_card toU).mpr ⟨htoU_inj, hcardU⟩)
  let eW := Equiv.ofBijective toW ((Fintype.bijective_iff_injective_and_card toW).mpr ⟨htoW_inj, hcardW⟩)
  have hG'_iff : ∀ u w : Fin k,
      G'.adj u w ↔
      ((w.val = u.val ∨
        (if u.val = 0 then w.val = 2 * h + 2 else w.val = u.val - 1) ∨
        (if u.val < h + 2 then w.val = u.val + h + 1 else w.val = u.val - (h + 2))) ∧
       (u.val ≠ 0 ∨ w.val ≠ h + 1)) := by
    intro u w
    change G.adj u w ∧ ¬ (u = u₀ ∧ w = w₀) ↔ _
    rw [hG_iff u w, not_and_or, ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff, hu0v, hw0v]
  have hmap : ∀ i j : Fin k', H.adj (eU i) (eW j) ↔ (mobiusLadder k' (by omega)).adj i j := by
    intro i j
    have hi_eq : i = finSucc (by omega) (pU i) := (finSucc_finPred (by omega) i).symm
    have hi_val : i.val = ((pU i).val + 1) % (2 * h + 1) := by
      have := congrArg Fin.val hi_eq; simpa [finSucc, k'] using this
    have hM_iff : (mobiusLadder k' (by omega)).adj i j ↔
        ((if (pU i).val = 2 * h then j.val = 0 else j.val = (pU i).val + 1) ∨
         j.val = (pU i).val ∨
         (if (pU i).val < h then j.val = (pU i).val + h + 1
          else if (pU i).val = 2 * h then j.val = h else j.val = (pU i).val - h)) := by
      have hraw : (mobiusLadder k' (by omega)).adj i j ↔
          (j.val = ((pU i).val + 1) % (2 * h + 1) ∨ j.val = (pU i).val ∨
           j.val = (((pU i).val + 1) % (2 * h + 1) + h) % (2 * h + 1)) := by
        have hfp : finPred (by omega) i = pU i := rfl
        simp [mobiusLadder, Fin.ext_iff, hfp, hi_val, k']
      rw [hraw]
      exact mobius_small_adj_arith h (pU i).val j.val (pU i).isLt j.isLt
    rw [hM_iff]
    change H.adj (toU i) (toW j) ↔ _
    have hp_lt : (pU i).val < 2 * h + 1 := (pU i).isLt
    have hj_lt : j.val < 2 * h + 1 := j.isLt
    have hU_eq_u1 : (toU i).val.val = u₁ ↔ (pU i).val = h := by
      rw [Fin.ext_iff, htoU_val i, hu1v]; split_ifs <;> grind
    have hW_eq_w1 : (toW j).val = w₁ ↔ j.val = 0 := by
      rw [Subtype.ext_iff, Fin.ext_iff, htoW_val j, hw1v]; split_ifs <;> grind
    have hH_unfold : H.adj (toU i) (toW j) ↔
        if (toW j).val = w₁ then
          (if (toU i).val.val = u₁ then G'.adj u₁ w₁.val ∨ G'.adj u₂ w₁.val else G'.adj (toU i).val.val w₁.val) ∨
          (if (toU i).val.val = u₁ then G'.adj u₁ w₂.val ∨ G'.adj u₂ w₂.val else G'.adj (toU i).val.val w₂.val)
        else
          (if (toU i).val.val = u₁ then G'.adj u₁ (toW j).val.val ∨ G'.adj u₂ (toW j).val.val
           else G'.adj (toU i).val.val (toW j).val.val) := Iff.rfl
    rw [hH_unfold]
    have hstep_arith := mobius_retract_adj_arith h (pU i).val j.val hh hp_lt hj_lt
    dsimp only at hstep_arith
    rw [← hstep_arith]
    simp only [hW_eq_w1, hU_eq_u1, hG'_iff, hu1v, hu2v, hw1v, hw2v, htoU_val i, htoW_val j]
  let hiso : BipGraph.Iso (mobiusLadder k' (by omega)) H := ⟨eU, eW, hmap⟩
  have hHb : H.IsBrace := isBrace_of_iso hiso (mobiusLadder_isBrace k' (by omega) ⟨h, by omega⟩)
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, H, hstep, hHb, ⟨hiso⟩⟩

/-- **Every odd bipartite Möbius ladder mobiusLadder k (3 ≤ k, Odd k) is non-Pfaffian:** -/
theorem not_pfaffian_mobiusLadder (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ¬ HasBipartitePfaffianSigning (mobiusLadder k hk) := by
  rcases hodd with ⟨h, rfl⟩
  have hh : 1 ≤ h := by omega
  induction h with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      exact not_pfaffian_mobiusLadder_three
    · have hm1 : 1 ≤ m := by omega
      intro hpf
      rcases mobiusLadder_retract_step m hm1 with
        ⟨_, _, _, _, _, _, H, hstep, _, ⟨hiso⟩⟩
      have hpf' : HasBipartitePfaffianSigning (mobiusLadder (2 * m + 3) (by omega)) := hpf
      have hpfH : HasBipartitePfaffianSigning H :=
        hasBipartitePfaffianSigning_of_retractAt hstep hpf'
      exact ih (by omega) hm1 (hasBipartitePfaffianSigning_of_iso hiso hpfH)

/-- Any bipartite graph retracting via HasBraceRetract to a graph isomorphic to an odd Möbius ladder
is non-Pfaffian. -/
theorem not_pfaffian_of_hasBraceRetract_mobiusLadder {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {H : BipGraph U' W'}
    {k : ℕ} {hk : 3 ≤ k} (hodd : Odd k)
    (hr : HasBraceRetract G H)
    (hiso : Nonempty (BipGraph.Iso (mobiusLadder k hk) H)) :
    ¬ HasBipartitePfaffianSigning G := by
  intro hpf
  rcases hiso with ⟨e⟩
  exact not_pfaffian_mobiusLadder k hk hodd
    (hasBipartitePfaffianSigning_of_iso e (hasBipartitePfaffianSigning_of_hasBraceRetract hr hpf))

/-- **Conditional Pfaffian retraction corollary (ruling out the entire Möbius ladder family):**
Assuming McCuaigThinEdgeDichotomy, every Pfaffian brace G with 3 ≤ |U| retracts via
HasBraceRetract to either a bipartite prism (2 ≤ k) or a biwheel (3 ≤ k). -/
theorem exists_prism_or_biwheel_hasBraceRetract_of_pfaffian
    (hdich : McCuaigThinEdgeDichotomy)
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (hcard : 3 ≤ Fintype.card U) (hb : G.IsBrace)
    (hpf : HasBipartitePfaffianSigning G) :
    ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
      (P : BipGraph U' W'),
      ((∃ (k : ℕ) (hk : 2 ≤ k), Nonempty (BipGraph.Iso (bipartitePrism k hk) P)) ∨
       (∃ (k : ℕ) (hk : 3 ≤ k), Nonempty (BipGraph.Iso (biwheel k hk) P))) ∧
      HasBraceRetract G P := by
  rcases exists_primitive_hasBraceRetract_of_thinEdge_dichotomy hdich G hcard hb with
    ⟨U', W', _, _, _, _, P, hprim, hret⟩
  rcases hprim with hprism | ⟨k, hk, hodd, hiso⟩ | hbiwheel
  · exact ⟨U', W', inferInstance, inferInstance, inferInstance, inferInstance, P,
      Or.inl hprism, hret⟩
  · exact False.elim (not_pfaffian_of_hasBraceRetract_mobiusLadder hodd hret hiso hpf)
  · exact ⟨U', W', inferInstance, inferInstance, inferInstance, inferInstance, P,
      Or.inr hbiwheel, hret⟩

/-! ### 13. D3-6: Complete classification and thin-edge dichotomy for minimal braces with |U| = 5 -/

/-- Double counting of bipartite edges: sum of U-degrees equals sum of W-degrees. -/
theorem sum_degU_eq_sum_degW {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) :
    letI := G.decAdj
    ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card =
    ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
  letI := G.decAdj
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- In any brace-minimal brace with |U| = 5, every vertex w ∈ W has degree at most 4. -/
theorem degW_le_four_of_isBraceMinimal_card_five {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5) (w₀ : W) :
    letI := G.decAdj
    (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card ≤ 4 := by
  letI := G.decAdj
  have hW5 : Fintype.card W = 5 := by rw [← hmin.1.1, h5]
  by_contra hgt
  have hge5 : 5 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card := by omega
  have hle5 : (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card ≤ 5 := by
    calc (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card
        ≤ (Finset.univ : Finset U).card := Finset.card_filter_le _ _
      _ = 5 := by simp [h5]
  have heq5 : (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 5 := by omega
  have hall : ∀ u : U, G.adj u w₀ := by
    have hfilt : Finset.univ.filter (fun u : U ↦ G.adj u w₀) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [h5, heq5])
    intro u
    have hu : u ∈ Finset.univ.filter (fun u : U ↦ G.adj u w₀) := by rw [hfilt]; exact Finset.mem_univ u
    exact (Finset.mem_filter.mp hu).2
  -- Every u ∈ U has degU u = 3 via the blocking tight set for (u, w₀).
  have hdegU3 : ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3 := by
    intro u
    rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 (hall u)).mp (hmin.2 u w₀) with ⟨T, hT⟩
    have hle := card_blocking_tightSet_le_of_degW_ge hT hge5
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT.1.1
    have hT1 : T.card = 1 := by omega
    have hTeq : T = {u} := by
      rcases Finset.card_eq_one.mp hT1 with ⟨x, hx⟩
      have hxu : u = x := by
        have := hT.2.1; rw [hx, Finset.mem_singleton] at this; exact this
      rw [hx, hxu]
    have hN : (nbrs G T).card = 3 := by rw [hT.1.2.2, hT1]
    have hNeq : nbrs G T = Finset.univ.filter (fun w : W ↦ G.adj u w) := by
      ext w; simp [mem_nbrs, hTeq]
    rwa [hNeq] at hN
  have hsumU : ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 15 := by
    simp [hdegU3, h5]
  have hsumW_ge : 17 ≤ ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)]
    have hrest : ∑ w ∈ Finset.univ.erase w₀, 3 ≤
        ∑ w ∈ Finset.univ.erase w₀, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card :=
      Finset.sum_le_sum (fun w _ ↦ three_le_degW_of_isBrace hmin.1 (by omega) w)
    have hercard : (Finset.univ.erase w₀).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, hW5]
    rw [Finset.sum_const, hercard] at hrest
    simp only [smul_eq_mul] at hrest
    omega
  have heq := sum_degU_eq_sum_degW G
  omega

/-- In any brace-minimal brace with |U| = 5, every vertex u ∈ U has degree at most 4. -/
theorem degU_le_four_of_isBraceMinimal_card_five {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5) (u₀ : U) :
    letI := G.decAdj
    (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card ≤ 4 := by
  letI := G.decAdj
  have hW5 : Fintype.card W = 5 := by rw [← hmin.1.1, h5]
  exact degW_le_four_of_isBraceMinimal_card_five (isBraceMinimal_dual.mp hmin) hW5 u₀

/-- In a brace-minimal brace with |U| = 5, any edge (u₀, w₀) joining two degree-4 vertices
forces a vertex u₁ ≠ u₀ of degree 3 whose neighborhood is N_G(u₀) \ {w₀}. -/
theorem exists_degThree_of_degFour_adj_card_five {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5)
    {u₀ : U} {w₀ : W} (hadj : G.adj u₀ w₀)
    (hdu : letI := G.decAdj; (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 4)
    (hdw : letI := G.decAdj; (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 4) :
    letI := G.decAdj
    ∃ u₁ : U, u₁ ≠ u₀ ∧
      (Finset.univ.filter (fun w : W ↦ G.adj u₁ w)).card = 3 ∧
      ∀ w : W, G.adj u₁ w ↔ G.adj u₀ w ∧ w ≠ w₀ := by
  letI := G.decAdj
  rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 hadj).mp (hmin.2 u₀ w₀) with ⟨T, hT⟩
  have hle : T.card + 4 ≤ Fintype.card U + 1 :=
    card_blocking_tightSet_le_of_degW_ge hT (by omega)
  have hsub0 : Finset.univ.filter (fun w : W ↦ G.adj u₀ w) ⊆ nbrs G T := by
    intro w hw
    exact mem_nbrs.mpr ⟨u₀, hT.2.1, (Finset.mem_filter.mp hw).2⟩
  have h4le : 4 ≤ (nbrs G T).card := by
    have := Finset.card_le_card hsub0; omega
  have hT2 : T.card = 2 := by have := hT.1.2.2; omega
  have hN4 : (nbrs G T).card = 4 := by rw [hT.1.2.2, hT2]
  have hNeq : Finset.univ.filter (fun w : W ↦ G.adj u₀ w) = nbrs G T :=
    Finset.eq_of_subset_of_card_le hsub0 (by omega)
  rcases Finset.card_eq_two.mp hT2 with ⟨a, b, hab, hTab⟩
  have hu0_mem : u₀ = a ∨ u₀ = b := by
    have := hT.2.1; rw [hTab, Finset.mem_insert, Finset.mem_singleton] at this; exact this
  obtain ⟨u₁, hu1ne, hu1T⟩ : ∃ u₁ : U, u₁ ≠ u₀ ∧ u₁ ∈ T := by
    rcases hu0_mem with rfl | rfl
    · exact ⟨b, hab.symm, by rw [hTab]; simp⟩
    · exact ⟨a, hab, by rw [hTab]; simp⟩
  have hnotw0 : ¬ G.adj u₁ w₀ := hT.2.2 u₁ hu1T hu1ne
  have hsub1 : Finset.univ.filter (fun w : W ↦ G.adj u₁ w) ⊆
      (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).erase w₀ := by
    intro w hw
    have hadj1 : G.adj u₁ w := (Finset.mem_filter.mp hw).2
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hnotw0 (heq ▸ hadj1), ?_⟩
    rw [hNeq]
    exact mem_nbrs.mpr ⟨u₁, hu1T, hadj1⟩
  have her3 : ((Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).erase w₀).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩), hdu]
  have h3le : 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u₁ w)).card :=
    three_le_degU_of_isBrace hmin.1 (by omega) u₁
  have hEq1 : Finset.univ.filter (fun w : W ↦ G.adj u₁ w) =
      (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).erase w₀ :=
    Finset.eq_of_subset_of_card_le hsub1 (by omega)
  refine ⟨u₁, hu1ne, by rw [hEq1, her3], fun w ↦ ?_⟩
  have : w ∈ Finset.univ.filter (fun w : W ↦ G.adj u₁ w) ↔
      w ∈ (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).erase w₀ := by rw [hEq1]
  simpa [and_comm] using this

/-- In a brace-minimal brace with |U| = 5, the number of degree-4 vertices in U
equals the number of degree-4 vertices in W. -/
theorem card_degFourU_eq_card_degFourW_of_isBraceMinimal_card_five {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5) :
    letI := G.decAdj
    (Finset.univ.filter (fun u : U ↦ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 4)).card =
    (Finset.univ.filter (fun w : W ↦ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4)).card := by
  letI := G.decAdj
  have hW5 : Fintype.card W = 5 := by rw [← hmin.1.1, h5]
  have hsumU : ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card =
      15 + (Finset.univ.filter (fun u : U ↦ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 4)).card := by
    have hpt : ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card =
        3 + if (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 4 then 1 else 0 := by
      intro u
      have h3 := three_le_degU_of_isBrace hmin.1 (by omega) u
      have h4 := degU_le_four_of_isBraceMinimal_card_five hmin h5 u
      split_ifs <;> omega
    calc ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card
        = ∑ u : U, (3 + if (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 4 then 1 else 0) :=
            Finset.sum_congr rfl (fun u _ ↦ hpt u)
      _ = 15 + (Finset.univ.filter (fun u : U ↦ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 4)).card := by
            simp [Finset.sum_add_distrib, h5]
  have hsumW : ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card =
      15 + (Finset.univ.filter (fun w : W ↦ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4)).card := by
    have hpt : ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card =
        3 + if (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4 then 1 else 0 := by
      intro w
      have h3 := three_le_degW_of_isBrace hmin.1 (by omega) w
      have h4 := degW_le_four_of_isBraceMinimal_card_five hmin h5 w
      split_ifs <;> omega
    calc ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card
        = ∑ w : W, (3 + if (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4 then 1 else 0) :=
            Finset.sum_congr rfl (fun w _ ↦ hpt w)
      _ = 15 + (Finset.univ.filter (fun w : W ↦ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4)).card := by
            simp [Finset.sum_add_distrib, hW5]
  have heq := sum_degU_eq_sum_degW G
  omega

/-- In a brace-minimal brace with |U| = 5, there is at most one degree-4 vertex in W. -/
theorem card_degFourW_le_one_of_isBraceMinimal_card_five {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5) :
    letI := G.decAdj
    (Finset.univ.filter (fun w : W ↦ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4)).card ≤ 1 := by
  letI := G.decAdj
  have hW5 : Fintype.card W = 5 := by rw [← hmin.1.1, h5]
  set A := Finset.univ.filter (fun u : U ↦ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 4)
  set B := Finset.univ.filter (fun w : W ↦ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4)
  have hAB : A.card = B.card := card_degFourU_eq_card_degFourW_of_isBraceMinimal_card_five hmin h5
  by_cases hB0 : B.card = 0
  · omega
  · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    rcases hAne with ⟨u₀, hu₀A⟩
    have hdu₀ : (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 4 :=
      (Finset.mem_filter.mp hu₀A).2
    -- Unique non-neighbor w_miss of u₀ in W
    have hmiss_card : (Finset.univ.filter (fun w : W ↦ ¬ G.adj u₀ w)).card = 1 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
        (p := fun w : W ↦ G.adj u₀ w)
      rw [hdu₀, Finset.card_univ, hW5] at hsum; omega
    rcases Finset.card_eq_one.mp hmiss_card with ⟨w_miss, hw_miss_eq⟩
    have hw_miss_iff : ∀ w : W, ¬ G.adj u₀ w ↔ w = w_miss := by
      intro w
      have : w ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj u₀ w) ↔ w = w_miss := by
        rw [hw_miss_eq, Finset.mem_singleton]
      simpa using this
    have hnot_miss : ¬ G.adj u₀ w_miss := (hw_miss_iff w_miss).mpr rfl
    by_cases hex : ∃ w₀ ∈ B, G.adj u₀ w₀
    · rcases hex with ⟨w₀, hw₀B, hadj0⟩
      have hdw₀ : (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 4 :=
        (Finset.mem_filter.mp hw₀B).2
      rcases exists_degThree_of_degFour_adj_card_five hmin h5 hadj0 hdu₀ hdw₀ with
        ⟨u₁, hu1ne, _, hu1adj⟩
      have hnot_u1_miss : ¬ G.adj u₁ w_miss := fun h ↦ hnot_miss ((hu1adj w_miss).mp h).1
      -- w_miss has at least 2 non-neighbors (u₀ and u₁), so degW w_miss ≤ 3, hence w_miss ∉ B
      have hmiss_notB : w_miss ∉ B := by
        intro hmem
        have hdm : (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card = 4 :=
          (Finset.mem_filter.mp hmem).2
        have hsub : ({u₀, u₁} : Finset U) ⊆ Finset.univ.filter (fun u : U ↦ ¬ G.adj u w_miss) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hu with rfl | rfl
          · exact hnot_miss
          · exact hnot_u1_miss
        have h2le : 2 ≤ (Finset.univ.filter (fun u : U ↦ ¬ G.adj u w_miss)).card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hu1ne.symm] at this
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
          (p := fun u : U ↦ G.adj u w_miss)
        rw [hdm, Finset.card_univ, h5] at hsum; omega
      -- Every w₁ ∈ B must equal w₀; otherwise w_miss gets 3 non-neighbors u₀, u₁, u₂.
      have hBsub : B ⊆ {w₀} := by
        intro w₁ hw₁B
        rw [Finset.mem_singleton]
        by_contra hw1ne
        have hw1_ne_miss : w₁ ≠ w_miss := fun h ↦ hmiss_notB (h ▸ hw₁B)
        have hadj1 : G.adj u₀ w₁ := by
          by_contra hnot; exact hw1_ne_miss ((hw_miss_iff w₁).mp hnot)
        have hdw₁ : (Finset.univ.filter (fun u : U ↦ G.adj u w₁)).card = 4 :=
          (Finset.mem_filter.mp hw₁B).2
        rcases exists_degThree_of_degFour_adj_card_five hmin h5 hadj1 hdu₀ hdw₁ with
          ⟨u₂, hu2ne, _, hu2adj⟩
        have hu2ne1 : u₂ ≠ u₁ := by
          intro heq
          have h20 : G.adj u₂ w₀ := (hu2adj w₀).mpr ⟨hadj0, fun h ↦ hw1ne h.symm⟩
          have h10 : ¬ G.adj u₁ w₀ := fun h ↦ ((hu1adj w₀).mp h).2 rfl
          exact h10 (heq ▸ h20)
        have hnot_u2_miss : ¬ G.adj u₂ w_miss := fun h ↦ hnot_miss ((hu2adj w_miss).mp h).1
        have hsub3 : ({u₀, u₁, u₂} : Finset U) ⊆ Finset.univ.filter (fun u : U ↦ ¬ G.adj u w_miss) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hu with rfl | rfl | rfl
          · exact hnot_miss
          · exact hnot_u1_miss
          · exact hnot_u2_miss
        have hcard3 : ({u₀, u₁, u₂} : Finset U).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hu2ne1.symm]
          simp [hu1ne.symm, hu2ne.symm]
        have h3le : 3 ≤ (Finset.univ.filter (fun u : U ↦ ¬ G.adj u w_miss)).card := by
          have := Finset.card_le_card hsub3; omega
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
          (p := fun u : U ↦ G.adj u w_miss)
        have h3w := three_le_degW_of_isBrace hmin.1 (by omega) w_miss
        rw [Finset.card_univ, h5] at hsum; omega
      have := Finset.card_le_card hBsub
      simpa using this
    · push Not at hex
      have hBsub : B ⊆ {w_miss} := by
        intro w hwB
        rw [Finset.mem_singleton]
        exact (hw_miss_iff w).mp (hex w hwB)
      have := Finset.card_le_card hBsub
      simpa using this

/-- Every non-3-regular brace-minimal brace with |U| = 5 has a unique degree-4 vertex
in U and a unique degree-4 vertex in W, and all other vertices have degree 3. -/
theorem exists_unique_degFour_of_not_cubic_isBraceMinimal_card_five {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5)
    (hnotcubic : letI := G.decAdj;
      ¬ ((∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3) ∧
         (∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3))) :
    letI := G.decAdj
    ∃ (uS : U) (wS : W),
      (Finset.univ.filter (fun w : W ↦ G.adj uS w)).card = 4 ∧
      (Finset.univ.filter (fun u : U ↦ G.adj u wS)).card = 4 ∧
      (∀ u : U, u ≠ uS → (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3) ∧
      (∀ w : W, w ≠ wS → (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) := by
  letI := G.decAdj
  set A := Finset.univ.filter (fun u : U ↦ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 4)
  set B := Finset.univ.filter (fun w : W ↦ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4)
  have hAB : A.card = B.card := card_degFourU_eq_card_degFourW_of_isBraceMinimal_card_five hmin h5
  have hBle1 : B.card ≤ 1 := card_degFourW_le_one_of_isBraceMinimal_card_five hmin h5
  have hBne0 : B.card ≠ 0 := by
    intro hB0
    have hA0 : A.card = 0 := by omega
    apply hnotcubic
    constructor
    · intro u
      have h3 := three_le_degU_of_isBrace hmin.1 (by omega) u
      have h4 := degU_le_four_of_isBraceMinimal_card_five hmin h5 u
      have hne4 : (Finset.univ.filter (fun w : W ↦ G.adj u w)).card ≠ 4 := by
        intro h
        have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have : 0 < A.card := Finset.card_pos.mpr ⟨u, huA⟩
        omega
      omega
    · intro w
      have h3 := three_le_degW_of_isBrace hmin.1 (by omega) w
      have h4 := degW_le_four_of_isBraceMinimal_card_five hmin h5 w
      have hne4 : (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≠ 4 := by
        intro h
        have hwB : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have : 0 < B.card := Finset.card_pos.mpr ⟨w, hwB⟩
        omega
      omega
  have hA1 : A.card = 1 := by omega
  have hB1 : B.card = 1 := by omega
  rcases Finset.card_eq_one.mp hA1 with ⟨uS, hAeq⟩
  rcases Finset.card_eq_one.mp hB1 with ⟨wS, hBeq⟩
  have huS4 : (Finset.univ.filter (fun w : W ↦ G.adj uS w)).card = 4 := by
    have : uS ∈ A := by rw [hAeq]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp this).2
  have hwS4 : (Finset.univ.filter (fun u : U ↦ G.adj u wS)).card = 4 := by
    have : wS ∈ B := by rw [hBeq]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp this).2
  refine ⟨uS, wS, huS4, hwS4, fun u hne ↦ ?_, fun w hne ↦ ?_⟩
  · have h3 := three_le_degU_of_isBrace hmin.1 (by omega) u
    have h4 := degU_le_four_of_isBraceMinimal_card_five hmin h5 u
    have hne4 : (Finset.univ.filter (fun w : W ↦ G.adj u w)).card ≠ 4 := by
      intro h
      have : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hAeq, Finset.mem_singleton] at this; exact hne this
    omega
  · have h3 := three_le_degW_of_isBrace hmin.1 (by omega) w
    have h4 := degW_le_four_of_isBraceMinimal_card_five hmin h5 w
    have hne4 : (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≠ 4 := by
      intro h
      have : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hBeq, Finset.mem_singleton] at this; exact hne this
    omega

/-- **Case 1 of non-3-regular minimal braces at |U| = 5:**
If the unique degree-4 vertices uS ∈ U and wS ∈ W are non-adjacent, then G ≅ biwheel 4. -/
theorem iso_biwheel_four_of_unique_degFour_not_adj {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h5 : Fintype.card U = 5)
    {uS : U} {wS : W}
    (huS4 : letI := G.decAdj; (Finset.univ.filter (fun w : W ↦ G.adj uS w)).card = 4)
    (hwS4 : letI := G.decAdj; (Finset.univ.filter (fun u : U ↦ G.adj u wS)).card = 4)
    (hdegU3 : letI := G.decAdj; ∀ u : U, u ≠ uS → (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW3 : letI := G.decAdj; ∀ w : W, w ≠ wS → (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3)
    (hnotadj : ¬ G.adj uS wS) :
    Nonempty (BipGraph.Iso (biwheel 4 (by decide)) G) := by
  letI := G.decAdj
  have hW5 : Fintype.card W = 5 := by rw [← hb.1, h5]
  -- uS is adjacent to all w ≠ wS, and wS is adjacent to all u ≠ uS.
  have huS_adj : ∀ w : W, w ≠ wS → G.adj uS w := by
    have hsub : Finset.univ.filter (fun w : W ↦ G.adj uS w) ⊆ Finset.univ.erase wS := by
      intro w hw
      have hadj := (Finset.mem_filter.mp hw).2
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hnotadj (heq ▸ hadj), Finset.mem_univ _⟩
    have hcard : (Finset.univ.erase wS).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hW5]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro w hne
    have : w ∈ Finset.univ.filter (fun w : W ↦ G.adj uS w) := by
      rw [hEq]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp this).2
  have hwS_adj : ∀ u : U, u ≠ uS → G.adj u wS := by
    have hsub : Finset.univ.filter (fun u : U ↦ G.adj u wS) ⊆ Finset.univ.erase uS := by
      intro u hu
      have hadj := (Finset.mem_filter.mp hu).2
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hnotadj (heq ▸ hadj), Finset.mem_univ _⟩
    have hcard : (Finset.univ.erase uS).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h5]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro u hne
    have : u ∈ Finset.univ.filter (fun u : U ↦ G.adj u wS) := by
      rw [hEq]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp this).2
  -- In the rim (U \ {uS}, W \ {wS}), every vertex has degree 2.
  have hrimU : ∀ u : U, u ≠ uS →
      ((Finset.univ.erase wS).filter (fun w : W ↦ G.adj u w)).card = 2 := by
    intro u hne
    have hEq : (Finset.univ.erase wS).filter (fun w : W ↦ G.adj u w) =
        (Finset.univ.filter (fun w : W ↦ G.adj u w)).erase wS := by
      ext w; simp [and_comm]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS_adj u hne⟩),
        hdegU3 u hne]
  have hrimW : ∀ w : W, w ≠ wS →
      ((Finset.univ.erase uS).filter (fun u : U ↦ G.adj u w)).card = 2 := by
    intro w hne
    have hEq : (Finset.univ.erase uS).filter (fun u : U ↦ G.adj u w) =
        (Finset.univ.filter (fun u : U ↦ G.adj u w)).erase uS := by
      ext u; simp [and_comm]
    have hmem : uS ∈ Finset.univ.filter (fun u : U ↦ G.adj u w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ uS, huS_adj w hne⟩
    rw [hEq, Finset.card_erase_of_mem hmem, hdegW3 w hne]
  have hotherW : ∀ u : U, u ≠ uS → ∀ w : W, w ≠ wS → G.adj u w →
      ∃ w' : W, w' ≠ wS ∧ w' ≠ w ∧ G.adj u w' ∧
        ∀ x : W, x ≠ wS → (G.adj u x ↔ x = w ∨ x = w') := by
    intro u hu w hw hadj
    rcases Finset.card_eq_two.mp (hrimU u hu) with ⟨a, b, hab, heq⟩
    have hmem : ∀ x : W, (x ≠ wS ∧ G.adj u x) ↔ x = a ∨ x = b := by
      intro x
      have : x ∈ (Finset.univ.erase wS).filter (fun w : W ↦ G.adj u w) ↔ x = a ∨ x = b := by
        rw [heq]; simp
      simpa using this
    rcases (hmem w).mp ⟨hw, hadj⟩ with rfl | rfl
    · have hb_mem := (hmem b).mpr (Or.inr rfl)
      exact ⟨b, hb_mem.1, hab.symm, hb_mem.2, fun x hx ↦
        ⟨fun h ↦ (hmem x).mp ⟨hx, h⟩, fun h ↦ ((hmem x).mpr h).2⟩⟩
    · have ha_mem := (hmem a).mpr (Or.inl rfl)
      exact ⟨a, ha_mem.1, hab, ha_mem.2, fun x hx ↦
        ⟨fun h ↦ ((hmem x).mp ⟨hx, h⟩).symm, fun h ↦ ((hmem x).mpr h.symm).2⟩⟩
  have hotherU : ∀ w : W, w ≠ wS → ∀ u : U, u ≠ uS → G.adj u w →
      ∃ u' : U, u' ≠ uS ∧ u' ≠ u ∧ G.adj u' w ∧
        ∀ x : U, x ≠ uS → (G.adj x w ↔ x = u ∨ x = u') := by
    intro w hw u hu hadj
    rcases Finset.card_eq_two.mp (hrimW w hw) with ⟨a, b, hab, heq⟩
    have hmem : ∀ x : U, (x ≠ uS ∧ G.adj x w) ↔ x = a ∨ x = b := by
      intro x
      have : x ∈ (Finset.univ.erase uS).filter (fun u : U ↦ G.adj u w) ↔ x = a ∨ x = b := by
        rw [heq]; simp
      simpa using this
    rcases (hmem u).mp ⟨hu, hadj⟩ with rfl | rfl
    · have hb_mem := (hmem b).mpr (Or.inr rfl)
      exact ⟨b, hb_mem.1, hab.symm, hb_mem.2, fun x hx ↦
        ⟨fun h ↦ (hmem x).mp ⟨hx, h⟩, fun h ↦ ((hmem x).mpr h).2⟩⟩
    · have ha_mem := (hmem a).mpr (Or.inl rfl)
      exact ⟨a, ha_mem.1, hab, ha_mem.2, fun x hx ↦
        ⟨fun h ↦ ((hmem x).mp ⟨hx, h⟩).symm, fun h ↦ ((hmem x).mpr h.symm).2⟩⟩
  -- No two distinct rim vertices in U can share the exact same 2 rim neighbors.
  have hno_same_rim : ∀ u₁ u₂ : U, u₁ ≠ uS → u₂ ≠ uS → u₁ ≠ u₂ →
      ∀ w₁ w₂ : W, (∀ x : W, x ≠ wS → (G.adj u₁ x ↔ x = w₁ ∨ x = w₂)) →
        ¬ (∀ x : W, x ≠ wS → (G.adj u₂ x ↔ x = w₁ ∨ x = w₂)) := by
    intro u₁ u₂ _ _ h12 w₁ w₂ hN1 hN2
    have hbr2 := hb.2 ({u₁, u₂} : Finset U) (by simp) (by rw [Finset.card_pair h12]; omega)
    rw [Finset.card_pair h12] at hbr2
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u ∈ ({u₁, u₂} : Finset U), G.adj u w) ⊆
        {wS, w₁, w₂} := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, hadj⟩
      by_cases hws : w = wS
      · simp [hws]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl
        · exact Or.inr ((hN1 w hws).mp hadj)
        · exact Or.inr ((hN2 w hws).mp hadj)
    have hle : (Finset.univ.filter (fun w : W ↦ ∃ u ∈ ({u₁, u₂} : Finset U), G.adj u w)).card ≤ 3 := by
      calc _ ≤ ({wS, w₁, w₂} : Finset W).card := Finset.card_le_card hsub
        _ ≤ 3 := by
          calc ({wS, w₁, w₂} : Finset W).card ≤ ({w₁, w₂} : Finset W).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({w₂} : Finset W).card + 1 + 1 := by have := Finset.card_insert_le w₁ {w₂}; omega
            _ = 3 := by simp
    omega
  -- Walk the 8-cycle u₀ - w₀ - u₁ - w₁ - u₂ - w₂ - u₃ - w₃ - u₀ in the rim.
  have hUrem_ne : (Finset.univ.erase uS : Finset U).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h5]; omega)
  rcases hUrem_ne with ⟨u₀, hu₀_er⟩
  have hu₀_ne : u₀ ≠ uS := (Finset.mem_erase.mp hu₀_er).1
  rcases Finset.card_eq_two.mp (hrimU u₀ hu₀_ne) with ⟨w₀, w₃, hw03, hU0set⟩
  have hU0_iff : ∀ x : W, x ≠ wS → (G.adj u₀ x ↔ x = w₀ ∨ x = w₃) := by
    intro x hx
    have : x ∈ (Finset.univ.erase wS).filter (fun w : W ↦ G.adj u₀ w) ↔ x = w₀ ∨ x = w₃ := by
      rw [hU0set]; simp
    simpa [hx] using this
  have hw₀_mem : w₀ ∈ (Finset.univ.erase wS).filter (fun w : W ↦ G.adj u₀ w) := by rw [hU0set]; simp
  have hw₃_mem : w₃ ∈ (Finset.univ.erase wS).filter (fun w : W ↦ G.adj u₀ w) := by rw [hU0set]; simp
  have hw₀_ne : w₀ ≠ wS := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₀_mem).1).1
  have hw₃_ne : w₃ ≠ wS := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₃_mem).1).1
  have hadj_u0_w0 : G.adj u₀ w₀ := (Finset.mem_filter.mp hw₀_mem).2
  have hadj_u0_w3 : G.adj u₀ w₃ := (Finset.mem_filter.mp hw₃_mem).2
  -- u₁ is the other rim neighbor of w₀
  rcases hotherU w₀ hw₀_ne u₀ hu₀_ne hadj_u0_w0 with ⟨u₁, hu₁_ne, hu10, hadj_u1_w0, hW0_iff⟩
  -- w₁ is the other rim neighbor of u₁
  rcases hotherW u₁ hu₁_ne w₀ hw₀_ne hadj_u1_w0 with ⟨w₁, hw₁_ne, hw10, hadj_u1_w1, hU1_iff⟩
  have hw13 : w₁ ≠ w₃ := by
    intro heq
    subst heq
    exact hno_same_rim u₀ u₁ hu₀_ne hu₁_ne hu10.symm w₀ w₁ hU0_iff hU1_iff
  -- u₂ is the other rim neighbor of w₁
  rcases hotherU w₁ hw₁_ne u₁ hu₁_ne hadj_u1_w1 with ⟨u₂, hu₂_ne, hu21, hadj_u2_w1, hW1_iff⟩
  have hu20 : u₂ ≠ u₀ := by
    intro heq
    subst heq
    rcases (hU0_iff w₁ hw₁_ne).mp hadj_u2_w1 with h | h
    · exact hw10 h
    · exact hw13 h
  -- w₂ is the other rim neighbor of u₂
  rcases hotherW u₂ hu₂_ne w₁ hw₁_ne hadj_u2_w1 with ⟨w₂, hw₂_ne, hw21, hadj_u2_w2, hU2_iff⟩
  have hw20 : w₂ ≠ w₀ := by
    intro heq
    subst heq
    rcases (hW0_iff u₂ hu₂_ne).mp hadj_u2_w2 with h | h
    · exact hu20 h
    · exact hu21 h
  have hw23 : w₂ ≠ w₃ := by
    intro heq
    subst heq
    -- Then w₃ has rim neighbors u₀ and u₂, so the 4th rim vertex u₃ ∈ U \ {uS, u₀, u₁, u₂}
    -- cannot be adjacent to w₀, w₁, or w₃, leaving at most 1 rim neighbor in W \ {wS}, contradiction!
    have hW3_iff : ∀ x : U, x ≠ uS → (G.adj x w₂ ↔ x = u₀ ∨ x = u₂) := by
      rcases hotherU w₂ hw₂_ne u₀ hu₀_ne hadj_u0_w3 with ⟨u', _, _, _, hiff⟩
      have hu' : u' = u₂ := by
        rcases (hiff u₂ hu₂_ne).mp hadj_u2_w2 with h | h
        · exact absurd h hu20
        · exact h.symm
      rw [← hu']; exact hiff
    have hex_u3 : ∃ u₃ : U, u₃ ≠ uS ∧ u₃ ≠ u₀ ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by
      have hcard4 : ({uS, u₀, u₁, u₂} : Finset U).card ≤ 4 := by
        calc ({uS, u₀, u₁, u₂} : Finset U).card ≤ ({u₀, u₁, u₂} : Finset U).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({u₁, u₂} : Finset U).card + 1 + 1 := by have := Finset.card_insert_le u₀ {u₁, u₂}; omega
          _ ≤ ({u₂} : Finset U).card + 1 + 1 + 1 := by have := Finset.card_insert_le u₁ {u₂}; omega
          _ = 4 := by simp
      have hne : (Finset.univ \ ({uS, u₀, u₁, u₂} : Finset U)).Nonempty :=
        Finset.card_pos.mp (by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({uS, u₀, u₁, u₂} : Finset U))
          rw [Finset.card_univ, h5] at this; omega)
      rcases hne with ⟨u₃, hu₃⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hu₃
      exact ⟨u₃, hu₃.1, hu₃.2.1, hu₃.2.2.1, hu₃.2.2.2⟩
    rcases hex_u3 with ⟨u₃, hu₃_ne, hu30, hu31, hu32⟩
    have hsub : (Finset.univ.erase wS).filter (fun w : W ↦ G.adj u₃ w) ⊆
        (Finset.univ.erase wS) \ {w₀, w₁, w₂} := by
      intro w hw
      have hw_er := (Finset.mem_filter.mp hw).1
      have hadj := (Finset.mem_filter.mp hw).2
      refine Finset.mem_sdiff.mpr ⟨hw_er, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; rcases (hW0_iff u₃ hu₃_ne).mp hadj with h | h; exact hu30 h; exact hu31 h
      · rintro rfl; rcases (hW1_iff u₃ hu₃_ne).mp hadj with h | h; exact hu31 h; exact hu32 h
      · rintro rfl; rcases (hW3_iff u₃ hu₃_ne).mp hadj with h | h; exact hu30 h; exact hu32 h
    have h3sub : ({w₀, w₁, w₂} : Finset W) ⊆ Finset.univ.erase wS := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases hw with rfl | rfl | rfl; exact hw₀_ne; exact hw₁_ne; exact hw₂_ne
    have h3card : ({w₀, w₁, w₂} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hw21.symm]
      simp [hw10.symm, hw20.symm]
    have hsdiff := Finset.card_sdiff_add_card_eq_card h3sub
    have her4 : (Finset.univ.erase wS : Finset W).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hW5]
    have hle := Finset.card_le_card hsub
    have h2 := hrimU u₃ hu₃_ne
    omega
  -- u₃ is the other rim neighbor of w₂
  rcases hotherU w₂ hw₂_ne u₂ hu₂_ne hadj_u2_w2 with ⟨u₃, hu₃_ne, hu32, hadj_u3_w2, hW2_iff⟩
  have hu30 : u₃ ≠ u₀ := by
    intro heq; subst heq
    rcases (hU0_iff w₂ hw₂_ne).mp hadj_u3_w2 with h | h
    · exact hw20 h
    · exact hw23 h
  have hu31 : u₃ ≠ u₁ := by
    intro heq; subst heq
    rcases (hU1_iff w₂ hw₂_ne).mp hadj_u3_w2 with h | h
    · exact hw20 h
    · exact hw21 h
  -- The other rim neighbor of u₃ must be w₃
  rcases hotherW u₃ hu₃_ne w₂ hw₂_ne hadj_u3_w2 with ⟨w', hw'_ne, hw'2, hadj_u3_w', hU3_iff⟩
  have hw'0 : w' ≠ w₀ := by
    intro heq; subst heq
    rcases (hW0_iff u₃ hu₃_ne).mp hadj_u3_w' with h | h
    · exact hu30 h
    · exact hu31 h
  have hw'1 : w' ≠ w₁ := by
    intro heq; subst heq
    rcases (hW1_iff u₃ hu₃_ne).mp hadj_u3_w' with h | h
    · exact hu31 h
    · exact hu32 h
  have hWall : ({wS, w₀, w₁, w₂, w₃} : Finset W) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair hw23, hW5]
    · simp [hw10.symm, hw21.symm, hw13]
    · simp [hw10.symm, hw20.symm, hw03]
    · simp [hw₀_ne.symm, hw₁_ne.symm, hw₂_ne.symm, hw₃_ne.symm]
  have hw'_eq_w3 : w' = w₃ := by
    have : w' ∈ ({wS, w₀, w₁, w₂, w₃} : Finset W) := by rw [hWall]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h
    · exact absurd h hw'_ne
    · exact absurd h hw'0
    · exact absurd h hw'1
    · exact absurd h hw'2
    · exact h
  rw [hw'_eq_w3] at hadj_u3_w' hU3_iff
  -- Build the bijections Option (Fin 4) ≃ U and Option (Fin 4) ≃ W.
  let fU : Option (Fin 4) → U := fun x ↦
    match x with
    | none => uS
    | some 0 => u₀
    | some 1 => u₁
    | some 2 => u₂
    | some 3 => u₃
  let fW : Option (Fin 4) → W := fun x ↦
    match x with
    | none => wS
    | some 0 => w₀
    | some 1 => w₁
    | some 2 => w₂
    | some 3 => w₃
  have hfU_inj : Function.Injective fU := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => fin_cases j <;> simp [fU] at hab <;>
          first | exact absurd hab.symm hu₀_ne | exact absurd hab.symm hu₁_ne |
                  exact absurd hab.symm hu₂_ne | exact absurd hab.symm hu₃_ne
    | some i =>
      cases b with
      | none => fin_cases i <;> simp [fU] at hab <;>
          first | exact absurd hab hu₀_ne | exact absurd hab hu₁_ne |
                  exact absurd hab hu₂_ne | exact absurd hab hu₃_ne
      | some j =>
        fin_cases i <;> fin_cases j <;> simp [fU] at hab ⊢ <;>
          first | exact absurd hab hu10.symm | exact absurd hab hu20.symm |
                  exact absurd hab hu30.symm | exact absurd hab hu10 |
                  exact absurd hab hu21.symm | exact absurd hab hu31.symm |
                  exact absurd hab hu20 | exact absurd hab hu21 |
                  exact absurd hab hu32.symm | exact absurd hab hu30 |
                  exact absurd hab hu31 | exact absurd hab hu32
  have hfW_inj : Function.Injective fW := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => fin_cases j <;> simp [fW] at hab <;>
          first | exact absurd hab.symm hw₀_ne | exact absurd hab.symm hw₁_ne |
                  exact absurd hab.symm hw₂_ne | exact absurd hab.symm hw₃_ne
    | some i =>
      cases b with
      | none => fin_cases i <;> simp [fW] at hab <;>
          first | exact absurd hab hw₀_ne | exact absurd hab hw₁_ne |
                  exact absurd hab hw₂_ne | exact absurd hab hw₃_ne
      | some j =>
        fin_cases i <;> fin_cases j <;> simp [fW] at hab ⊢ <;>
          first | exact absurd hab hw10.symm | exact absurd hab hw20.symm |
                  exact absurd hab hw03 | exact absurd hab hw10 |
                  exact absurd hab hw21.symm | exact absurd hab hw13 |
                  exact absurd hab hw20 | exact absurd hab hw21 |
                  exact absurd hab hw23 | exact absurd hab hw03.symm |
                  exact absurd hab hw13.symm | exact absurd hab hw23.symm
  have hcardOpt : Fintype.card (Option (Fin 4)) = 5 := by decide
  let eU : Option (Fin 4) ≃ U :=
    Equiv.ofBijective fU ((Fintype.bijective_iff_injective_and_card fU).mpr ⟨hfU_inj, by omega⟩)
  let eW : Option (Fin 4) ≃ W :=
    Equiv.ofBijective fW ((Fintype.bijective_iff_injective_and_card fW).mpr ⟨hfW_inj, by omega⟩)
  refine ⟨{
    eU := eU
    eW := eW
    map_adj := fun a b ↦ by
      have h1 : eU a = fU a := rfl
      have h2 : eW b = fW b := rfl
      rw [h1, h2]
      cases a with
      | none =>
        cases b with
        | none => simp [biwheel, fU, fW, hnotadj]
        | some j =>
          fin_cases j <;> simp [biwheel, fU, fW] <;>
            first | exact huS_adj w₀ hw₀_ne | exact huS_adj w₁ hw₁_ne |
                    exact huS_adj w₂ hw₂_ne | exact huS_adj w₃ hw₃_ne
      | some i =>
        cases b with
        | none =>
          fin_cases i <;> simp [biwheel, fU, fW] <;>
            first | exact hwS_adj u₀ hu₀_ne | exact hwS_adj u₁ hu₁_ne |
                    exact hwS_adj u₂ hu₂_ne | exact hwS_adj u₃ hu₃_ne
        | some j =>
          fin_cases i <;> fin_cases j <;>
            simp [biwheel, finPred, fU, fW] <;>
            first
            | exact hadj_u0_w0 | exact hadj_u0_w3 | exact hadj_u1_w0 | exact hadj_u1_w1
            | exact hadj_u2_w1 | exact hadj_u2_w2 | exact hadj_u3_w2 | exact hadj_u3_w'
            | exact fun h ↦ ((hU0_iff w₁ hw₁_ne).mp h).elim hw10 hw13
            | exact fun h ↦ ((hU0_iff w₂ hw₂_ne).mp h).elim hw20 hw23
            | exact fun h ↦ ((hU1_iff w₂ hw₂_ne).mp h).elim hw20 hw21
            | exact fun h ↦ ((hU1_iff w₃ hw₃_ne).mp h).elim (fun h1 ↦ hw03 h1.symm) (fun h1 ↦ hw13 h1.symm)
            | exact fun h ↦ ((hU2_iff w₀ hw₀_ne).mp h).elim (fun h1 ↦ hw10 h1.symm) (fun h1 ↦ hw20 h1.symm)
            | exact fun h ↦ ((hU2_iff w₃ hw₃_ne).mp h).elim (fun h1 ↦ hw13 h1.symm) (fun h1 ↦ hw23 h1.symm)
            | exact fun h ↦ ((hU3_iff w₀ hw₀_ne).mp h).elim (fun h1 ↦ hw20 h1.symm) hw03
            | exact fun h ↦ ((hU3_iff w₁ hw₁_ne).mp h).elim (fun h1 ↦ hw21 h1.symm) hw13
  }⟩

/-- Every bipartite graph with |U| = |W| = 4 and minimum degree at least 3 on both sides is a brace. -/
theorem isBrace_of_card_four_minDeg_three {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {H : BipGraph U W}
    (hU4 : Fintype.card U = 4) (hW4 : Fintype.card W = 4)
    (hdU : letI := H.decAdj; ∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ H.adj u w)).card)
    (hdW : letI := H.decAdj; ∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ H.adj u w)).card) :
    H.IsBrace := by
  letI := H.decAdj
  refine ⟨by omega, fun S hSne hSle ↦ ?_⟩
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hSle2 : S.card ≤ 2 := by omega
  by_cases hS1 : S.card = 1
  · rcases Finset.card_eq_one.mp hS1 with ⟨u, rfl⟩
    have heq : Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), H.adj x w) =
        Finset.univ.filter (fun w : W ↦ H.adj u w) := by ext w; simp
    rw [heq, Finset.card_singleton]
    have := hdU u; omega
  · have hS2 : S.card = 2 := by omega
    have hNeq : Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, H.adj u w) = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro w
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hno
      push Not at hno
      have hsub : Finset.univ.filter (fun u : U ↦ H.adj u w) ⊆ Finset.univ \ S := by
        intro u hu
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huS ↦ hno u huS (Finset.mem_filter.mp hu).2⟩
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, hU4, hS2] at hsdiff
      have hle := Finset.card_le_card hsub
      have h3 := hdW w
      omega
    rw [hNeq, Finset.card_univ, hW4, hS2]

/-- **Case 2 of non-3-regular minimal braces at |U| = 5:**
If the unique degree-4 vertices uS ∈ U and wS ∈ W are adjacent, then G has a thin edge
(obtained by deleting (u₀, wS) for any u₀ ∉ {uS, u_miss} and bicontracting u₀). -/
theorem exists_thinEdge_of_unique_degFour_adj {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hmin : IsBraceMinimal G)
    (h5 : Fintype.card U = 5)
    {uS : U} {wS : W}
    (huS4 : letI := G.decAdj; (Finset.univ.filter (fun w : W ↦ G.adj uS w)).card = 4)
    (hwS4 : letI := G.decAdj; (Finset.univ.filter (fun u : U ↦ G.adj u wS)).card = 4)
    (hdegU3 : letI := G.decAdj; ∀ u : U, u ≠ uS → (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW3 : letI := G.decAdj; ∀ w : W, w ≠ wS → (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3)
    (hadj : G.adj uS wS) :
    ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  letI := G.decAdj
  have hW5 : Fintype.card W = 5 := by rw [← hmin.1.1, h5]
  -- Unique non-neighbor w_miss of uS
  have hmissW_card : (Finset.univ.filter (fun w : W ↦ ¬ G.adj uS w)).card = 1 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun w : W ↦ G.adj uS w)
    rw [huS4, Finset.card_univ, hW5] at hsum; omega
  rcases Finset.card_eq_one.mp hmissW_card with ⟨w_miss, hw_miss_eq⟩
  have hw_miss_iff : ∀ w : W, ¬ G.adj uS w ↔ w = w_miss := by
    intro w
    have : w ∈ Finset.univ.filter (fun w : W ↦ ¬ G.adj uS w) ↔ w = w_miss := by
      rw [hw_miss_eq, Finset.mem_singleton]
    simpa using this
  have hnot_uS_wmiss : ¬ G.adj uS w_miss := (hw_miss_iff w_miss).mpr rfl
  have hwmiss_ne_wS : w_miss ≠ wS := fun h ↦ hnot_uS_wmiss (h ▸ hadj)
  have huS_adj_of_ne : ∀ w : W, w ≠ w_miss → G.adj uS w := by
    intro w hne; by_contra h; exact hne ((hw_miss_iff w).mp h)
  -- Blocking tight set for (uS, wS) gives u_miss ≠ uS with N(u_miss) = N(uS) \ {wS}.
  rcases exists_degThree_of_degFour_adj_card_five hmin h5 hadj huS4 hwS4 with
    ⟨u_miss, humiss_ne_uS, _, humiss_adj⟩
  have hnot_umiss_wS : ¬ G.adj u_miss wS := fun h ↦ ((humiss_adj wS).mp h).2 rfl
  have hnot_umiss_wmiss : ¬ G.adj u_miss w_miss := fun h ↦ hnot_uS_wmiss ((humiss_adj w_miss).mp h).1
  -- u_miss is the unique non-neighbor of wS
  have hwS_adj_of_ne : ∀ u : U, u ≠ u_miss → G.adj u wS := by
    have hsub : Finset.univ.filter (fun u : U ↦ G.adj u wS) ⊆ Finset.univ.erase u_miss := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hnot_umiss_wS (heq ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩
    have hcard : (Finset.univ.erase u_miss).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h5]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro u hne
    have : u ∈ Finset.univ.filter (fun u : U ↦ G.adj u wS) := by
      rw [hEq]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    exact (Finset.mem_filter.mp this).2
  -- w_miss has degree 3 and is non-adjacent to uS and u_miss, so it is adjacent to all u ∉ {uS, u_miss}.
  have hwmiss_adj_of_ne : ∀ u : U, u ≠ uS → u ≠ u_miss → G.adj u w_miss := by
    have hsub : Finset.univ.filter (fun u : U ↦ G.adj u w_miss) ⊆
        Finset.univ \ ({uS, u_miss} : Finset U) := by
      intro u hu
      have hadju := (Finset.mem_filter.mp hu).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hnot_uS_wmiss (h ▸ hadju), fun h ↦ hnot_umiss_wmiss (h ▸ hadju)⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({uS, u_miss} : Finset U))
    rw [Finset.card_pair humiss_ne_uS.symm, Finset.card_univ, h5] at hsdiff
    have hdwm : (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card = 3 :=
      hdegW3 w_miss hwmiss_ne_wS
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro u h1 h2
    have : u ∈ Finset.univ.filter (fun u : U ↦ G.adj u w_miss) := by
      rw [hEq]; simp [h1, h2]
    exact (Finset.mem_filter.mp this).2
  -- Pick u₀ ∈ U \ {uS, u_miss}.
  have hU3_ne : (Finset.univ \ ({uS, u_miss} : Finset U)).Nonempty := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({uS, u_miss} : Finset U))
    rw [Finset.card_pair humiss_ne_uS.symm, Finset.card_univ, h5] at hsdiff
    exact Finset.card_pos.mp (by omega)
  rcases hU3_ne with ⟨u₀, hu₀_mem⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hu₀_mem
  rcases hu₀_mem with ⟨hu0_ne_uS, hu0_ne_umiss⟩
  have hadj_u0_wS : G.adj u₀ wS := hwS_adj_of_ne u₀ hu0_ne_umiss
  have hadj_u0_wmiss : G.adj u₀ w_miss := hwmiss_adj_of_ne u₀ hu0_ne_uS hu0_ne_umiss
  -- u₀ has degree 3 and is adjacent to wS and w_miss, so it has a unique 3rd neighbor w₀.
  have hcard_u0_rem : ((Finset.univ.filter (fun w : W ↦ G.adj u₀ w)) \ {wS, w_miss}).card = 1 := by
    have hsub : ({wS, w_miss} : Finset W) ⊆ Finset.univ.filter (fun w : W ↦ G.adj u₀ w) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hw with rfl | rfl; exact hadj_u0_wS; exact hadj_u0_wmiss
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hwmiss_ne_wS.symm, hdegU3 u₀ hu0_ne_uS] at hsdiff
    omega
  rcases Finset.card_eq_one.mp hcard_u0_rem with ⟨w₀, hw0_eq⟩
  have hw0_mem : w₀ ∈ (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)) \ {wS, w_miss} := by
    rw [hw0_eq]; exact Finset.mem_singleton_self _
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hw0_mem
  rcases hw0_mem with ⟨hadj_u0_w0, hw0_ne_wS, hw0_ne_wmiss⟩
  have hu0_nbrs : ∀ w : W, G.adj u₀ w ↔ w = wS ∨ w = w_miss ∨ w = w₀ := by
    intro w
    constructor
    · intro h
      by_cases h1 : w = wS
      · exact Or.inl h1
      · by_cases h2 : w = w_miss
        · exact Or.inr (Or.inl h2)
        · have : w ∈ (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)) \ {wS, w_miss} := by
            simp [h, h1, h2]
          rw [hw0_eq, Finset.mem_singleton] at this
          exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl)
      · exact hadj_u0_wS
      · exact hadj_u0_wmiss
      · exact hadj_u0_w0
  -- Neighbors of w₀ in G are exactly {uS, u_miss, u₀}!
  have hadj_uS_w0 : G.adj uS w₀ := huS_adj_of_ne w₀ hw0_ne_wmiss
  have hadj_umiss_w0 : G.adj u_miss w₀ := (humiss_adj w₀).mpr ⟨hadj_uS_w0, hw0_ne_wS⟩
  have hw0_nbrs : ∀ u : U, G.adj u w₀ ↔ u = uS ∨ u = u_miss ∨ u = u₀ := by
    have hsub : ({uS, u_miss, u₀} : Finset U) ⊆ Finset.univ.filter (fun u : U ↦ G.adj u w₀) := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hu with rfl | rfl | rfl
      · exact hadj_uS_w0
      · exact hadj_umiss_w0
      · exact hadj_u0_w0
    have h3 : ({uS, u_miss, u₀} : Finset U).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hu0_ne_umiss)]
      simp [humiss_ne_uS.symm, Ne.symm hu0_ne_uS]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [h3, hdegW3 w₀ hw0_ne_wS])
    intro u
    have : u ∈ ({uS, u_miss, u₀} : Finset U) ↔ u ∈ Finset.univ.filter (fun u : U ↦ G.adj u w₀) := by
      rw [hEq]
    simpa using this.symm
  -- In deleteEdge G u₀ wS, u₀ has degree 2 with neighbors w_miss and w₀.
  let G' := deleteEdge G u₀ wS
  have hdeg2 : HasDegTwoU G' u₀ w_miss w₀ := by
    refine ⟨(Ne.symm hw0_ne_wmiss), fun w ↦ ?_⟩
    simp only [G', deleteEdge, hu0_nbrs]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd ⟨trivial, rfl⟩ hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), fun h ↦ hwmiss_ne_wS h.2⟩
      · exact ⟨Or.inr (Or.inr rfl), fun h ↦ hw0_ne_wS h.2⟩
  -- Bicontract u₀ identifying w_miss and w₀ into w_miss.
  let H := bicontractU G' u₀ w_miss w₀
  letI := H.decAdj
  have hU'4 : Fintype.card {u : U // u ≠ u₀} = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, h5]
  have hW'4 : Fintype.card {w : W // w ≠ w₀} = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hW5]
  -- Explicit adjacency characterization for H
  have hH_adj : ∀ (u : {u : U // u ≠ u₀}) (w : {w : W // w ≠ w₀}),
      H.adj u w ↔ if w.val = w_miss then G.adj u.val w_miss ∨ G.adj u.val w₀ else G.adj u.val w.val := by
    intro u w
    have hG' : ∀ x : W, G'.adj u.val x ↔ G.adj u.val x := fun x ↦ by
      simp [G', deleteEdge, u.prop]
    simp only [H, bicontractU, BipGraph.dual, bicontractW]
    split_ifs <;> simp [hG']
  -- Every u ∈ U' has H.adj u ⟨w_miss, _⟩
  have hH_wmiss : ∀ u : {u : U // u ≠ u₀}, H.adj u ⟨w_miss, Ne.symm hw0_ne_wmiss⟩ := by
    intro u
    rw [hH_adj]
    simp only [ite_true]
    by_cases h1 : u.val = uS
    · exact Or.inr (h1 ▸ hadj_uS_w0)
    · by_cases h2 : u.val = u_miss
      · exact Or.inr (h2 ▸ hadj_umiss_w0)
      · exact Or.inl (hwmiss_adj_of_ne u.val h1 h2)
  -- Minimum degree ≥ 3 on U'
  have hdU' : ∀ u : {u : U // u ≠ u₀},
      3 ≤ (Finset.univ.filter (fun w : {w : W // w ≠ w₀} ↦ H.adj u w)).card := by
    intro u
    by_cases h1 : u.val = uS
    · -- uS is adjacent to ALL 4 vertices of W'
      have hall : Finset.univ.filter (fun w : {w : W // w ≠ w₀} ↦ H.adj u w) = Finset.univ := by
        apply Finset.eq_univ_iff_forall.mpr
        intro w
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hH_adj]
        split_ifs with hwm
        · exact Or.inr (h1 ▸ hadj_uS_w0)
        · exact h1 ▸ huS_adj_of_ne w.val hwm
      rw [hall, Finset.card_univ, hW'4]; omega
    · by_cases h2 : u.val = u_miss
      · -- u_miss is adjacent to all w ∈ W' except wS
        have hsub : (Finset.univ.erase ⟨wS, Ne.symm hw0_ne_wS⟩ : Finset {w : W // w ≠ w₀}) ⊆
            Finset.univ.filter (fun w : {w : W // w ≠ w₀} ↦ H.adj u w) := by
          intro w hw
          have hne : w.val ≠ wS := fun heq ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hH_adj]
          split_ifs with hwm
          · exact Or.inr (h2 ▸ hadj_umiss_w0)
          · exact h2 ▸ (humiss_adj w.val).mpr ⟨huS_adj_of_ne w.val hwm, hne⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hW'4] at hcard
        omega
      · -- u ∉ {uS, u_miss, u₀}: ¬ G.adj u w₀, so all 3 G-neighbors of u survive in W'!
        have hnot_w0 : ¬ G.adj u.val w₀ := by
          intro h
          rcases (hw0_nbrs u.val).mp h with h' | h' | h'
          · exact h1 h'
          · exact h2 h'
          · exact u.prop h'
        let emb : {w : W // w ≠ w₀} ↪ W := Function.Embedding.subtype _
        have hsub : Finset.univ.filter (fun w : W ↦ G.adj u.val w) ⊆
            (Finset.univ.filter (fun w : {w : W // w ≠ w₀} ↦ H.adj u w)).map emb := by
          intro w hw
          have hadjw := (Finset.mem_filter.mp hw).2
          have hne : w ≠ w₀ := fun heq ↦ hnot_w0 (heq ▸ hadjw)
          refine Finset.mem_map.mpr ⟨⟨w, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [hH_adj]
          split_ifs with hwm
          · exact Or.inl (hwm ▸ hadjw)
          · exact hadjw
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_map, hdegU3 u.val h1] at hcard
        exact hcard
  -- Minimum degree ≥ 3 on W'
  have hdW' : ∀ w : {w : W // w ≠ w₀},
      3 ≤ (Finset.univ.filter (fun u : {u : U // u ≠ u₀} ↦ H.adj u w)).card := by
    intro w
    by_cases hwm : w.val = w_miss
    · have hall : Finset.univ.filter (fun u : {u : U // u ≠ u₀} ↦ H.adj u w) = Finset.univ := by
        apply Finset.eq_univ_iff_forall.mpr
        intro u
        have hweq : w = ⟨w_miss, Ne.symm hw0_ne_wmiss⟩ := Subtype.ext hwm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweq ▸ hH_wmiss u⟩
      rw [hall, Finset.card_univ, hU'4]; omega
    · by_cases hws : w.val = wS
      · -- wS is adjacent to all u ∈ U' except u_miss
        have hsub : (Finset.univ.erase ⟨u_miss, Ne.symm hu0_ne_umiss⟩ : Finset {u : U // u ≠ u₀}) ⊆
            Finset.univ.filter (fun u : {u : U // u ≠ u₀} ↦ H.adj u w) := by
          intro u hu
          have hne : u.val ≠ u_miss := fun heq ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext heq)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hH_adj, if_neg hwm, hws]
          exact hwS_adj_of_ne u.val hne
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hU'4] at hcard
        omega
      · -- w ∉ {wS, w_miss, w₀}: ¬ G.adj u₀ w, so all 3 G-neighbors of w survive in U'!
        have hnot_u0 : ¬ G.adj u₀ w.val := by
          intro h
          rcases (hu0_nbrs w.val).mp h with h' | h' | h'
          · exact hws h'
          · exact hwm h'
          · exact w.prop h'
        let emb : {u : U // u ≠ u₀} ↪ U := Function.Embedding.subtype _
        have hsub : Finset.univ.filter (fun u : U ↦ G.adj u w.val) ⊆
            (Finset.univ.filter (fun u : {u : U // u ≠ u₀} ↦ H.adj u w)).map emb := by
          intro u hu
          have hadju := (Finset.mem_filter.mp hu).2
          have hne : u ≠ u₀ := fun heq ↦ hnot_u0 (heq ▸ hadju)
          refine Finset.mem_map.mpr ⟨⟨u, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [hH_adj, if_neg hwm]
          exact hadju
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_map, hdegW3 w.val hws] at hcard
        exact hcard
  have hHb : H.IsBrace := isBrace_of_card_four_minDeg_three hU'4 hW'4 hdU' hdW'
  exact ⟨u₀, wS, hadj_u0_wS,
    {u : U // u ≠ u₀}, {w : W // w ≠ w₀},
    inferInstance, inferInstance, inferInstance, inferInstance,
    H, BraceRetractStepAt.delBicontractU hadj_u0_wS hmin.1.1 hdeg2, hHb⟩

/-- **Unconditional non-3-regular case of McCuaigMinimalThinEdgeDichotomy at |U| = 5:**
Every non-3-regular brace-minimal brace G with |U| = 5 is either a McCuaig primitive brace
(specifically biwheel 4) or has a thin edge (u₀, w₀). -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_not_cubic_card_five {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5)
    (hnotcubic : letI := G.decAdj;
      ¬ ((∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3) ∧
         (∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3))) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  letI := G.decAdj
  rcases exists_unique_degFour_of_not_cubic_isBraceMinimal_card_five hmin h5 hnotcubic with
    ⟨uS, wS, huS4, hwS4, hdegU3, hdegW3⟩
  by_cases hadj : G.adj uS wS
  · exact Or.inr (exists_thinEdge_of_unique_degFour_adj hmin h5 huS4 hwS4 hdegU3 hdegW3 hadj)
  · exact Or.inl (Or.inr (Or.inr ⟨4, by decide,
      iso_biwheel_four_of_unique_degFour_not_adj hmin.1 h5 huS4 hwS4 hdegU3 hdegW3 hadj⟩))

/-- **Unconditional complete McCuaigMinimalThinEdgeDichotomy at |U| = 5:**
Every brace-minimal bipartite brace G with |U| = 5 (3-regular or not) is either a McCuaig
primitive brace (mobiusLadder 5 or biwheel 4) or has a thin edge. -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_card_five {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : Fintype.card U = 5) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  letI := G.decAdj
  by_cases hcub :
      (∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3) ∧
      (∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3)
  · exact mcCuaigMinimalThinEdgeDichotomy_of_cubic_card_five hmin h5 hcub.1 hcub.2
  · exact mcCuaigMinimalThinEdgeDichotomy_of_not_cubic_card_five hmin h5 hcub

/-- **Unconditional complete McCuaigThinEdgeDichotomy at |U| = 5:**
Every bipartite brace G (minimal or not) with |U| = 5 is either a McCuaig primitive brace
or has a thin edge. -/
theorem mcCuaigThinEdgeDichotomy_of_card_five {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h5 : Fintype.card U = 5) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  by_cases hmin : IsBraceMinimal G
  · exact mcCuaigMinimalThinEdgeDichotomy_of_card_five hmin h5
  · exact Or.inr (exists_thinEdge_of_not_isBraceMinimal hb hmin)


/-! ### 16. D3-7: General all-n structural theorems and degree-(|U|-1) classification (6 ≤ |U|) -/

/-- Helper for exists_degThree_of_isBraceMinimal: a minimum-cardinality tight set across G and
G.dual in a brace-minimal brace with minimum degree ≥ 4 leads to a contradiction. -/
private lemma false_of_min_tightSet_minDeg_four {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {H : BipGraph A B}
    (hHmin : IsBraceMinimal H)
    (hA4 : letI := H.decAdj; ∀ a : A, 4 ≤ (Finset.univ.filter (fun b : B ↦ H.adj a b)).card)
    (hB4 : letI := H.decAdj; ∀ b : B, 4 ≤ (Finset.univ.filter (fun a : A ↦ H.adj a b)).card)
    {S : Finset A} (hS : IsTightSet H S)
    (hminA : ∀ T : Finset A, IsTightSet H T → S.card ≤ T.card)
    (hminB : ∀ T : Finset B, IsTightSet H.dual T → S.card ≤ T.card) :
    False := by
  letI := H.decAdj
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    have hS1 : S.card = 1 := by
      have hpos := Finset.card_pos.mpr hS.1
      omega
    rcases Finset.card_eq_one.mp hS1 with ⟨a, rfl⟩
    have hN : nbrs H {a} = Finset.univ.filter (fun b : B ↦ H.adj a b) := by
      ext b; simp [mem_nbrs]
    have h1 := hS.2.2
    rw [hN, Finset.card_singleton] at h1
    have h2 := hA4 a
    omega
  have hdisj_nbr : ∀ a ∈ S, ∀ b : B, H.adj a b → ∀ a' ∈ S, a' ≠ a → ¬ H.adj a' b := by
    intro a haS b hab a' ha'S hne
    have hnotrem : ¬ IsRemovableEdge H a b := hHmin.2 a b
    rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hHmin.1 hab).mp hnotrem with ⟨T, hblk⟩
    have hT3 : T.card + 3 ≤ Fintype.card A := by
      have h := card_blocking_tightSet_le_of_degW_ge hblk (hB4 b)
      omega
    have hdualT := (isTightSet_compl_nbrs_dual hHmin.1 hblk.1 hT3).1
    have hcompl_card : (Finset.univ \ nbrs H T).card + (nbrs H T).card = Fintype.card B := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (nbrs H T))
    have hSle_compl : S.card ≤ (Finset.univ \ nbrs H T).card := hminB _ hdualT
    have hinter_ne : (S ∩ T).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨haS, hblk.2.1⟩⟩
    have hinter_pos : 1 ≤ (S ∩ T).card := Finset.card_pos.mpr hinter_ne
    have hST_eq := Finset.card_union_add_card_inter S T
    have hNT := hblk.1.2.2
    have hAB := hHmin.1.1
    have hunion_le : (S ∪ T).card + 2 ≤ Fintype.card A := by omega
    have hST_tight := (isTightSet_inter_and_union hHmin.1 hS hblk.1 hinter_ne hunion_le).1
    have hSle_inter : S.card ≤ (S ∩ T).card := hminA _ hST_tight
    have hST_eq_S : S ∩ T = S :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hSle_inter
    have ha'T : a' ∈ T := (Finset.mem_inter.mp (hST_eq_S.symm ▸ ha'S)).2
    exact hblk.2.2 a' ha'T hne
  have hsum_le : ∑ a ∈ S, (Finset.univ.filter (fun b : B ↦ H.adj a b)).card ≤ (nbrs H S).card := by
    have hdisj : Set.PairwiseDisjoint (S : Set A)
        (fun a ↦ Finset.univ.filter (fun b : B ↦ H.adj a b)) := by
      intro a₁ ha₁ a₂ ha₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro b hb₁ hb₂
      exact hdisj_nbr a₁ ha₁ b (Finset.mem_filter.mp hb₁).2 a₂ ha₂ hne.symm
        (Finset.mem_filter.mp hb₂).2
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card ?_
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨a, haS, hab⟩
    exact mem_nbrs.mpr ⟨a, haS, (Finset.mem_filter.mp hab).2⟩
  have hsum_ge : 4 * S.card ≤ ∑ a ∈ S, (Finset.univ.filter (fun b : B ↦ H.adj a b)).card := by
    calc 4 * S.card = ∑ _a ∈ S, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S, (Finset.univ.filter (fun b : B ↦ H.adj a b)).card :=
          Finset.sum_le_sum (fun a _ ↦ hA4 a)
  have hNS := hS.2.2
  omega

/-- **Unconditional existence of a degree-3 vertex in every brace-minimal brace (all |U| ≥ 3):**
Every brace-minimal bipartite brace G with 3 ≤ |U| has at least one vertex of degree 3
(either in U or in W). This generalizes exists_degThree_of_isBraceMinimal_card_five to all sizes. -/
theorem exists_degThree_of_isBraceMinimal {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h3 : 3 ≤ Fintype.card U) :
    letI := G.decAdj
    (∃ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3) ∨
    (∃ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) := by
  classical
  letI := G.decAdj
  by_contra hno
  push Not at hno
  have hdegU4 : ∀ u : U, 4 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    intro u
    have hge3 : 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
      have h := hmin.1.2 {u} (Finset.singleton_nonempty u) (by simp [h3])
      have heq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
          Finset.univ.filter (fun w : W ↦ G.adj u w) := by ext w; simp
      rw [heq] at h; simpa using h
    have hne3 := hno.1 u
    omega
  have hdegW4 : ∀ w : W, 4 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
    intro w
    have hge3 : 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
      have hW3 : 3 ≤ Fintype.card W := by rw [← hmin.1.1]; exact h3
      have h := (isBrace_dual hmin.1).2 {w} (Finset.singleton_nonempty w) (by simp [hW3])
      have heq : (Finset.univ.filter (fun u : U ↦ ∃ y ∈ ({w} : Finset W), G.dual.adj y u)) =
          Finset.univ.filter (fun u : U ↦ G.adj u w) := by ext u; simp [BipGraph.dual]
      rw [heq] at h; simpa using h
    have hne3 := hno.2 w
    omega
  have hU_ne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  rcases hU_ne with ⟨u₀⟩
  have hN0_pos : 0 < (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card := by
    have := hdegU4 u₀; omega
  rcases Finset.card_pos.mp hN0_pos with ⟨w₀, hw₀⟩
  have hadj0 : G.adj u₀ w₀ := (Finset.mem_filter.mp hw₀).2
  rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 hadj0).mp (hmin.2 u₀ w₀) with
    ⟨T₀, hblk₀⟩
  let P : ℕ → Prop := fun k ↦
    (∃ S : Finset U, IsTightSet G S ∧ S.card = k) ∨
    (∃ T : Finset W, IsTightSet G.dual T ∧ T.card = k)
  have hPex : ∃ k, P k := ⟨T₀.card, Or.inl ⟨T₀, hblk₀.1, rfl⟩⟩
  let k := Nat.find hPex
  have hk : P k := Nat.find_spec hPex
  have hk_min : ∀ m, P m → k ≤ m := fun m hm ↦ Nat.find_min' hPex hm
  rcases hk with ⟨S, hS, hScard⟩ | ⟨T, hT, hTcard⟩
  · exact false_of_min_tightSet_minDeg_four hmin hdegU4 hdegW4 hS
      (fun X hX ↦ hScard ▸ hk_min X.card (Or.inl ⟨X, hX, rfl⟩))
      (fun Y hY ↦ hScard ▸ hk_min Y.card (Or.inr ⟨Y, hY, rfl⟩))
  · have hdegU4_dual : letI := G.dual.decAdj;
        ∀ w : W, 4 ≤ (Finset.univ.filter (fun u : U ↦ G.dual.adj w u)).card := hdegW4
    have hdegW4_dual : letI := G.dual.decAdj;
        ∀ u : U, 4 ≤ (Finset.univ.filter (fun w : W ↦ G.dual.adj w u)).card := hdegU4
    exact false_of_min_tightSet_minDeg_four (isBraceMinimal_dual.mp hmin)
      hdegU4_dual hdegW4_dual hT
      (fun Y hY ↦ hTcard ▸ hk_min Y.card (Or.inr ⟨Y, hY, rfl⟩))
      (fun X hX ↦ hTcard ▸ hk_min X.card (Or.inl ⟨X, hX, rfl⟩))

/-- **No universal vertex in U for any brace-minimal brace with 4 ≤ |U|:**
Every vertex u ∈ U has degree at most |U| - 1 (i.e. deg(u) + 1 ≤ |U|). -/
theorem degU_le_pred_of_isBraceMinimal {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h4 : 4 ≤ Fintype.card U) (u₀ : U) :
    letI := G.decAdj
    (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card + 1 ≤ Fintype.card U := by
  letI := G.decAdj
  have hleW : (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card ≤ Fintype.card W := by
    calc (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card
        ≤ (Finset.univ : Finset W).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card W := Finset.card_univ
  have hUW : Fintype.card U = Fintype.card W := hmin.1.1
  by_contra hlt
  have hcard_eq : (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = Fintype.card W := by omega
  have huniv : ∀ w : W, G.adj u₀ w := by
    have hEq : Finset.univ.filter (fun w : W ↦ G.adj u₀ w) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_univ]; omega)
    intro w
    have hw : w ∈ Finset.univ.filter (fun w : W ↦ G.adj u₀ w) := hEq.symm ▸ Finset.mem_univ w
    exact (Finset.mem_filter.mp hw).2
  have hdegW3 : ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≤ 3 := by
    intro w
    rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 (huniv w)).mp (hmin.2 u₀ w) with
      ⟨T, hblk⟩
    have hNT : nbrs G T = Finset.univ := by
      ext w'
      simp only [Finset.mem_univ, iff_true, mem_nbrs]
      exact ⟨u₀, hblk.2.1, huniv w'⟩
    have hTcard : T.card + 2 = Fintype.card U := by
      have := hblk.1.2.2
      rw [hNT, Finset.card_univ, ← hUW] at this
      omega
    have h := card_blocking_tightSet_le_of_degW_ge hblk
      (le_refl (Finset.univ.filter (fun u : U ↦ G.adj u w)).card)
    omega
  have hdegU3 : ∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    intro u
    have h := hmin.1.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
    have heq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
        Finset.univ.filter (fun w : W ↦ G.adj u w) := by ext w; simp
    rw [heq] at h; simpa using h
  have hsum_eq := sum_degU_eq_sum_degW G
  have hsumW_le : ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≤
      3 * Fintype.card W := by
    calc ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card
        ≤ ∑ _w : W, 3 := Finset.sum_le_sum (fun w _ ↦ hdegW3 w)
      _ = 3 * Fintype.card W := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hsumU_ge : Fintype.card W + 3 * (Fintype.card U - 1) ≤
      ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀), hcard_eq]
    have hrest : 3 * (Finset.univ.erase u₀ : Finset U).card ≤
        ∑ u ∈ Finset.univ.erase u₀, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
      calc 3 * (Finset.univ.erase u₀ : Finset U).card
          = ∑ _u ∈ Finset.univ.erase u₀, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Finset.univ.erase u₀, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card :=
            Finset.sum_le_sum (fun u _ ↦ hdegU3 u)
    rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ] at hrest
    omega
  omega

/-- **No universal vertex in W for any brace-minimal brace with 4 ≤ |U|:**
Every vertex w ∈ W has degree at most |W| - 1 (i.e. deg(w) + 1 ≤ |W|). -/
theorem degW_le_pred_of_isBraceMinimal {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h4 : 4 ≤ Fintype.card U) (w₀ : W) :
    letI := G.decAdj
    (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card + 1 ≤ Fintype.card W := by
  have hW4 : 4 ≤ Fintype.card W := by rw [← hmin.1.1]; exact h4
  exact degU_le_pred_of_isBraceMinimal (isBraceMinimal_dual.mp hmin) hW4 w₀

/-- Helper: value of finPred on Fin k. -/
private lemma finPred_val_eq {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (finPred hk i).val = if i.val = 0 then k - 1 else i.val - 1 := by
  simp only [finPred]
  split_ifs with h0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · have h : i.val + (k - 1) = k + (i.val - 1) := by omega
    rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Every biwheel is self-dual: (biwheel k hk).dual ≅ biwheel k hk. -/
def biwheel_dual_iso (k : ℕ) (hk : 3 ≤ k) :
    BipGraph.Iso (biwheel k hk).dual (biwheel k hk) where
  eU := Equiv.optionCongr
    { toFun := fun i ↦ ⟨(k - 1 - i.val), by omega⟩
      invFun := fun i ↦ ⟨(k - 1 - i.val), by omega⟩
      left_inv := fun i ↦ by ext; simp; omega
      right_inv := fun i ↦ by ext; simp; omega }
  eW := Equiv.optionCongr
    { toFun := fun j ↦ ⟨(k - 1 - j.val), by omega⟩
      invFun := fun j ↦ ⟨(k - 1 - j.val), by omega⟩
      left_inv := fun j ↦ by ext; simp; omega
      right_inv := fun j ↦ by ext; simp; omega }
  map_adj := by
    intro w u
    cases w with
    | none =>
      cases u with
      | none => simp [BipGraph.dual, biwheel]
      | some i => simp [BipGraph.dual, biwheel]
    | some j =>
      cases u with
      | none => simp [BipGraph.dual, biwheel]
      | some i =>
        simp only [BipGraph.dual, biwheel, Equiv.optionCongr_apply, Option.map_some,
          Equiv.coe_fn_mk, Fin.ext_iff]
        rw [finPred_val_eq (by omega) ⟨k - 1 - j.val, by omega⟩,
          finPred_val_eq (by omega) i]
        dsimp only
        split_ifs <;> omega

/-- **Unconditional all-n biwheel characterization (4 ≤ |U|):**
If G is a bipartite brace with 4 ≤ |U|, u₀ ∈ U and w₀ ∈ W are non-adjacent vertices of degree
|U| - 1, and every other vertex in U and W has degree 3, then G ≅ biwheel (|U| - 1).
This generalizes iso_biwheel_four_of_unique_degFour_not_adj from |U| = 5 to all |U| ≥ 4. -/
theorem iso_biwheel_of_unique_deg_pred_not_adj {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h4 : 4 ≤ Fintype.card U)
    {u₀ : U} {w₀ : W}
    (hu₀ : letI := G.decAdj; (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = Fintype.card U - 1)
    (hw₀ : letI := G.decAdj; (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = Fintype.card U - 1)
    (hdegU : letI := G.decAdj; ∀ u : U, u ≠ u₀ → (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : letI := G.decAdj; ∀ w : W, w ≠ w₀ → (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3)
    (hnot : ¬ G.adj u₀ w₀) :
    Nonempty (BipGraph.Iso (biwheel (Fintype.card U - 1) (by omega)) G) := by
  classical
  letI := G.decAdj
  let k : ℕ := Fintype.card U - 1
  have hk3 : 3 ≤ k := by omega
  have hUW : Fintype.card U = Fintype.card W := hb.1
  let U' := {u : U // u ≠ u₀}
  let W' := {w : W // w ≠ w₀}
  have hcardU' : Fintype.card U' = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hcardW' : Fintype.card W' = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← hUW]
  have hu0_adj : ∀ w : W', G.adj u₀ w.val := by
    have hsub : Finset.univ.filter (fun w : W ↦ G.adj u₀ w) ⊆ Finset.univ.erase w₀ := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ (Finset.mem_filter.mp hw).2), Finset.mem_univ w⟩
    have hEq : Finset.univ.filter (fun w : W ↦ G.adj u₀ w) = Finset.univ.erase w₀ :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, ← hUW, hu₀])
    intro w
    have hw : w.val ∈ Finset.univ.filter (fun w : W ↦ G.adj u₀ w) :=
      hEq.symm ▸ Finset.mem_erase.mpr ⟨w.prop, Finset.mem_univ w.val⟩
    exact (Finset.mem_filter.mp hw).2
  have hw0_adj : ∀ u : U', G.adj u.val w₀ := by
    have hsub : Finset.univ.filter (fun u : U ↦ G.adj u w₀) ⊆ Finset.univ.erase u₀ := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hEq : Finset.univ.filter (fun u : U ↦ G.adj u w₀) = Finset.univ.erase u₀ :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, hw₀])
    intro u
    have hu : u.val ∈ Finset.univ.filter (fun u : U ↦ G.adj u w₀) :=
      hEq.symm ▸ Finset.mem_erase.mpr ⟨u.prop, Finset.mem_univ u.val⟩
    exact (Finset.mem_filter.mp hu).2
  have hdeg2U' : ∀ u : U', (Finset.univ.filter (fun w : W' ↦ G.adj u.val w.val)).card = 2 := by
    intro u
    let embW : W' ↪ W := Function.Embedding.subtype _
    have himg : (Finset.univ.filter (fun w : W' ↦ G.adj u.val w.val)).map embW =
        (Finset.univ.filter (fun w : W ↦ G.adj u.val w)).erase w₀ := by
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embW,
        Function.Embedding.subtype_apply, Finset.mem_erase]
      constructor
      · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩; exact ⟨hw', hadj⟩
      · rintro ⟨hne, hadj⟩; exact ⟨⟨w, hne⟩, hadj, rfl⟩
    have hmem : w₀ ∈ Finset.univ.filter (fun w : W ↦ G.adj u.val w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw0_adj u⟩
    have hc := congrArg Finset.card himg
    rw [Finset.card_map, Finset.card_erase_of_mem hmem, hdegU u.val u.prop] at hc
    exact hc
  have hdeg2W' : ∀ w : W', (Finset.univ.filter (fun u : U' ↦ G.adj u.val w.val)).card = 2 := by
    intro w
    let embU : U' ↪ U := Function.Embedding.subtype _
    have himg : (Finset.univ.filter (fun u : U' ↦ G.adj u.val w.val)).map embU =
        (Finset.univ.filter (fun u : U ↦ G.adj u w.val)).erase u₀ := by
      ext u
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embU,
        Function.Embedding.subtype_apply, Finset.mem_erase]
      constructor
      · rintro ⟨⟨u', hu'⟩, hadj, rfl⟩; exact ⟨hu', hadj⟩
      · rintro ⟨hne, hadj⟩; exact ⟨⟨u, hne⟩, hadj, rfl⟩
    have hmem : u₀ ∈ Finset.univ.filter (fun u : U ↦ G.adj u w.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu0_adj w⟩
    have hc := congrArg Finset.card himg
    rw [Finset.card_map, Finset.card_erase_of_mem hmem, hdegW w.val w.prop] at hc
    exact hc
  have hexOtherW : ∀ (u : U') (w : W'), G.adj u.val w.val → ∃ w' : W', w' ≠ w ∧ G.adj u.val w'.val := by
    intro u w hadj
    have hc : ((Finset.univ.filter (fun x : W' ↦ G.adj u.val x.val)).erase w).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩), hdeg2U' u]
    have hpos : 0 < ((Finset.univ.filter (fun x : W' ↦ G.adj u.val x.val)).erase w).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨w', hw'⟩
    rcases Finset.mem_erase.mp hw' with ⟨hne, hmem⟩
    exact ⟨w', hne, (Finset.mem_filter.mp hmem).2⟩
  have hexOtherU : ∀ (w : W') (u : U'), G.adj u.val w.val → ∃ u' : U', u' ≠ u ∧ G.adj u'.val w.val := by
    intro w u hadj
    have hc : ((Finset.univ.filter (fun x : U' ↦ G.adj x.val w.val)).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩), hdeg2W' w]
    have hpos : 0 < ((Finset.univ.filter (fun x : U' ↦ G.adj x.val w.val)).erase u).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨u', hu'⟩
    rcases Finset.mem_erase.mp hu' with ⟨hne, hmem⟩
    exact ⟨u', hne, (Finset.mem_filter.mp hmem).2⟩
  have huniqW : ∀ (u : U') (w₁ w₂ w₃ : W'), w₁ ≠ w₂ → G.adj u.val w₁.val → G.adj u.val w₂.val →
      G.adj u.val w₃.val → w₃ = w₁ ∨ w₃ = w₂ := by
    intro u w₁ w₂ w₃ hne h1 h2 h3
    have hsub : ({w₁, w₂} : Finset W') ⊆ Finset.univ.filter (fun x : W' ↦ G.adj u.val x.val) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hdeg2U' u])
    have hw3 : w₃ ∈ ({w₁, w₂} : Finset W') :=
      hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
    simpa using hw3
  have huniqU : ∀ (w : W') (u₁ u₂ u₃ : U'), u₁ ≠ u₂ → G.adj u₁.val w.val → G.adj u₂.val w.val →
      G.adj u₃.val w.val → u₃ = u₁ ∨ u₃ = u₂ := by
    intro w u₁ u₂ u₃ hne h1 h2 h3
    have hsub : ({u₁, u₂} : Finset U') ⊆ Finset.univ.filter (fun x : U' ↦ G.adj x.val w.val) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hdeg2W' w])
    have hu3 : u₃ ∈ ({u₁, u₂} : Finset U') :=
      hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
    simpa using hu3
  have hU'ne : Nonempty U' := Fintype.card_pos_iff.mp (by omega)
  let a₀ : U' := Classical.arbitrary U'
  have hb₀ex : ∃ b : W', G.adj a₀.val b.val := by
    have hpos : 0 < (Finset.univ.filter (fun w : W' ↦ G.adj a₀.val w.val)).card := by
      rw [hdeg2U' a₀]; omega
    rcases Finset.card_pos.mp hpos with ⟨b, hb'⟩
    exact ⟨b, (Finset.mem_filter.mp hb').2⟩
  let b₀ : W' := Classical.choose hb₀ex
  have hab₀ : G.adj a₀.val b₀.val := Classical.choose_spec hb₀ex
  let nextStep : {p : U' × W' // G.adj p.1.val p.2.val} → {p : U' × W' // G.adj p.1.val p.2.val} :=
    fun ⟨⟨u, w⟩, hadj⟩ ↦
      let u' := Classical.choose (hexOtherU w u hadj)
      let hu' := Classical.choose_spec (hexOtherU w u hadj)
      let w' := Classical.choose (hexOtherW u' w hu'.2)
      let hw' := Classical.choose_spec (hexOtherW u' w hu'.2)
      ⟨⟨u', w'⟩, hw'.2⟩
  let walk : ℕ → {p : U' × W' // G.adj p.1.val p.2.val} :=
    fun n ↦ Nat.iterate nextStep n ⟨⟨a₀, b₀⟩, hab₀⟩
  let fU : ℕ → U' := fun n ↦ (walk n).val.1
  let fW : ℕ → W' := fun n ↦ (walk n).val.2
  have hwalk_adj : ∀ n, G.adj (fU n).val (fW n).val := fun n ↦ (walk n).prop
  have hwalk_step : ∀ n, fU (n + 1) ≠ fU n ∧ G.adj (fU (n + 1)).val (fW n).val ∧
      fW (n + 1) ≠ fW n := by
    intro n
    have hEq : walk (n + 1) = nextStep (walk n) := Function.iterate_succ_apply' nextStep n _
    rcases hwn : walk n with ⟨⟨u, w⟩, hadj⟩
    have hfU : fU n = u := by simp [fU, hwn]
    have hfW : fW n = w := by simp [fW, hwn]
    have hfU1 : fU (n + 1) = Classical.choose (hexOtherU w u hadj) := by
      simp [fU, hEq, hwn, nextStep]
    have hu' := Classical.choose_spec (hexOtherU w u hadj)
    have hfW1 : fW (n + 1) =
        Classical.choose (hexOtherW (Classical.choose (hexOtherU w u hadj)) w hu'.2) := by
      simp [fW, hEq, hwn, nextStep]
    have hw' := Classical.choose_spec (hexOtherW (Classical.choose (hexOtherU w u hadj)) w hu'.2)
    rw [hfU, hfW, hfU1, hfW1]
    exact ⟨hu'.1, hu'.2, hw'.1⟩
  have hno_short : ∀ d, 1 ≤ d → d < k → ∀ i, fU i ≠ fU (i + d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd1 hdk i heq
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd_eq : d = 1 := by omega
        subst hd_eq
        exact (hwalk_step i).1 heq.symm
      have hfW_ne : fW (i + d - 1) ≠ fW i := by
        intro hweq
        by_cases hd_eq2 : d = 2
        · subst hd_eq2
          have : i + 2 - 1 = i + 1 := by omega
          rw [this] at hweq
          exact (hwalk_step i).2.2 hweq
        · have hstep_last := hwalk_step (i + d - 1)
          have hidx : i + d - 1 + 1 = i + d := by omega
          rw [hidx] at hstep_last
          have hstep_i := hwalk_step i
          have h_or := huniqU (fW i) (fU i) (fU (i + 1)) (fU (i + d - 1))
            hstep_i.1.symm (hwalk_adj i) hstep_i.2.1 (by rw [← hweq]; exact hwalk_adj (i + d - 1))
          rcases h_or with h1 | h2
          · exact hstep_last.1 (heq.symm.trans h1.symm)
          · have hsub : i + d - 1 = (i + 1) + (d - 2) := by omega
            rw [hsub] at h2
            exact ih (d - 2) (by omega) (by omega) (by omega) (i + 1) h2.symm
      let S : Finset U := (Finset.Ico i (i + d)).image (fun t ↦ (fU t).val)
      let B : Finset W := (Finset.Ico i (i + d)).image (fun t ↦ (fW t).val)
      have hinj_S : Set.InjOn (fun t ↦ (fU t).val) (Finset.Ico i (i + d) : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ htv
        have ht₁' := Finset.mem_Ico.mp ht₁
        have ht₂' := Finset.mem_Ico.mp ht₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd' : t₂ = t₁ + (t₂ - t₁) := by omega
          exact ih (t₂ - t₁) (by omega) (by omega) (by omega) t₁ (Subtype.ext (hd' ▸ htv))
        · have hd' : t₁ = t₂ + (t₁ - t₂) := by omega
          exact ih (t₁ - t₂) (by omega) (by omega) (by omega) t₂ (Subtype.ext (hd' ▸ htv.symm))
      have hScard : S.card = d := by
        rw [Finset.card_image_of_injOn hinj_S, Nat.card_Ico]; omega
      have hBcard : B.card ≤ d := by
        calc B.card ≤ (Finset.Ico i (i + d)).card := Finset.card_image_le
          _ = d := by rw [Nat.card_Ico]; omega
      have hNsub : nbrs G S ⊆ insert w₀ B := by
        intro w hw
        rcases mem_nbrs.mp hw with ⟨u, huS, huw⟩
        by_cases hww0 : w = w₀
        · exact hww0 ▸ Finset.mem_insert_self w₀ B
        · refine Finset.mem_insert_of_mem ?_
          rcases Finset.mem_image.mp huS with ⟨t, ht, rfl⟩
          have ht' := Finset.mem_Ico.mp ht
          by_cases hti : t = i
          · rw [hti] at huw
            have hstep_last := hwalk_step (i + d - 1)
            have hidx : i + d - 1 + 1 = i + d := by omega
            rw [hidx] at hstep_last
            have h_or := huniqW (fU i) (fW i) (fW (i + d - 1)) ⟨w, hww0⟩
              hfW_ne.symm (hwalk_adj i) (by rw [heq]; exact hstep_last.2.1) huw
            rcases h_or with h1 | h2
            · exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨le_refl i, by omega⟩,
                (congrArg Subtype.val h1).symm⟩
            · exact Finset.mem_image.mpr ⟨i + d - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                (congrArg Subtype.val h2).symm⟩
          · have hstep_prev := hwalk_step (t - 1)
            have hidx : t - 1 + 1 = t := by omega
            rw [hidx] at hstep_prev
            have h_or := huniqW (fU t) (fW (t - 1)) (fW t) ⟨w, hww0⟩
              hstep_prev.2.2.symm hstep_prev.2.1 (hwalk_adj t) huw
            rcases h_or with h1 | h2
            · exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                (congrArg Subtype.val h1).symm⟩
            · exact Finset.mem_image.mpr ⟨t, ht, (congrArg Subtype.val h2).symm⟩
      have hNle : (nbrs G S).card ≤ d + 1 := by
        calc (nbrs G S).card ≤ (insert w₀ B).card := Finset.card_le_card hNsub
          _ ≤ B.card + 1 := Finset.card_insert_le w₀ B
          _ ≤ d + 1 := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hSle : S.card + 2 ≤ Fintype.card U := by omega
      have hNge : S.card + 2 ≤ (nbrs G S).card := by simpa [nbrs] using hb.2 S hSne hSle
      omega
  have hfU_inj : Function.Injective (fun i : Fin k ↦ fU i.val) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hsub : j.val = i.val + (j.val - i.val) := by omega
      exact hno_short (j.val - i.val) (by omega) (by omega) i.val (hsub ▸ hij)
    · have hsub : i.val = j.val + (i.val - j.val) := by omega
      exact hno_short (i.val - j.val) (by omega) (by omega) j.val (hsub ▸ hij.symm)
  have hfU_bij : Function.Bijective (fun i : Fin k ↦ fU i.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfU_inj, by rw [Fintype.card_fin, hcardU']⟩
  rcases hfU_bij.2 (fU k) with ⟨i₀, hi₀⟩
  have hi₀_zero : i₀.val = 0 := by
    by_contra hne0
    have hsub : k = i₀.val + (k - i₀.val) := by omega
    exact hno_short (k - i₀.val) (by omega) (by omega) i₀.val (hsub ▸ hi₀)
  have hfUk : fU k = fU 0 := by
    calc fU k = fU i₀.val := hi₀.symm
      _ = fU 0 := by rw [hi₀_zero]
  have hfW_inj : Function.Injective (fun j : Fin k ↦ fW j.val) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    have hstepA := hwalk_step a.val
    have hstepB := hwalk_step b.val
    have h_or := huniqU (fW a.val) (fU a.val) (fU (a.val + 1)) (fU b.val)
      hstepA.1.symm (hwalk_adj a.val) hstepA.2.1 (by rw [hab]; exact hwalk_adj b.val)
    have h_or2 := huniqU (fW a.val) (fU a.val) (fU (a.val + 1)) (fU (b.val + 1))
      hstepA.1.symm (hwalk_adj a.val) hstepA.2.1 (by rw [hab]; exact hstepB.2.1)
    have hfU_succ_mod : ∀ m : Fin k, fU (m.val + 1) = fU ((m.val + 1) % k) := by
      intro m
      by_cases hm : m.val + 1 < k
      · rw [Nat.mod_eq_of_lt hm]
      · have hmk : m.val + 1 = k := by omega
        rw [hmk, Nat.mod_self, hfUk]
    rw [hfU_succ_mod a] at h_or h_or2
    rw [hfU_succ_mod b] at h_or2
    have ha_mod : (a.val + 1) % k < k := Nat.mod_lt _ (by omega)
    have hb_mod : (b.val + 1) % k < k := Nat.mod_lt _ (by omega)
    have h1 : b.val = a.val ∨ b.val = (a.val + 1) % k := by
      rcases h_or with h | h
      · exact Or.inl (congrArg Fin.val (hfU_inj h))
      · exact Or.inr (congrArg Fin.val (hfU_inj (a₂ := ⟨(a.val + 1) % k, ha_mod⟩) h))
    have h2 : (b.val + 1) % k = a.val ∨ (b.val + 1) % k = (a.val + 1) % k := by
      rcases h_or2 with h | h
      · exact Or.inl (congrArg Fin.val (hfU_inj (a₁ := ⟨(b.val + 1) % k, hb_mod⟩) h))
      · exact Or.inr (congrArg Fin.val
          (hfU_inj (a₁ := ⟨(b.val + 1) % k, hb_mod⟩) (a₂ := ⟨(a.val + 1) % k, ha_mod⟩) h))
    have hne_val : a.val ≠ b.val := Fin.val_ne_of_ne hne
    rcases h1 with hba | hba
    · exact hne_val hba.symm
    · rcases h2 with h2' | h2'
      · have hstep1 : (a.val + 2) % k = a.val := by
          have : (b.val + 1) % k = ((a.val + 1) % k + 1) % k := by rw [hba]
          rw [this, Nat.mod_add_mod] at h2'
          simpa [Nat.add_assoc] using h2'
        by_cases ha2 : a.val + 2 < k
        · rw [Nat.mod_eq_of_lt ha2] at hstep1; omega
        · have : a.val + 2 = k + (a.val + 2 - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hstep1
          omega
      · rw [← hba] at h2'
        by_cases hb1 : b.val + 1 < k
        · rw [Nat.mod_eq_of_lt hb1] at h2'; omega
        · have hbk : b.val + 1 = k := by omega
          rw [hbk, Nat.mod_self] at h2'; omega
  have hfW_bij : Function.Bijective (fun j : Fin k ↦ fW j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfW_inj, by rw [Fintype.card_fin, hcardW']⟩
  let eU' : Fin k ≃ U' := Equiv.ofBijective (fun i : Fin k ↦ fU i.val) hfU_bij
  let eW' : Fin k ≃ W' := Equiv.ofBijective (fun j : Fin k ↦ fW j.val) hfW_bij
  let eU : Option (Fin k) ≃ U :=
    { toFun := fun x ↦ match x with | none => u₀ | some i => (eU' i).val
      invFun := fun u ↦ if h : u = u₀ then none else some (eU'.symm ⟨u, h⟩)
      left_inv := fun x ↦ by
        cases x with
        | none => simp
        | some i => simp [(eU' i).prop]
      right_inv := fun u ↦ by
        by_cases h : u = u₀
        · simp [h]
        · simp [h] }
  let eW : Option (Fin k) ≃ W :=
    { toFun := fun y ↦ match y with | none => w₀ | some j => (eW' j).val
      invFun := fun w ↦ if h : w = w₀ then none else some (eW'.symm ⟨w, h⟩)
      left_inv := fun y ↦ by
        cases y with
        | none => simp
        | some j => simp [(eW' j).prop]
      right_inv := fun w ↦ by
        by_cases h : w = w₀
        · simp [h]
        · simp [h] }
  refine ⟨⟨eU, eW, ?_⟩⟩
  intro x y
  cases x with
  | none =>
    cases y with
    | none => simp [biwheel, eU, eW, hnot]
    | some j => simp [biwheel, eU, eW, hu0_adj]
  | some i =>
    cases y with
    | none => simp [biwheel, eU, eW, hw0_adj]
    | some j =>
      simp only [biwheel, eU, eW, eU', eW', Equiv.coe_fn_mk, Equiv.ofBijective_apply]
      have hpred_adj : G.adj (fU i.val).val (fW (finPred (by omega) i).val).val := by
        rw [finPred_val_eq (by omega) i]
        split_ifs with hi0
        · rw [hi0, ← hfUk]
          have hst := hwalk_step (k - 1)
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1] at hst
          exact hst.2.1
        · have hst := hwalk_step (i.val - 1)
          have hi1 : i.val - 1 + 1 = i.val := by omega
          rw [hi1] at hst
          exact hst.2.1
      have hpred_ne : finPred (by omega) i ≠ i := by
        intro heq
        have hval := congrArg Fin.val heq
        rw [finPred_val_eq (by omega) i] at hval
        split_ifs at hval <;> omega
      constructor
      · intro hadj
        have h_or := huniqW (fU i.val) (fW i.val) (fW (finPred (by omega) i).val) (fW j.val)
          (fun h ↦ hpred_ne (hfW_inj h).symm) (hwalk_adj i.val) hpred_adj hadj
        rcases h_or with h1 | h2
        · exact Or.inl (hfW_inj h1)
        · exact Or.inr (hfW_inj h2)
      · rintro (hji | hjp)
        · rw [hji]; exact hwalk_adj i.val
        · rw [hjp]; exact hpred_adj

/-- Internal U-side helper for the degree-(|U|-1) dichotomy: in any brace-minimal brace G with
5 ≤ |U| and a vertex u₀ ∈ U of degree |U| - 1, either G ≅ biwheel (|U| - 1) or there exists
a degree-3 vertex w ∈ W adjacent to u₀ with no small tight set separating u₀ from its other
two neighbors. -/
private theorem degU_pred_dichotomy_aux {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : 5 ≤ Fintype.card U)
    {u₀ : U} (hu₀ : letI := G.decAdj;
      (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = Fintype.card U - 1) :
    Nonempty (BipGraph.Iso (biwheel (Fintype.card U - 1) (by omega)) G) ∨
    ∃ (w : W) (u₁ u₂ : U), HasDegThreeW G w u₀ u₁ u₂ ∧
      ¬ ∃ S : Finset U, IsTightSet G S ∧ u₀ ∈ S ∧ u₁ ∉ S ∧ u₂ ∉ S ∧
        S.card + 3 ≤ Fintype.card U := by
  letI := G.decAdj
  have hUW : Fintype.card U = Fintype.card W := hmin.1.1
  have hcompl_card : (Finset.univ \ Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)))
    rw [Finset.card_univ, ← hUW, hu₀] at h
    omega
  rcases Finset.card_eq_one.mp hcompl_card with ⟨w_miss, hw_miss_eq⟩
  have hu0_not_miss : ¬ G.adj u₀ w_miss := by
    have hmem : w_miss ∈ Finset.univ \ Finset.univ.filter (fun w : W ↦ G.adj u₀ w) :=
      hw_miss_eq ▸ Finset.mem_singleton_self w_miss
    exact fun hadj ↦ (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
  have hu0_adj_of_ne : ∀ w : W, w ≠ w_miss → G.adj u₀ w := by
    intro w hne
    by_contra hnot
    have hmem : w ∈ Finset.univ \ Finset.univ.filter (fun w : W ↦ G.adj u₀ w) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h ↦ hnot (Finset.mem_filter.mp h).2⟩
    rw [hw_miss_eq] at hmem
    exact hne (Finset.mem_singleton.mp hmem)
  have htight_u0 : ∀ S : Finset U, IsTightSet G S → u₀ ∈ S →
      Fintype.card U - 3 ≤ S.card ∧
      (S.card + 3 ≤ Fintype.card U →
        S ⊆ Finset.univ.filter (fun u : U ↦ ¬ G.adj u w_miss) ∧
        S.card + 3 = Fintype.card U) := by
    intro S hS hu0S
    have hsub : Finset.univ.erase w_miss ⊆ nbrs G S := by
      intro w hw
      exact mem_nbrs.mpr ⟨u₀, hu0S, hu0_adj_of_ne w (Finset.mem_erase.mp hw).1⟩
    have hge := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ w_miss), Finset.card_univ, ← hUW, hS.2.2] at hge
    refine ⟨by omega, fun hS3 ↦ ?_⟩
    have hSeq : S.card + 3 = Fintype.card U := by omega
    have hNcard : (nbrs G S).card = (Finset.univ.erase w_miss : Finset W).card := by
      rw [hS.2.2, Finset.card_erase_of_mem (Finset.mem_univ w_miss), Finset.card_univ, ← hUW]; omega
    have hNeq : nbrs G S = Finset.univ.erase w_miss :=
      (Finset.eq_of_subset_of_card_le hsub hNcard.le).symm
    refine ⟨fun u huS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun hadj ↦ ?_⟩, hSeq⟩
    have hmem : w_miss ∈ nbrs G S := mem_nbrs.mpr ⟨u, huS, hadj⟩
    rw [hNeq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hdegU3_ge : ∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    intro u
    have h := hmin.1.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
    have heq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
        Finset.univ.filter (fun w : W ↦ G.adj u w) := by ext w; simp
    rw [heq] at h; simpa using h
  have hdegW3_ge : ∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
    intro w
    have h := (isBrace_dual hmin.1).2 {w} (Finset.singleton_nonempty w) (by simp; omega)
    have heq : (Finset.univ.filter (fun u : U ↦ ∃ y ∈ ({w} : Finset W), G.dual.adj y u)) =
        Finset.univ.filter (fun u : U ↦ G.adj u w) := by ext u; simp [BipGraph.dual]
    rw [heq] at h; simpa using h
  by_cases hmiss4 : 4 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card
  · have hdegW_other : ∀ w : W, w ≠ w_miss →
        (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3 := by
      intro w hne
      have hadj : G.adj u₀ w := hu0_adj_of_ne w hne
      rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 hadj).mp (hmin.2 u₀ w) with
        ⟨T, hblk⟩
      have hTge := (htight_u0 T hblk.1 hblk.2.1).1
      have hTnot3 : ¬ (T.card + 3 ≤ Fintype.card U) := by
        intro hT3
        have ⟨hTsub, hTeq⟩ := (htight_u0 T hblk.1 hblk.2.1).2 hT3
        have hle := Finset.card_le_card hTsub
        have hcomp : (Finset.univ.filter (fun u : U ↦ ¬ G.adj u w_miss)).card +
            (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card = Fintype.card U := by
          rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
        omega
      have hT2 : T.card + 2 = Fintype.card U := by
        have := hblk.1.2.1; omega
      have hbd := card_blocking_tightSet_le_of_degW_ge hblk
        (le_refl (Finset.univ.filter (fun u : U ↦ G.adj u w)).card)
      have hge3 := hdegW3_ge w
      omega
    have hmiss_le : (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card + 1 ≤ Fintype.card U := by
      have := degW_le_pred_of_isBraceMinimal hmin (by omega) w_miss
      omega
    have hsum_eq := sum_degU_eq_sum_degW G
    have hsumW : ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card =
        (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card + 3 * (Fintype.card U - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w_miss)]
      have hrest : ∑ w ∈ Finset.univ.erase w_miss,
          (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3 * (Fintype.card U - 1) := by
        calc ∑ w ∈ Finset.univ.erase w_miss, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card
            = ∑ _w ∈ Finset.univ.erase w_miss, 3 :=
              Finset.sum_congr rfl (fun w hw ↦ hdegW_other w (Finset.mem_erase.mp hw).1)
          _ = 3 * (Fintype.card U - 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w_miss),
                Finset.card_univ, ← hUW, smul_eq_mul, mul_comm]
      omega
    have hsumU_ge : (Fintype.card U - 1) + 3 * (Fintype.card U - 1) ≤
        ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀), hu₀]
      have hrest : 3 * (Fintype.card U - 1) ≤
          ∑ u ∈ Finset.univ.erase u₀, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
        calc 3 * (Fintype.card U - 1)
            = ∑ _u ∈ Finset.univ.erase u₀, 3 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀),
                Finset.card_univ, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ Finset.univ.erase u₀, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card :=
              Finset.sum_le_sum (fun u _ ↦ hdegU3_ge u)
      omega
    have hmiss_eq : (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card = Fintype.card U - 1 := by
      omega
    have hdegU_other : ∀ u : U, u ≠ u₀ →
        (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3 := by
      intro u hne
      by_contra hne3
      have hge4 : 4 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
        have := hdegU3_ge u; omega
      have hstrict : (Fintype.card U - 1) + 3 * (Fintype.card U - 1) + 1 ≤
          ∑ x : U, (Finset.univ.filter (fun w : W ↦ G.adj x w)).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀), hu₀]
        have hu_mem : u ∈ Finset.univ.erase u₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩
        rw [← Finset.add_sum_erase _ _ hu_mem]
        have hrest : 3 * ((Finset.univ.erase u₀).erase u).card ≤
            ∑ x ∈ (Finset.univ.erase u₀).erase u, (Finset.univ.filter (fun w : W ↦ G.adj x w)).card := by
          calc 3 * ((Finset.univ.erase u₀).erase u).card
              = ∑ _x ∈ (Finset.univ.erase u₀).erase u, 3 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x ∈ (Finset.univ.erase u₀).erase u,
                  (Finset.univ.filter (fun w : W ↦ G.adj x w)).card :=
                Finset.sum_le_sum (fun x _ ↦ hdegU3_ge x)
        rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem (Finset.mem_univ u₀),
          Finset.card_univ] at hrest
        omega
      omega
    exact Or.inl (iso_biwheel_of_unique_deg_pred_not_adj hmin.1 (by omega)
      hu₀ hmiss_eq hdegU_other hdegW_other hu0_not_miss)
  · have hmiss3 : (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card = 3 := by
      have := hdegW3_ge w_miss; omega
    let S₀ : Finset U := Finset.univ.filter (fun u : U ↦ ¬ G.adj u w_miss)
    have hS₀card : S₀.card = Fintype.card U - 3 := by
      have hcomp : S₀.card + (Finset.univ.filter (fun u : U ↦ G.adj u w_miss)).card =
          Fintype.card U := by
        rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
      omega
    have hu0_in_S₀ : u₀ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu0_not_miss⟩
    have hS₀_erase_pos : 0 < (S₀.erase u₀).card := by
      rw [Finset.card_erase_of_mem hu0_in_S₀, hS₀card]; omega
    rcases Finset.card_pos.mp hS₀_erase_pos with ⟨u₁, hu₁_er⟩
    rcases Finset.mem_erase.mp hu₁_er with ⟨hu₁_ne, hu₁_S₀⟩
    have hu₁_not_miss : ¬ G.adj u₁ w_miss := (Finset.mem_filter.mp hu₁_S₀).2
    rcases Finset.card_pos.mp (by have := hdegU3_ge u₁; omega :
        0 < (Finset.univ.filter (fun w : W ↦ G.adj u₁ w)).card) with ⟨w, hw_mem⟩
    have hadj_u1_w : G.adj u₁ w := (Finset.mem_filter.mp hw_mem).2
    have hw_ne_miss : w ≠ w_miss := fun heq ↦ hu₁_not_miss (heq ▸ hadj_u1_w)
    have hadj_u0_w : G.adj u₀ w := hu0_adj_of_ne w hw_ne_miss
    rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 hadj_u0_w).mp (hmin.2 u₀ w) with
      ⟨T, hblk⟩
    have hTnot3 : ¬ (T.card + 3 ≤ Fintype.card U) := by
      intro hT3
      have ⟨hTsub, hTeq⟩ := (htight_u0 T hblk.1 hblk.2.1).2 hT3
      have hTeqS₀ : T = S₀ := Finset.eq_of_subset_of_card_le hTsub (by rw [hS₀card]; omega)
      exact hblk.2.2 u₁ (hTeqS₀.symm ▸ hu₁_S₀) hu₁_ne hadj_u1_w
    have hT2 : T.card + 2 = Fintype.card U := by
      have := hblk.1.2.1; have := (htight_u0 T hblk.1 hblk.2.1).1; omega
    have hw_deg3 : (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3 := by
      have hbd := card_blocking_tightSet_le_of_degW_ge hblk
        (le_refl (Finset.univ.filter (fun u : U ↦ G.adj u w)).card)
      have hge3 := hdegW3_ge w
      omega
    let NW : Finset U := Finset.univ.filter (fun u : U ↦ G.adj u w)
    have hu0_NW : u₀ ∈ NW := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hadj_u0_w⟩
    have hu1_NW : u₁ ∈ NW := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hadj_u1_w⟩
    have hNW_rem : ((NW.erase u₀).erase u₁).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₁_ne, hu1_NW⟩),
        Finset.card_erase_of_mem hu0_NW, hw_deg3]
    rcases Finset.card_eq_one.mp hNW_rem with ⟨u₂, hu₂_eq⟩
    have hu₂_mem : u₂ ∈ (NW.erase u₀).erase u₁ := hu₂_eq ▸ Finset.mem_singleton_self u₂
    have hu₂_ne1 : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_mem).1
    have hu₂_ne0 : u₂ ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₂_mem).2).1
    have hadj_u2_w : G.adj u₂ w :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu₂_mem).2).2).2
    have hdegW : HasDegThreeW G w u₀ u₁ u₂ := by
      refine ⟨hu₁_ne.symm, hu₂_ne0.symm, hu₂_ne1.symm, fun u ↦ ?_⟩
      constructor
      · intro hadj
        by_cases h0 : u = u₀
        · exact Or.inl h0
        · by_cases h1 : u = u₁
          · exact Or.inr (Or.inl h1)
          · have hmem : u ∈ (NW.erase u₀).erase u₁ :=
              Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0,
                Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩⟩⟩
            rw [hu₂_eq] at hmem
            exact Or.inr (Or.inr (Finset.mem_singleton.mp hmem))
      · rintro (rfl | rfl | rfl)
        · exact hadj_u0_w
        · exact hadj_u1_w
        · exact hadj_u2_w
    refine Or.inr ⟨w, u₁, u₂, hdegW, ?_⟩
    rintro ⟨S, hS, hu0S, hu1not, _, hS3⟩
    have ⟨hSsub, hSeq⟩ := (htight_u0 S hS hu0S).2 hS3
    have hSeqS₀ : S = S₀ := Finset.eq_of_subset_of_card_le hSsub (by rw [hS₀card]; omega)
    exact hu1not (hSeqS₀.symm ▸ hu₁_S₀)

/-- **Unconditional all-n dichotomy when U has a vertex of degree |U| - 1 (5 ≤ |U|):**
Every brace-minimal bipartite brace G with 5 ≤ |U| having a vertex u₀ ∈ U of degree |U| - 1
is either a McCuaig primitive brace (specifically biwheel (|U| - 1)) or has a thin edge. -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_exists_degU_pred {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : 5 ≤ Fintype.card U)
    (hex : letI := G.decAdj;
      ∃ u₀ : U, (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = Fintype.card U - 1) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  rcases hex with ⟨u₀, hu₀⟩
  rcases degU_pred_dichotomy_aux hmin h5 hu₀ with hiso | ⟨w, u₁, u₂, hdeg, hno⟩
  · exact Or.inl (Or.inr (Or.inr ⟨Fintype.card U - 1, by omega, hiso⟩))
  · exact Or.inr ⟨u₀, w, isThinEdge_of_hasDegThreeW_of_no_small_tight hmin.1 hdeg hno⟩

/-- **Unconditional all-n dichotomy when W has a vertex of degree |W| - 1 (5 ≤ |U|):**
Every brace-minimal bipartite brace G with 5 ≤ |U| having a vertex w₀ ∈ W of degree |W| - 1
is either a McCuaig primitive brace (specifically biwheel (|U| - 1)) or has a thin edge. -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_exists_degW_pred {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : 5 ≤ Fintype.card U)
    (hex : letI := G.decAdj;
      ∃ w₀ : W, (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = Fintype.card W - 1) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  have hW5 : 5 ≤ Fintype.card W := by rw [← hmin.1.1]; exact h5
  rcases hex with ⟨w₀, hw₀⟩
  rcases degU_pred_dichotomy_aux (isBraceMinimal_dual.mp hmin) hW5 hw₀ with
    ⟨⟨hiso⟩⟩ | ⟨u, w₁, w₂, hdeg, hno⟩
  · let hisoG : BipGraph.Iso (biwheel (Fintype.card W - 1) (by omega)) G :=
      { eU := (biwheel_dual_iso _ (by omega)).eU.symm.trans hiso.eW
        eW := (biwheel_dual_iso _ (by omega)).eW.symm.trans hiso.eU
        map_adj := fun a b ↦ by
          have h1 := (biwheel_dual_iso (Fintype.card W - 1) (by omega)).map_adj
            ((biwheel_dual_iso _ (by omega)).eU.symm a)
            ((biwheel_dual_iso _ (by omega)).eW.symm b)
          simp only [Equiv.apply_symm_apply] at h1
          have h2 := hiso.map_adj
            ((biwheel_dual_iso _ (by omega)).eW.symm b)
            ((biwheel_dual_iso _ (by omega)).eU.symm a)
          exact h2.trans h1.symm }
    exact Or.inl (Or.inr (Or.inr ⟨Fintype.card W - 1, by omega, ⟨hisoG⟩⟩))
  · exact Or.inr ⟨u, w₀, isThinEdge_of_hasDegThreeU_of_no_small_tight hmin.1 hdeg hno⟩

/-- **Combined unconditional all-n dichotomy for brace-minimal braces with max degree ≥ |U| - 1:**
If any vertex in U or W has degree ≥ |U| - 1 (with 5 ≤ |U|), then G is either a McCuaig
primitive brace (specifically biwheel (|U| - 1)) or has a thin edge. -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_pred {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : 5 ≤ Fintype.card U)
    (hex : letI := G.decAdj;
      (∃ u₀ : U, Fintype.card U - 1 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card) ∨
      (∃ w₀ : W, Fintype.card W - 1 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card)) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  letI := G.decAdj
  rcases hex with ⟨u₀, hu₀⟩ | ⟨w₀, hw₀⟩
  · have hle := degU_le_pred_of_isBraceMinimal hmin (by omega) u₀
    exact mcCuaigMinimalThinEdgeDichotomy_of_exists_degU_pred hmin h5 ⟨u₀, by omega⟩
  · have hle := degW_le_pred_of_isBraceMinimal hmin (by omega) w₀
    exact mcCuaigMinimalThinEdgeDichotomy_of_exists_degW_pred hmin h5 ⟨w₀, by omega⟩


/-- **Reduction of McCuaigMinimalThinEdgeDichotomy at |U| = 6 to {3, 4}-degree graphs:**
Every brace-minimal bipartite brace G with |U| = 6 either satisfies McCuaig's thin-edge dichotomy
(biwheel 5 or a thin edge) or has every vertex in U and W of degree 3 or 4, with at least one
vertex of degree 3. -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_card_six_or_deg_three_four {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h6 : Fintype.card U = 6) :
    letI := G.decAdj
    (IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀) ∨
    ((∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3 ∨
               (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 4) ∧
     (∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3 ∨
               (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 4) ∧
     ((∃ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3) ∨
      (∃ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3))) := by
  letI := G.decAdj
  have hW6 : Fintype.card W = 6 := by rw [← hmin.1.1, h6]
  by_cases hex :
      (∃ u₀ : U, Fintype.card U - 1 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card) ∨
      (∃ w₀ : W, Fintype.card W - 1 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card)
  · exact Or.inl (mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_pred hmin (by omega) hex)
  · push Not at hex
    refine Or.inr ⟨?_, ?_, exists_degThree_of_isBraceMinimal hmin (by omega)⟩
    · intro u
      have hge3 : 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
        have h := hmin.1.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
        have heq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
            Finset.univ.filter (fun w : W ↦ G.adj u w) := by ext w; simp
        rw [heq] at h; simpa using h
      have hlt5 := hex.1 u
      omega
    · intro w
      have hge3 : 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
        have h := (isBrace_dual hmin.1).2 {w} (Finset.singleton_nonempty w) (by simp; omega)
        have heq : (Finset.univ.filter (fun u : U ↦ ∃ y ∈ ({w} : Finset W), G.dual.adj y u)) =
            Finset.univ.filter (fun u : U ↦ G.adj u w) := by ext u; simp [BipGraph.dual]
        rw [heq] at h; simpa using h
      have hlt5 := hex.2 w
      omega



/-! ### 17. D3-8: Complete McCuaigThinEdgeDichotomy at |U| = 6 -/

/-- Helper for the degree-4 case at |U| = 6:
In a brace-minimal bipartite brace G with |U| = 6, if u₀ ∈ U has degree 4, then there exists a
neighbor w₀ ∈ W of u₀ having degree 3 (with neighbors u₀, u₁, u₂) such that no tight set S ⊆ U
with |S| + 3 ≤ |U| contains u₀ and avoids u₁, u₂. -/
private lemma exists_degThreeW_no_small_tight_of_degU_four {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h6 : Fintype.card U = 6) {u₀ : U}
    (hu0 : letI := G.decAdj; (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 4) :
    ∃ (w₀ : W) (u₁ u₂ : U), HasDegThreeW G w₀ u₀ u₁ u₂ ∧
      ¬ ∃ S : Finset U, IsTightSet G S ∧ u₀ ∈ S ∧ u₁ ∉ S ∧ u₂ ∉ S ∧
        S.card + 3 ≤ Fintype.card U := by
  let _ := G.decAdj
  have hW6 : Fintype.card W = 6 := by rw [← hmin.1.1, h6]
  let Nu0 : Finset W := Finset.univ.filter (fun w : W ↦ G.adj u₀ w)
  have hNu0_card : Nu0.card = 4 := hu0
  have hdegU_ge3 : ∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    intro u
    have h := hmin.1.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
    have heq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
        Finset.univ.filter (fun w : W ↦ G.adj u w) := by ext w; simp
    rw [heq] at h; simpa using h
  have hdegW_ge3 : ∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
    intro w
    have h := (isBrace_dual hmin.1).2 {w} (Finset.singleton_nonempty w) (by simp; omega)
    have heq : (Finset.univ.filter (fun u : U ↦ ∃ y ∈ ({w} : Finset W), G.dual.adj y u)) =
        Finset.univ.filter (fun u : U ↦ G.adj u w) := by ext u; simp [BipGraph.dual]
    rw [heq] at h; simpa using h
  -- Tag A(w): ∃ x ≠ u₀ with N(x) = Nu0.erase w
  let TagA : W → Prop := fun w ↦
    ∃ x : U, x ≠ u₀ ∧ Finset.univ.filter (fun w' : W ↦ G.adj x w') = Nu0.erase w
  -- Tag B(w): ∃ w' ∉ Nu0 with degW(w') = 3 and N(w) \ {u₀} ⊆ N(w')
  let TagB : W → Prop := fun w ↦
    ∃ w' : W, w' ∉ Nu0 ∧ (Finset.univ.filter (fun u : U ↦ G.adj u w')).card = 3 ∧
      ∀ u : U, u ≠ u₀ → G.adj u w → G.adj u w'
  -- Helper: from a tight set S with u₀ ∈ S, S.card ≤ 3, and no u ∈ S \ {u₀} adj to w,
  -- deduce TagA w ∨ TagB w.
  have htags_of_tight : ∀ w ∈ Nu0, ∀ S : Finset U, IsTightSet G S → u₀ ∈ S →
      S.card ≤ 3 → (∀ u ∈ S, u ≠ u₀ → ¬ G.adj u w) → TagA w ∨ TagB w := by
    intro w hw S hS hu0S hSle3 hblk
    have hNu0_sub : Nu0 ⊆ nbrs G S := by
      intro w' hw'
      rw [mem_nbrs]
      exact ⟨u₀, hu0S, (Finset.mem_filter.mp hw').2⟩
    have hcard_ge4 : 4 ≤ (nbrs G S).card := by
      rw [← hNu0_card]; exact Finset.card_le_card hNu0_sub
    have hSge2 : 2 ≤ S.card := by have := hS.2.2; omega
    by_cases hS2 : S.card = 2
    · -- |S| = 2: Tag A
      have herase : (S.erase u₀).card = 1 := by rw [Finset.card_erase_of_mem hu0S, hS2]
      rcases Finset.card_eq_one.mp herase with ⟨x, hx_eq⟩
      have hx_mem : x ∈ S.erase u₀ := hx_eq ▸ Finset.mem_singleton_self x
      have hx_ne : x ≠ u₀ := (Finset.mem_erase.mp hx_mem).1
      have hxS : x ∈ S := (Finset.mem_erase.mp hx_mem).2
      have hx_not_w : ¬ G.adj x w := hblk x hxS hx_ne
      have hN_eq : nbrs G S = Nu0 :=
        (Finset.eq_of_subset_of_card_le hNu0_sub (by rw [hS.2.2, hS2, hNu0_card])).symm
      have hNx_sub : Finset.univ.filter (fun w' : W ↦ G.adj x w') ⊆ Nu0.erase w := by
        intro w' hw'
        have hadj_x : G.adj x w' := (Finset.mem_filter.mp hw').2
        have hw'_in : w' ∈ Nu0 := by
          rw [← hN_eq, mem_nbrs]; exact ⟨x, hxS, hadj_x⟩
        have hw'_ne : w' ≠ w := fun heq ↦ hx_not_w (heq ▸ hadj_x)
        exact Finset.mem_erase.mpr ⟨hw'_ne, hw'_in⟩
      have hNx_eq : Finset.univ.filter (fun w' : W ↦ G.adj x w') = Nu0.erase w := by
        apply Finset.eq_of_subset_of_card_le hNx_sub
        rw [Finset.card_erase_of_mem hw, hNu0_card]
        exact hdegU_ge3 x
      exact Or.inl ⟨x, hx_ne, hNx_eq⟩
    · -- |S| = 3: Tag B
      have hS3 : S.card = 3 := by omega
      have hN5 : (nbrs G S).card = 5 := by rw [hS.2.2, hS3]
      have hcomp_card : (Finset.univ \ nbrs G S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW6, hN5]
      rcases Finset.card_eq_one.mp hcomp_card with ⟨w', hw'_eq⟩
      have hw'_mem : w' ∈ Finset.univ \ nbrs G S := hw'_eq ▸ Finset.mem_singleton_self w'
      have hw'_notN : w' ∉ nbrs G S := (Finset.mem_sdiff.mp hw'_mem).2
      have hw'_notNu0 : w' ∉ Nu0 := fun h ↦ hw'_notN (hNu0_sub h)
      have hNw'_sub : Finset.univ.filter (fun u : U ↦ G.adj u w') ⊆ Finset.univ \ S := by
        intro u hu
        have hadj_u : G.adj u w' := (Finset.mem_filter.mp hu).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS ↦ hw'_notN ?_⟩
        rw [mem_nbrs]; exact ⟨u, huS, hadj_u⟩
      have hcompU_card : (Finset.univ \ S).card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h6, hS3]
      have hNw'_eq : Finset.univ.filter (fun u : U ↦ G.adj u w') = Finset.univ \ S := by
        apply Finset.eq_of_subset_of_card_le hNw'_sub
        rw [hcompU_card]; exact hdegW_ge3 w'
      refine Or.inr ⟨w', hw'_notNu0, by rw [hNw'_eq, hcompU_card], fun u hu_ne hadj_uw ↦ ?_⟩
      have hu_notS : u ∉ S := fun huS ↦ hblk u huS hu_ne hadj_uw
      have hu_mem : u ∈ Finset.univ.filter (fun u : U ↦ G.adj u w') := by
        rw [hNw'_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notS⟩
      exact (Finset.mem_filter.mp hu_mem).2
  -- Suppose for contradiction no w₀ ∈ Nu0 satisfies the conclusion.
  by_contra hno
  push Not at hno
  -- Then every w ∈ Nu0 satisfies TagA w ∨ TagB w.
  have hall_tag : ∀ w ∈ Nu0, TagA w ∨ TagB w := by
    intro w hw
    have hadj_u0_w : G.adj u₀ w := (Finset.mem_filter.mp hw).2
    let Nw : Finset U := Finset.univ.filter (fun u : U ↦ G.adj u w)
    have hNw_ge3 : 3 ≤ Nw.card := hdegW_ge3 w
    by_cases hNw3 : Nw.card = 3
    · have hu0_Nw : u₀ ∈ Nw := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hadj_u0_w⟩
      have hrem2 : (Nw.erase u₀).card = 2 := by rw [Finset.card_erase_of_mem hu0_Nw, hNw3]
      rcases Finset.card_eq_two.mp hrem2 with ⟨u₁, u₂, hu12, hrem_eq⟩
      have hu1_mem : u₁ ∈ Nw.erase u₀ := hrem_eq ▸ Finset.mem_insert_self u₁ {u₂}
      have hu2_mem : u₂ ∈ Nw.erase u₀ := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      have hu1_ne0 : u₁ ≠ u₀ := (Finset.mem_erase.mp hu1_mem).1
      have hu2_ne0 : u₂ ≠ u₀ := (Finset.mem_erase.mp hu2_mem).1
      have hu1_adj : G.adj u₁ w := (Finset.mem_filter.mp (Finset.mem_erase.mp hu1_mem).2).2
      have hu2_adj : G.adj u₂ w := (Finset.mem_filter.mp (Finset.mem_erase.mp hu2_mem).2).2
      have hdeg3 : HasDegThreeW G w u₀ u₁ u₂ := by
        refine ⟨hu1_ne0.symm, hu2_ne0.symm, hu12, fun u ↦ ?_⟩
        constructor
        · intro hadj
          by_cases h0 : u = u₀
          · exact Or.inl h0
          · have hmem : u ∈ Nw.erase u₀ :=
              Finset.mem_erase.mpr ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩⟩
            rw [hrem_eq] at hmem
            rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp hmem'))
        · rintro (rfl | rfl | rfl)
          · exact hadj_u0_w
          · exact hu1_adj
          · exact hu2_adj
      rcases hno w u₁ u₂ hdeg3 with ⟨S, hS, hu0S, hu1not, hu2not, hS3⟩
      refine htags_of_tight w hw S hS hu0S (by omega) ?_
      intro u huS hu_ne hadj_uw
      rcases (hdeg3.2.2.2 u).mp hadj_uw with rfl | rfl | rfl
      · exact hu_ne rfl
      · exact hu1not huS
      · exact hu2not huS
    · -- degW(w) ≥ 4: blocking tight set for (u₀, w) has |S| ≤ 3
      have hNw_ge4 : 4 ≤ Nw.card := by omega
      rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 hadj_u0_w).mp (hmin.2 u₀ w) with
        ⟨S, hblk⟩
      have hbd := card_blocking_tightSet_le_of_degW_ge hblk hNw_ge4
      exact htags_of_tight w hw S hblk.1 hblk.2.1 (by omega) hblk.2.2
  -- At most 1 element of Nu0 satisfies TagA.
  have hTagA_unique : ∀ w₁ ∈ Nu0, ∀ w₂ ∈ Nu0, TagA w₁ → TagA w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ ⟨x₁, hx₁_ne, hx₁_eq⟩ ⟨x₂, hx₂_ne, hx₂_eq⟩
    by_contra hne
    have hx_ne : x₁ ≠ x₂ := by
      intro heq
      have hmem1 : w₁ ∈ Finset.univ.filter (fun w' : W ↦ G.adj x₂ w') := by
        rw [hx₂_eq]; exact Finset.mem_erase.mpr ⟨hne, hw₁⟩
      rw [← heq, hx₁_eq] at hmem1
      exact (Finset.mem_erase.mp hmem1).1 rfl
    let S : Finset U := {u₀, x₁, x₂}
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hx_ne]
      · simp [hx₁_ne.symm, hx₂_ne.symm]
    have hN_sub : nbrs G S ⊆ Nu0 := by
      intro w' hw'
      rcases mem_nbrs.mp hw' with ⟨u, huS, hadj_u⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w', hadj_u⟩
      · have hmem : w' ∈ Nu0.erase w₁ := hx₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w', hadj_u⟩
        exact (Finset.mem_erase.mp hmem).2
      · have hmem : w' ∈ Nu0.erase w₂ := hx₂_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w', hadj_u⟩
        exact (Finset.mem_erase.mp hmem).2
    have hbr := hmin.1.2 S (by simp [S]) (by omega)
    have hle : (nbrs G S).card ≤ 4 := by
      rw [← hNu0_card]; exact Finset.card_le_card hN_sub
    change S.card + 2 ≤ (nbrs G S).card at hbr
    omega
  -- Each w' ∉ Nu0 of deg 3 can witness TagB for at most 1 element of Nu0.
  have hTagB_inj : ∀ w₁ ∈ Nu0, ∀ w₂ ∈ Nu0, ∀ w' : W, w' ∉ Nu0 →
      (Finset.univ.filter (fun u : U ↦ G.adj u w')).card = 3 →
      (∀ u : U, u ≠ u₀ → G.adj u w₁ → G.adj u w') →
      (∀ u : U, u ≠ u₀ → G.adj u w₂ → G.adj u w') →
      w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ w' hw'_not hdeg_w' h1 h2
    by_contra hne
    have hw'_ne1 : w' ≠ w₁ := fun heq ↦ hw'_not (heq ▸ hw₁)
    have hw'_ne2 : w' ≠ w₂ := fun heq ↦ hw'_not (heq ▸ hw₂)
    let T : Finset W := {w₁, w₂, w'}
    have hTcard : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hw'_ne2.symm]
      · simp [hne, hw'_ne1.symm]
    let Nw' : Finset U := Finset.univ.filter (fun u : U ↦ G.adj u w')
    have hN_sub : nbrs G.dual T ⊆ insert u₀ Nw' := by
      intro u hu
      rcases mem_nbrs.mp hu with ⟨w, hwT, hadj_w⟩
      change G.adj u w at hadj_w
      by_cases hu0' : u = u₀
      · exact Finset.mem_insert.mpr (Or.inl hu0')
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩))
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
        rcases hwT with rfl | rfl | rfl
        · exact h1 u hu0' hadj_w
        · exact h2 u hu0' hadj_w
        · exact hadj_w
    have hbr := (isBrace_dual hmin.1).2 T (by simp [T]) (by omega)
    change T.card + 2 ≤ (nbrs G.dual T).card at hbr
    have hle : (nbrs G.dual T).card ≤ 4 := by
      calc (nbrs G.dual T).card
          ≤ (insert u₀ Nw').card := Finset.card_le_card hN_sub
        _ ≤ Nw'.card + 1 := Finset.card_insert_le u₀ Nw'
        _ = 4 := by rw [hdeg_w']
    omega
  -- Pigeonhole: |A| ≤ 1 and |B| ≤ |W \ Nu0| = 2, contradicting |Nu0| = 4.
  classical
  let A : Finset W := Nu0.filter (fun w ↦ TagA w)
  let B : Finset W := Nu0.filter (fun w ↦ TagB w)
  have hA_le : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    exact hTagA_unique w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hB_le : B.card ≤ 2 := by
    let f : W → W := fun w ↦
      if h : TagB w then Classical.choose h else w
    have hf_maps : Set.MapsTo f (B : Set W) ((Finset.univ \ Nu0 : Finset W) : Set W) := by
      intro w hw
      have hTB : TagB w := (Finset.mem_filter.mp hw).2
      have hfw : f w = Classical.choose hTB := by simp [f, hTB]
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, hfw]
      exact (Classical.choose_spec hTB).1
    have hf_inj : Set.InjOn f (B : Set W) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hTB1 : TagB w₁ := (Finset.mem_filter.mp hw₁).2
      have hTB2 : TagB w₂ := (Finset.mem_filter.mp hw₂).2
      have hf1 : f w₁ = Classical.choose hTB1 := by simp [f, hTB1]
      have hf2 : f w₂ = Classical.choose hTB2 := by simp [f, hTB2]
      rw [hf1, hf2] at heq
      have hspec1 := Classical.choose_spec hTB1
      have hspec2 := Classical.choose_spec hTB2
      rw [← heq] at hspec2
      exact hTagB_inj w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1
        (Classical.choose hTB1) hspec1.1 hspec1.2.1 hspec1.2.2 hspec2.2.2
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    have hcomp : (Finset.univ \ Nu0).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW6, hNu0_card]
    omega
  have hsub : Nu0 ⊆ A ∪ B := by
    intro w hw
    rcases hall_tag w hw with hA | hB
    · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hw, hA⟩)
    · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hw, hB⟩)
  have hcard_le : Nu0.card ≤ A.card + B.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  omega

/-- **Unconditional thin-edge existence for brace-minimal braces at |U| = 6 with a degree-4 vertex in U:**
If G is a brace-minimal bipartite brace with |U| = 6 and u₀ ∈ U has degree 4, then u₀ is incident
to a thin edge of G. -/
theorem exists_thinEdge_of_isBraceMinimal_card_six_of_degU_four {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h6 : Fintype.card U = 6) {u₀ : U}
    (hu0 : letI := G.decAdj; (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 4) :
    ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  rcases exists_degThreeW_no_small_tight_of_degU_four hmin h6 hu0 with ⟨w₀, u₁, u₂, hdeg, hno⟩
  exact ⟨w₀, isThinEdge_of_hasDegThreeW_of_no_small_tight hmin.1 hdeg hno⟩

/-- **Dual thin-edge existence for brace-minimal braces at |U| = 6 with a degree-4 vertex in W:**
If G is a brace-minimal bipartite brace with |U| = 6 and w₀ ∈ W has degree 4, then w₀ is incident
to a thin edge of G. -/
theorem exists_thinEdge_of_isBraceMinimal_card_six_of_degW_four {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h6 : Fintype.card U = 6) {w₀ : W}
    (hw0 : letI := G.decAdj; (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 4) :
    ∃ u₀ : U, IsThinEdge G u₀ w₀ := by
  have hW6 : Fintype.card W = 6 := by rw [← hmin.1.1, h6]
  rcases exists_degThreeW_no_small_tight_of_degU_four (isBraceMinimal_dual.mp hmin) hW6 hw0 with
    ⟨u₀, w₁, w₂, hdeg, hno⟩
  exact ⟨u₀, isThinEdge_of_hasDegThreeU_of_no_small_tight hmin.1 hdeg hno⟩

/-- Helper for cubic braces at |U| = 6: no two distinct vertices in U have identical neighborhoods. -/
private lemma ne_nbrsU_of_ne_of_cubic_card_six {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h6 : Fintype.card U = 6)
    (hdegU : letI := G.decAdj; ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    {u₁ u₂ : U} (hne : u₁ ≠ u₂) :
    letI := G.decAdj
    Finset.univ.filter (fun w : W ↦ G.adj u₁ w) ≠ Finset.univ.filter (fun w : W ↦ G.adj u₂ w) := by
  let _ := G.decAdj
  intro heq
  let S : Finset U := {u₁, u₂}
  have hScard : S.card = 2 := Finset.card_pair hne
  have hbr := hb.2 S (by simp [S]) (by omega)
  change S.card + 2 ≤ (nbrs G S).card at hbr
  have hN_eq : nbrs G S = Finset.univ.filter (fun w : W ↦ G.adj u₁ w) := by
    ext w
    simp only [mem_nbrs, S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu | hu, hadj⟩
      · subst hu; exact hadj
      · subst hu
        have : w ∈ Finset.univ.filter (fun w' : W ↦ G.adj u w') :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩
        rw [← heq] at this
        exact (Finset.mem_filter.mp this).2
    · intro hadj; exact ⟨u₁, Or.inl rfl, hadj⟩
  rw [hN_eq, hdegU u₁, hScard] at hbr
  omega

/-- Helper for cubic braces at |U| = 6: simplified double-bicontraction thin-edge criterion.
In a 3-regular bipartite brace G with |U| = 6, an edge (u₀, w₀) with N(w₀) = {u₀, u₁, u₂} and
N(u₀) = {w₀, w₁, w₂} is thin whenever w₁, w₂ have no common neighbor outside {u₀, u₁, u₂}
and u₁, u₂ have no common neighbor outside {w₀, w₁, w₂}. -/
private lemma isThinEdge_of_cubic_card_six_crit {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h6 : Fintype.card U = 6)
    (hdegU : letI := G.decAdj; ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3)
    {u₀ u₁ u₂ : U} {w₀ w₁ w₂ : W}
    (hdegW0 : HasDegThreeW G w₀ u₀ u₁ u₂)
    (hdegU0 : HasDegThreeU G u₀ w₀ w₁ w₂)
    (hA : ∀ x : U, x ≠ u₀ → x ≠ u₁ → x ≠ u₂ → ¬ (G.adj x w₁ ∧ G.adj x w₂))
    (hB : ∀ w' : W, w' ≠ w₀ → w' ≠ w₁ → w' ≠ w₂ → ¬ (G.adj u₁ w' ∧ G.adj u₂ w')) :
    IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  have hW6 : Fintype.card W = 6 := by rw [← hb.1, h6]
  refine isThinEdge_of_hasDegThree_both hb hdegW0 hdegU0 ?_ ?_
  · -- hno1: no tight S with u₀, u₁, u₂ ∉ S, w₁, w₂ ∈ nbrs G S, |S| + 4 ≤ 6
    rintro ⟨S, hS, hu0, hu1, hu2, hw1, hw2, hS4⟩
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hS.1
    by_cases hS1 : S.card = 1
    · rcases Finset.card_eq_one.mp hS1 with ⟨x, rfl⟩
      have hx0 : x ≠ u₀ := fun h ↦ hu0 (h ▸ Finset.mem_singleton_self x)
      have hx1 : x ≠ u₁ := fun h ↦ hu1 (h ▸ Finset.mem_singleton_self x)
      have hx2 : x ≠ u₂ := fun h ↦ hu2 (h ▸ Finset.mem_singleton_self x)
      rcases mem_nbrs.mp hw1 with ⟨y1, hy1, hadj1⟩
      rcases mem_nbrs.mp hw2 with ⟨y2, hy2, hadj2⟩
      rw [Finset.mem_singleton.mp hy1] at hadj1
      rw [Finset.mem_singleton.mp hy2] at hadj2
      exact hA x hx0 hx1 hx2 ⟨hadj1, hadj2⟩
    · have hS2 : S.card = 2 := by omega
      have hN4 : (nbrs G S).card = 4 := by rw [hS.2.2, hS2]
      have hw0_not : w₀ ∉ nbrs G S := by
        intro hmem
        rcases mem_nbrs.mp hmem with ⟨u, huS, hadj⟩
        rcases (hdegW0.2.2.2 u).mp hadj with rfl | rfl | rfl
        · exact hu0 huS
        · exact hu1 huS
        · exact hu2 huS
      have hcomp_card : (Finset.univ \ nbrs G S).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW6, hN4]
      have hw0_in_comp : w₀ ∈ Finset.univ \ nbrs G S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw0_not⟩
      have herase_card : ((Finset.univ \ nbrs G S).erase w₀).card = 1 := by
        rw [Finset.card_erase_of_mem hw0_in_comp, hcomp_card]
      rcases Finset.card_eq_one.mp herase_card with ⟨w', hw'_eq⟩
      have hw'_mem : w' ∈ (Finset.univ \ nbrs G S).erase w₀ := hw'_eq ▸ Finset.mem_singleton_self w'
      have hw'_ne0 : w' ≠ w₀ := (Finset.mem_erase.mp hw'_mem).1
      have hw'_notN : w' ∉ nbrs G S := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw'_mem).2).2
      have hw'_ne1 : w' ≠ w₁ := fun h ↦ hw'_notN (h ▸ hw1)
      have hw'_ne2 : w' ≠ w₂ := fun h ↦ hw'_notN (h ▸ hw2)
      have hu0_not_w' : ¬ G.adj u₀ w' := by
        intro hadj
        rcases (hdegU0.2.2.2 w').mp hadj with rfl | rfl | rfl
        · exact hw'_ne0 rfl
        · exact hw'_ne1 rfl
        · exact hw'_ne2 rfl
      have hNw'_sub : Finset.univ.filter (fun u : U ↦ G.adj u w') ⊆ Finset.univ \ insert u₀ S := by
        intro u hu
        have hadj : G.adj u w' := (Finset.mem_filter.mp hu).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | huS
        · exact hu0_not_w' hadj
        · exact hw'_notN (mem_nbrs.mpr ⟨u, huS, hadj⟩)
      have hcompU_card : (Finset.univ \ insert u₀ S).card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h6,
          Finset.card_insert_of_notMem hu0, hS2]
      have hNw'_eq : Finset.univ.filter (fun u : U ↦ G.adj u w') = Finset.univ \ insert u₀ S := by
        apply Finset.eq_of_subset_of_card_le hNw'_sub
        rw [hcompU_card, hdegW w']
      have hu1_w' : G.adj u₁ w' := by
        have hmem : u₁ ∈ Finset.univ.filter (fun u : U ↦ G.adj u w') := by
          rw [hNw'_eq]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₁, by simp [hdegW0.1.symm, hu1]⟩
        exact (Finset.mem_filter.mp hmem).2
      have hu2_w' : G.adj u₂ w' := by
        have hmem : u₂ ∈ Finset.univ.filter (fun u : U ↦ G.adj u w') := by
          rw [hNw'_eq]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₂, by simp [hdegW0.2.1.symm, hu2]⟩
        exact (Finset.mem_filter.mp hmem).2
      exact hB w' hw'_ne0 hw'_ne1 hw'_ne2 ⟨hu1_w', hu2_w'⟩
  · -- hno2: no tight S with u₀ ∉ S, u₁, u₂ ∈ S, w₁, w₂ ∈ nbrs G S, |S| + 3 ≤ 6
    rintro ⟨S, hS, hu0, hu1, hu2, hw1, hw2, hS3⟩
    have hw0_in : w₀ ∈ nbrs G S :=
      mem_nbrs.mpr ⟨u₁, hu1, (hdegW0.2.2.2 u₁).mpr (Or.inr (Or.inl rfl))⟩
    have hSge2 : 2 ≤ S.card := by
      have hsub : ({u₁, u₂} : Finset U) ⊆ S := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      calc 2 = ({u₁, u₂} : Finset U).card := (Finset.card_pair hdegW0.2.2.1).symm
        _ ≤ S.card := Finset.card_le_card hsub
    by_cases hS2 : S.card = 2
    · have hSeq : S = {u₁, u₂} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        · rw [hS2, Finset.card_pair hdegW0.2.2.1]
      let N1 : Finset W := Finset.univ.filter (fun w : W ↦ G.adj u₁ w)
      let N2 : Finset W := Finset.univ.filter (fun w : W ↦ G.adj u₂ w)
      have hN_union : nbrs G S = N1 ∪ N2 := by
        ext w; simp only [mem_nbrs, hSeq, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, N1, N2]
        constructor
        · rintro ⟨u, hu | hu, hadj⟩
          · subst hu; exact Or.inl hadj
          · subst hu; exact Or.inr hadj
        · rintro (hadj | hadj)
          · exact ⟨u₁, Or.inl rfl, hadj⟩
          · exact ⟨u₂, Or.inr rfl, hadj⟩
      have hcard_inter : (N1 ∩ N2).card = 2 := by
        have h := Finset.card_union_add_card_inter N1 N2
        rw [← hN_union, hS.2.2, hS2, hdegU u₁, hdegU u₂] at h
        omega
      have hw0_inter : w₀ ∈ N1 ∩ N2 :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w₀,
          (hdegW0.2.2.2 u₁).mpr (Or.inr (Or.inl rfl))⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ w₀,
          (hdegW0.2.2.2 u₂).mpr (Or.inr (Or.inr rfl))⟩⟩
      have herase : ((N1 ∩ N2).erase w₀).card = 1 := by
        rw [Finset.card_erase_of_mem hw0_inter, hcard_inter]
      rcases Finset.card_eq_one.mp herase with ⟨w', hw'_eq⟩
      have hw'_mem : w' ∈ (N1 ∩ N2).erase w₀ := hw'_eq ▸ Finset.mem_singleton_self w'
      have hw'_ne0 : w' ≠ w₀ := (Finset.mem_erase.mp hw'_mem).1
      have hw'_12 : G.adj u₁ w' ∧ G.adj u₂ w' :=
        ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hw'_mem).2).1).2,
         (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hw'_mem).2).2).2⟩
      have hw'_ne_twin : ∀ w'' : W, w'' ≠ w₀ → G.adj u₀ w'' → ¬ (G.adj u₁ w'' ∧ G.adj u₂ w'') := by
        intro w'' hw''_ne hadj0 ⟨hadj1, hadj2⟩
        have hsub : Finset.univ.filter (fun u : U ↦ G.adj u w₀) ⊆
            Finset.univ.filter (fun u : U ↦ G.adj u w'') := by
          intro u hu
          have hadj := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
          rcases (hdegW0.2.2.2 u).mp hadj with rfl | rfl | rfl
          · exact hadj0
          · exact hadj1
          · exact hadj2
        have heq_nbrs : Finset.univ.filter (fun u : U ↦ G.adj u w₀) =
            Finset.univ.filter (fun u : U ↦ G.adj u w'') :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hdegW w₀, hdegW w''])
        exact ne_nbrsU_of_ne_of_cubic_card_six (isBrace_dual hb) hW6 hdegW hw''_ne.symm heq_nbrs
      have hw'_ne1 : w' ≠ w₁ := fun h ↦
        hw'_ne_twin w₁ hdegU0.1.symm ((hdegU0.2.2.2 w₁).mpr (Or.inr (Or.inl rfl))) (h ▸ hw'_12)
      have hw'_ne2 : w' ≠ w₂ := fun h ↦
        hw'_ne_twin w₂ hdegU0.2.1.symm ((hdegU0.2.2.2 w₂).mpr (Or.inr (Or.inr rfl))) (h ▸ hw'_12)
      exact hB w' hw'_ne0 hw'_ne1 hw'_ne2 hw'_12
    · -- |S| = 3: unique w' ∉ nbrs G S avoids u₀ and S, so degW(w') ≤ 2, contradiction
      have hS3' : S.card = 3 := by omega
      have hN5 : (nbrs G S).card = 5 := by rw [hS.2.2, hS3']
      have hcomp_card : (Finset.univ \ nbrs G S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW6, hN5]
      rcases Finset.card_eq_one.mp hcomp_card with ⟨w', hw'_eq⟩
      have hw'_notN : w' ∉ nbrs G S :=
        (Finset.mem_sdiff.mp (hw'_eq ▸ Finset.mem_singleton_self w')).2
      have hu0_not_w' : ¬ G.adj u₀ w' := by
        intro hadj
        rcases (hdegU0.2.2.2 w').mp hadj with rfl | rfl | rfl
        · exact hw'_notN hw0_in
        · exact hw'_notN hw1
        · exact hw'_notN hw2
      have hNw'_sub : Finset.univ.filter (fun u : U ↦ G.adj u w') ⊆ Finset.univ \ insert u₀ S := by
        intro u hu
        have hadj : G.adj u w' := (Finset.mem_filter.mp hu).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | huS
        · exact hu0_not_w' hadj
        · exact hw'_notN (mem_nbrs.mpr ⟨u, huS, hadj⟩)
      have hle := Finset.card_le_card hNw'_sub
      rw [hdegW w', Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h6,
        Finset.card_insert_of_notMem hu0, hS3'] at hle
      omega

/-- Helper for cubic braces at |U| = 6: every 3-regular bipartite graph on 6+6 vertices
contains a 4-cycle. -/
private lemma exists_fourCycle_of_cubic_card_six {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hcard : Fintype.card U = Fintype.card W) (h6 : Fintype.card U = 6)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) :
    ∃ (u₀ u₁ : U) (w₀ w₁ : W), u₀ ≠ u₁ ∧ w₀ ≠ w₁ ∧
      G.adj u₀ w₀ ∧ G.adj u₀ w₁ ∧ G.adj u₁ w₀ ∧ G.adj u₁ w₁ := by
  let _ := G.decAdj
  have hW6 : Fintype.card W = 6 := by omega
  let P : Finset (U × U) := (Finset.univ : Finset U).offDiag
  have hPcard : P.card = 30 := by
    rw [Finset.offDiag_card, Finset.card_univ, h6]
  -- Double-count triples (w, u, u') with u ≠ u' and u, u' ∈ N(w).
  let f : U × U → ℕ := fun p ↦ (Finset.univ.filter (fun w : W ↦ G.adj p.1 w ∧ G.adj p.2 w)).card
  have hsum : ∑ p ∈ P, f p = 36 := by
    have h1 : ∑ p ∈ P, f p =
        ∑ p ∈ P, ∑ w : W, if G.adj p.1 w ∧ G.adj p.2 w then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [f]
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ w : W, (∑ p ∈ P, if G.adj p.1 w ∧ G.adj p.2 w then 1 else 0) = 6 := by
      intro w
      let Nw : Finset U := Finset.univ.filter (fun u : U ↦ G.adj u w)
      have heq : (∑ p ∈ P, if G.adj p.1 w ∧ G.adj p.2 w then 1 else 0) = Nw.offDiag.card := by
        rw [← Finset.card_filter]
        congr 1
        ext ⟨a, b⟩
        simp only [P, Nw, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]; tauto
      rw [heq, Finset.offDiag_card, hdegW w]
    simp [hinner, hW6]
  have hex : ∃ p ∈ P, 2 ≤ f p := by
    by_contra hall
    push Not at hall
    have hle : ∑ p ∈ P, f p ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum (fun p hp ↦ by have := hall p hp; omega)
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, hPcard] at hle
    omega
  rcases hex with ⟨⟨u₀, u₁⟩, hpP, hfp⟩
  have hu01 : u₀ ≠ u₁ := (Finset.mem_offDiag.mp hpP).2.2
  have h1lt : 1 < (Finset.univ.filter (fun w : W ↦ G.adj u₀ w ∧ G.adj u₁ w)).card := by
    dsimp only [f] at hfp; omega
  rcases Finset.one_lt_card.mp h1lt with ⟨w₀, hw₀, w₁, hw₁, hw01⟩
  exact ⟨u₀, u₁, w₀, w₁, hu01, hw01,
    (Finset.mem_filter.mp hw₀).2.1, (Finset.mem_filter.mp hw₁).2.1,
    (Finset.mem_filter.mp hw₀).2.2, (Finset.mem_filter.mp hw₁).2.2⟩

/-- **Unconditional thin-edge existence for 3-regular (cubic) braces at |U| = 6:**
Every 3-regular bipartite brace G with |U| = 6 has a thin edge (via double bicontraction). -/
theorem exists_thinEdge_of_cubic_card_six {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h6 : Fintype.card U = 6)
    (hdegU : letI := G.decAdj; ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) :
    ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  have hW6 : Fintype.card W = 6 := by rw [← hb.1, h6]
  -- Helper: given 3 distinct neighbors of w, they are ALL neighbors of w.
  have mkDeg3W : ∀ (w : W) (a b c : U), a ≠ b → a ≠ c → b ≠ c →
      G.adj a w → G.adj b w → G.adj c w → HasDegThreeW G w a b c := by
    intro w a b c hab hac hbc ha hb' hc
    refine ⟨hab, hac, hbc, fun u ↦ ?_⟩
    have hsub : ({a, b, c} : Finset U) ⊆ Finset.univ.filter (fun u' : U ↦ G.adj u' w) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset U).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have heq : ({a, b, c} : Finset U) = Finset.univ.filter (fun u' : U ↦ G.adj u' w) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hdegW w, hcard3])
    have hiff : u ∈ ({a, b, c} : Finset U) ↔ u ∈ Finset.univ.filter (fun u' : U ↦ G.adj u' w) := by
      rw [heq]
    simpa [or_assoc] using hiff.symm
  have mkDeg3U : ∀ (u : U) (a b c : W), a ≠ b → a ≠ c → b ≠ c →
      G.adj u a → G.adj u b → G.adj u c → HasDegThreeU G u a b c := by
    intro u a b c hab hac hbc ha hb' hc
    refine ⟨hab, hac, hbc, fun w ↦ ?_⟩
    have hsub : ({a, b, c} : Finset W) ⊆ Finset.univ.filter (fun w' : W ↦ G.adj u w') := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have heq : ({a, b, c} : Finset W) = Finset.univ.filter (fun w' : W ↦ G.adj u w') :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hdegU u, hcard3])
    have hiff : w ∈ ({a, b, c} : Finset W) ↔ w ∈ Finset.univ.filter (fun w' : W ↦ G.adj u w') := by
      rw [heq]
    simpa [or_assoc] using hiff.symm
  -- Helper: 2 distinct vertices in U \ A both avoiding a 3-set B ⊆ W force twin vertices in U.
  have no_two_in_threeU : ∀ (A : Finset U) (B : Finset W), A.card = 4 → B.card = 3 →
      (∀ u ∈ Finset.univ \ A, ∀ w ∈ B, ¬ G.adj u w) → False := by
    intro A B hA4 hB3 hno
    have hcomp_card : (Finset.univ \ A).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h6, hA4]
    rcases Finset.card_eq_two.mp hcomp_card with ⟨y, z, hyz, hcomp_eq⟩
    have hy : y ∈ Finset.univ \ A := hcomp_eq ▸ Finset.mem_insert_self y {z}
    have hz : z ∈ Finset.univ \ A := hcomp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    have hcompB : (Finset.univ \ B).card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW6, hB3]
    have hNy : Finset.univ.filter (fun w : W ↦ G.adj y w) = Finset.univ \ B := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwB ↦ hno y hy w hwB (Finset.mem_filter.mp hw).2⟩
      · rw [hcompB, hdegU y]
    have hNz : Finset.univ.filter (fun w : W ↦ G.adj z w) = Finset.univ \ B := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwB ↦ hno z hz w hwB (Finset.mem_filter.mp hw).2⟩
      · rw [hcompB, hdegU z]
    exact ne_nbrsU_of_ne_of_cubic_card_six hb h6 hdegU hyz (hNy.trans hNz.symm)
  have no_two_in_threeW : ∀ (A : Finset W) (B : Finset U), A.card = 4 → B.card = 3 →
      (∀ w ∈ Finset.univ \ A, ∀ u ∈ B, ¬ G.adj u w) → False := by
    intro A B hA4 hB3 hno
    have hcomp_card : (Finset.univ \ A).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW6, hA4]
    rcases Finset.card_eq_two.mp hcomp_card with ⟨y, z, hyz, hcomp_eq⟩
    have hy : y ∈ Finset.univ \ A := hcomp_eq ▸ Finset.mem_insert_self y {z}
    have hz : z ∈ Finset.univ \ A := hcomp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    have hcompB : (Finset.univ \ B).card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h6, hB3]
    have hNy : Finset.univ.filter (fun u : U ↦ G.adj u y) = Finset.univ \ B := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB ↦ hno y hy u huB (Finset.mem_filter.mp hu).2⟩
      · rw [hcompB, hdegW y]
    have hNz : Finset.univ.filter (fun u : U ↦ G.adj u z) = Finset.univ \ B := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB ↦ hno z hz u huB (Finset.mem_filter.mp hu).2⟩
      · rw [hcompB, hdegW z]
    exact ne_nbrsU_of_ne_of_cubic_card_six (isBrace_dual hb) hW6 hdegW hyz (hNy.trans hNz.symm)
  -- Pick a 4-cycle (u₀, w₀, u₁, w₁).
  rcases exists_fourCycle_of_cubic_card_six hb.1 h6 hdegW with
    ⟨u₀, u₁, w₀, w₁, hu01, hw01, hadj00, hadj01, hadj10, hadj11⟩
  -- Find 3rd neighbor u₂ of w₀ and 3rd neighbor w₂ of u₀.
  let Nw0 : Finset U := Finset.univ.filter (fun u : U ↦ G.adj u w₀)
  have hNw0_rem : ((Nw0.erase u₀).erase u₁).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hadj10⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hadj00⟩), hdegW w₀]
  rcases Finset.card_eq_one.mp hNw0_rem with ⟨u₂, hu2_eq⟩
  have hu2_mem : u₂ ∈ (Nw0.erase u₀).erase u₁ := hu2_eq ▸ Finset.mem_singleton_self u₂
  have hu21 : u₂ ≠ u₁ := (Finset.mem_erase.mp hu2_mem).1
  have hu20 : u₂ ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_mem).2).1
  have hadj20 : G.adj u₂ w₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_mem).2).2).2
  have hdegW0 : HasDegThreeW G w₀ u₀ u₁ u₂ := mkDeg3W w₀ u₀ u₁ u₂ hu01 hu20.symm hu21.symm hadj00 hadj10 hadj20
  let Nu0 : Finset W := Finset.univ.filter (fun w : W ↦ G.adj u₀ w)
  have hNu0_rem : ((Nu0.erase w₀).erase w₁).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw01.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hadj01⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hadj00⟩), hdegU u₀]
  rcases Finset.card_eq_one.mp hNu0_rem with ⟨w₂, hw2_eq⟩
  have hw2_mem : w₂ ∈ (Nu0.erase w₀).erase w₁ := hw2_eq ▸ Finset.mem_singleton_self w₂
  have hw21 : w₂ ≠ w₁ := (Finset.mem_erase.mp hw2_mem).1
  have hw20 : w₂ ≠ w₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2_mem).2).1
  have hadj02 : G.adj u₀ w₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw2_mem).2).2).2
  have hdegU0 : HasDegThreeU G u₀ w₀ w₁ w₂ := mkDeg3U u₀ w₀ w₁ w₂ hw01 hw20.symm hw21.symm hadj00 hadj01 hadj02
  -- Case split on G.adj u₂ w₂.
  by_cases hadj22 : G.adj u₂ w₂
  · -- Case 1: (u₀, w₀) is thin!
    refine ⟨u₀, w₀, isThinEdge_of_cubic_card_six_crit hb h6 hdegU hdegW hdegW0 hdegU0 ?_ ?_⟩
    · intro x hx0 hx1 hx2 ⟨hxw1, hxw2⟩
      have hdegW1 : HasDegThreeW G w₁ u₀ u₁ x := mkDeg3W w₁ u₀ u₁ x hu01 hx0.symm hx1.symm hadj01 hadj11 hxw1
      have hdegW2 : HasDegThreeW G w₂ u₀ u₂ x := mkDeg3W w₂ u₀ u₂ x hu20.symm hx0.symm hx2.symm hadj02 hadj22 hxw2
      refine no_two_in_threeU {u₀, u₁, u₂, x} {w₀, w₁, w₂} ?_ ?_ ?_
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hx2.symm]
        · simp [hu21.symm, hx1.symm]
        · simp [hu01, hu20.symm, hx0.symm]
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw21.symm]
        · simp [hw01, hw20.symm]
      · intro u hu w hw hadj
        have hu_not : u ∉ ({u₀, u₁, u₂, x} : Finset U) := (Finset.mem_sdiff.mp hu).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · rcases (hdegW0.2.2.2 u).mp hadj with rfl | rfl | rfl <;> exact hu_not (by simp)
        · rcases (hdegW1.2.2.2 u).mp hadj with rfl | rfl | rfl <;> exact hu_not (by simp)
        · rcases (hdegW2.2.2.2 u).mp hadj with rfl | rfl | rfl <;> exact hu_not (by simp)
    · intro w' hw'0 hw'1 hw'2 ⟨hu1w', hu2w'⟩
      have hdegU1 : HasDegThreeU G u₁ w₀ w₁ w' := mkDeg3U u₁ w₀ w₁ w' hw01 hw'0.symm hw'1.symm hadj10 hadj11 hu1w'
      have hdegU2 : HasDegThreeU G u₂ w₀ w₂ w' := mkDeg3U u₂ w₀ w₂ w' hw20.symm hw'0.symm hw'2.symm hadj20 hadj22 hu2w'
      refine no_two_in_threeW {w₀, w₁, w₂, w'} {u₀, u₁, u₂} ?_ ?_ ?_
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw'2.symm]
        · simp [hw21.symm, hw'1.symm]
        · simp [hw01, hw20.symm, hw'0.symm]
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hu21.symm]
        · simp [hu01, hu20.symm]
      · intro w hw u hu hadj
        have hw_not : w ∉ ({w₀, w₁, w₂, w'} : Finset W) := (Finset.mem_sdiff.mp hw).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · rcases (hdegU0.2.2.2 w).mp hadj with rfl | rfl | rfl <;> exact hw_not (by simp)
        · rcases (hdegU1.2.2.2 w).mp hadj with rfl | rfl | rfl <;> exact hw_not (by simp)
        · rcases (hdegU2.2.2.2 w).mp hadj with rfl | rfl | rfl <;> exact hw_not (by simp)
  · -- Case 2: ¬ G.adj u₂ w₂.
    by_cases hA : ∀ x : U, x ≠ u₀ → x ≠ u₁ → x ≠ u₂ → ¬ (G.adj x w₁ ∧ G.adj x w₂)
    · by_cases hB : ∀ w' : W, w' ≠ w₀ → w' ≠ w₁ → w' ≠ w₂ → ¬ (G.adj u₁ w' ∧ G.adj u₂ w')
      · exact ⟨u₀, w₀, isThinEdge_of_cubic_card_six_crit hb h6 hdegU hdegW hdegW0 hdegU0 hA hB⟩
      · -- Subcase 2b: hB fails, so ∃ w' ∉ {w₀, w₁, w₂} with G.adj u₁ w' ∧ G.adj u₂ w'.
        -- Then (u₁, w₀) is thin!
        push Not at hB
        rcases hB with ⟨w', hw'0, hw'1, hw'2, hu1w', hu2w'⟩
        have hdegW0' : HasDegThreeW G w₀ u₁ u₀ u₂ :=
          mkDeg3W w₀ u₁ u₀ u₂ hu01.symm hu21.symm hu20.symm hadj10 hadj00 hadj20
        have hdegU1' : HasDegThreeU G u₁ w₀ w₁ w' :=
          mkDeg3U u₁ w₀ w₁ w' hw01 hw'0.symm hw'1.symm hadj10 hadj11 hu1w'
        refine ⟨u₁, w₀, isThinEdge_of_cubic_card_six_crit hb h6 hdegU hdegW hdegW0' hdegU1' ?_ ?_⟩
        · -- hA for (u₁, w₀): no x ∉ {u₁, u₀, u₂} adj to both w₁ and w'
          intro x hx1 hx0 hx2 ⟨hxw1, hxw'⟩
          have hdegW1 : HasDegThreeW G w₁ u₀ u₁ x :=
            mkDeg3W w₁ u₀ u₁ x hu01 hx0.symm hx1.symm hadj01 hadj11 hxw1
          have hdegW' : HasDegThreeW G w' u₁ u₂ x :=
            mkDeg3W w' u₁ u₂ x hu21.symm hx1.symm hx2.symm hu1w' hu2w' hxw'
          refine no_two_in_threeU {u₀, u₁, u₂, x} {w₀, w₁, w'} ?_ ?_ ?_
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hx2.symm]
            · simp [hu21.symm, hx1.symm]
            · simp [hu01, hu20.symm, hx0.symm]
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hw'1.symm]
            · simp [hw01, hw'0.symm]
          · intro u hu w hw hadj
            have hu_not : u ∉ ({u₀, u₁, u₂, x} : Finset U) := (Finset.mem_sdiff.mp hu).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · rcases (hdegW0.2.2.2 u).mp hadj with rfl | rfl | rfl <;> exact hu_not (by simp)
            · rcases (hdegW1.2.2.2 u).mp hadj with rfl | rfl | rfl <;> exact hu_not (by simp)
            · rcases (hdegW'.2.2.2 u).mp hadj with rfl | rfl | rfl <;> exact hu_not (by simp)
        · -- hB for (u₁, w₀): no w'' ∉ {w₀, w₁, w'} adj to both u₀ and u₂
          intro w'' hw''0 hw''1 _ ⟨hu0w'', hu2w''⟩
          rcases (hdegU0.2.2.2 w'').mp hu0w'' with rfl | rfl | rfl
          · exact hw''0 rfl
          · exact hw''1 rfl
          · exact hadj22 hu2w''
    · -- Subcase 2a: hA fails, so ∃ x ∉ {u₀, u₁, u₂} with G.adj x w₁ ∧ G.adj x w₂.
      -- Then (u₀, w₁) is thin!
      push Not at hA
      rcases hA with ⟨x, hx0, hx1, hx2, hxw1, hxw2⟩
      have hdegW1 : HasDegThreeW G w₁ u₀ u₁ x :=
        mkDeg3W w₁ u₀ u₁ x hu01 hx0.symm hx1.symm hadj01 hadj11 hxw1
      have hdegU0' : HasDegThreeU G u₀ w₁ w₀ w₂ :=
        mkDeg3U u₀ w₁ w₀ w₂ hw01.symm hw21.symm hw20.symm hadj01 hadj00 hadj02
      refine ⟨u₀, w₁, isThinEdge_of_cubic_card_six_crit hb h6 hdegU hdegW hdegW1 hdegU0' ?_ ?_⟩
      · -- hA for (u₀, w₁): no v ∉ {u₀, u₁, x} adj to both w₀ and w₂
        intro v hv0 hv1 _ ⟨hvw0, hvw2⟩
        rcases (hdegW0.2.2.2 v).mp hvw0 with rfl | rfl | rfl
        · exact hv0 rfl
        · exact hv1 rfl
        · exact hadj22 hvw2
      · -- hB for (u₀, w₁): no w' ∉ {w₁, w₀, w₂} adj to both u₁ and x
        intro w' hw'1 hw'0 hw'2 ⟨hu1w', hxw'⟩
        have hdegU1 : HasDegThreeU G u₁ w₀ w₁ w' :=
          mkDeg3U u₁ w₀ w₁ w' hw01 hw'0.symm hw'1.symm hadj10 hadj11 hu1w'
        have hdegUx : HasDegThreeU G x w₁ w₂ w' :=
          mkDeg3U x w₁ w₂ w' hw21.symm hw'1.symm hw'2.symm hxw1 hxw2 hxw'
        refine no_two_in_threeW {w₀, w₁, w₂, w'} {u₀, u₁, x} ?_ ?_ ?_
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hw'2.symm]
          · simp [hw21.symm, hw'1.symm]
          · simp [hw01, hw20.symm, hw'0.symm]
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hx1.symm]
          · simp [hu01, hx0.symm]
        · intro w hw u hu hadj
          have hw_not : w ∉ ({w₀, w₁, w₂, w'} : Finset W) := (Finset.mem_sdiff.mp hw).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · rcases (hdegU0.2.2.2 w).mp hadj with rfl | rfl | rfl <;> exact hw_not (by simp)
          · rcases (hdegU1.2.2.2 w).mp hadj with rfl | rfl | rfl <;> exact hw_not (by simp)
          · rcases (hdegUx.2.2.2 w).mp hadj with rfl | rfl | rfl <;> exact hw_not (by simp)

/-- **Unconditional complete McCuaigMinimalThinEdgeDichotomy at |U| = 6:**
Every brace-minimal bipartite brace G with |U| = 6 is either a McCuaig primitive brace
(specifically biwheel 5) or has a thin edge. -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_card_six {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h6 : Fintype.card U = 6) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  rcases mcCuaigMinimalThinEdgeDichotomy_of_card_six_or_deg_three_four hmin h6 with
    hdich | ⟨hU34, hW34, _⟩
  · exact hdich
  · by_cases hexU4 : ∃ u₀ : U, (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 4
    · rcases hexU4 with ⟨u₀, hu0⟩
      rcases exists_thinEdge_of_isBraceMinimal_card_six_of_degU_four hmin h6 hu0 with ⟨w₀, hthin⟩
      exact Or.inr ⟨u₀, w₀, hthin⟩
    · by_cases hexW4 : ∃ w₀ : W, (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 4
      · rcases hexW4 with ⟨w₀, hw0⟩
        rcases exists_thinEdge_of_isBraceMinimal_card_six_of_degW_four hmin h6 hw0 with ⟨u₀, hthin⟩
        exact Or.inr ⟨u₀, w₀, hthin⟩
      · push Not at hexU4 hexW4
        have hdegU : ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3 := fun u ↦
          (hU34 u).resolve_right (hexU4 u)
        have hdegW : ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3 := fun w ↦
          (hW34 w).resolve_right (hexW4 w)
        exact Or.inr (exists_thinEdge_of_cubic_card_six hmin.1 h6 hdegU hdegW)

/-- **Unconditional complete McCuaigThinEdgeDichotomy at |U| = 6:**
Every bipartite brace G (minimal or not) with |U| = 6 is either a McCuaig primitive brace
or has a thin edge. -/
theorem mcCuaigThinEdgeDichotomy_of_card_six {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h6 : Fintype.card U = 6) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  by_cases hmin : IsBraceMinimal G
  · exact mcCuaigMinimalThinEdgeDichotomy_of_card_six hmin h6
  · exact Or.inr (exists_thinEdge_of_not_isBraceMinimal hb hmin)


/-! ### 18. D3-9: Sperner Antichain Degree-Blocking for All |U| ≥ 5 -/

/-- Self-contained pure-Nat Sperner's theorem (via the LYM permutation double-count):
any inclusion-antichain 𝒜 of subsets of a finite set R has cardinality at most
R.card.choose (R.card / 2). -/
private lemma card_le_choose_middle_of_antichain {α : Type*} [DecidableEq α]
    (R : Finset α) (𝒜 : Finset (Finset α))
    (hsub : ∀ A ∈ 𝒜, A ⊆ R)
    (hanti : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → ¬ (A ⊆ B)) :
    𝒜.card ≤ R.card.choose (R.card / 2) := by
  classical
  let k := R.card
  let T := Fin k ≃ {x // x ∈ R}
  have eR : Fin k ≃ {x // x ∈ R} := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  have hT_card : Fintype.card T = k.factorial := by
    rw [Fintype.card_equiv eR, Fintype.card_fin]
  let C : Finset α → Finset T := fun A ↦
    Finset.univ.filter (fun π : T ↦ ∀ i : Fin k, i.val < A.card → (π i).val ∈ A)
  -- Helper: if π ∈ C A, then {i | i < A.card} maps surjectively onto A.
  have hsurj : ∀ (A : Finset α) (hA : A ⊆ R), ∀ π ∈ C A, ∀ a ∈ A,
      ∃ j : Fin A.card, (π ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_card hA)⟩).val = a := by
    intro A hA π hπ a ha
    have hπ' : ∀ i : Fin k, i.val < A.card → (π i).val ∈ A := (Finset.mem_filter.mp hπ).2
    have hle : A.card ≤ k := Finset.card_le_card hA
    let g : Fin A.card → {x // x ∈ A} := fun j ↦
      ⟨(π ⟨j.val, lt_of_lt_of_le j.isLt hle⟩).val, hπ' ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ j.isLt⟩
    have hginj : Function.Injective g := by
      intro j₁ j₂ heq
      have hval : (g j₁).val = (g j₂).val := congrArg Subtype.val heq
      have h1 : π ⟨j₁.val, lt_of_lt_of_le j₁.isLt hle⟩ = π ⟨j₂.val, lt_of_lt_of_le j₂.isLt hle⟩ :=
        Subtype.ext hval
      have h2 := congrArg (Fin.val : Fin k → ℕ) (π.injective h1)
      exact Fin.ext h2
    have hgbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp⟩
    rcases hgbij.2 ⟨a, ha⟩ with ⟨j, hj⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  -- Card of C A
  have hC_card : ∀ A : Finset α, A ⊆ R → (C A).card = A.card.factorial * (k - A.card).factorial := by
    intro A hA
    let r := A.card
    have hr : r ≤ k := Finset.card_le_card hA
    let eFin : Fin r ⊕ Fin (k - r) ≃ Fin k :=
      { toFun := fun s ↦ match s with
          | Sum.inl i => ⟨i.val, by omega⟩
          | Sum.inr j => ⟨r + j.val, by omega⟩
        invFun := fun i ↦ if h : i.val < r then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - r, by omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl i => simp [i.isLt]
          | inr j =>
            have hnot : ¬ (r + j.val < r) := by omega
            simp [hnot]
        right_inv := fun i ↦ by
          dsimp only
          split_ifs with h
          · rfl
          · ext; simp; omega }
    let eSet : {x // x ∈ A} ⊕ {x // x ∈ R \ A} ≃ {x // x ∈ R} :=
      { toFun := fun s ↦ match s with
          | Sum.inl x => ⟨x.val, hA x.property⟩
          | Sum.inr x => ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩
        invFun := fun x ↦ if h : x.val ∈ A then Sum.inl ⟨x.val, h⟩
            else Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
        left_inv := fun s ↦ by
          cases s with
          | inl x => simp [x.property]
          | inr x =>
            have hnot : x.val ∉ A := (Finset.mem_sdiff.mp x.property).2
            simp [hnot]
        right_inv := fun x ↦ by
          dsimp only
          split_ifs with h <;> rfl }
    let P := (Fin r ≃ {x // x ∈ A}) × (Fin (k - r) ≃ {x // x ∈ R \ A})
    have hP_card : Fintype.card P = r.factorial * (k - r).factorial := by
      have eA : Fin r ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
      have hRA_card : (R \ A).card = k - r := by
        rw [Finset.card_sdiff_of_subset hA]
      have eRA : Fin (k - r) ≃ {x // x ∈ R \ A} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRA_card])).symm
      rw [Fintype.card_prod, Fintype.card_equiv eA, Fintype.card_equiv eRA,
        Fintype.card_fin, Fintype.card_fin]
    let Φ : P ≃ {π : T // π ∈ C A} :=
      { toFun := fun ⟨π₁, π₂⟩ ↦
          ⟨eFin.symm.trans ((Equiv.sumCongr π₁ π₂).trans eSet), by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
            change (eSet ((Equiv.sumCongr π₁ π₂) (eFin.symm i))).val ∈ A
            have hsymm : eFin.symm i = Sum.inl ⟨i.val, hi⟩ := eFin.symm_apply_eq.mpr rfl
            rw [hsymm]
            exact (π₁ ⟨i.val, hi⟩).property⟩
        invFun := fun ⟨π, hπ⟩ ↦
          let hπ' : ∀ i : Fin k, i.val < r → (π i).val ∈ A := (Finset.mem_filter.mp hπ).2
          let g₁ : Fin r → {x // x ∈ A} := fun j ↦
            ⟨(π ⟨j.val, by omega⟩).val, hπ' ⟨j.val, by omega⟩ j.isLt⟩
          let hg₁_bij : Function.Bijective g₁ :=
            (Fintype.bijective_iff_injective_and_card g₁).mpr ⟨fun j₁ j₂ heq ↦ by
              have hval : (g₁ j₁).val = (g₁ j₂).val := congrArg Subtype.val heq
              have h1 : π ⟨j₁.val, by omega⟩ = π ⟨j₂.val, by omega⟩ := Subtype.ext hval
              have h2 := congrArg (Fin.val : Fin k → ℕ) (π.injective h1)
              exact Fin.ext h2, by simp [r]⟩
          let g₂ : Fin (k - r) → {x // x ∈ R \ A} := fun j ↦
            ⟨(π ⟨r + j.val, by omega⟩).val, Finset.mem_sdiff.mpr ⟨(π ⟨r + j.val, by omega⟩).property, by
              intro hmemA
              rcases hsurj A hA π hπ _ hmemA with ⟨j₀, hj₀⟩
              have h1 : π ⟨j₀.val, by omega⟩ = π ⟨r + j.val, by omega⟩ := Subtype.ext hj₀
              have h2 : j₀.val = r + j.val := congrArg (Fin.val : Fin k → ℕ) (π.injective h1)
              have := j₀.isLt
              omega⟩⟩
          let hg₂_bij : Function.Bijective g₂ :=
            (Fintype.bijective_iff_injective_and_card g₂).mpr ⟨fun j₁ j₂ heq ↦ by
              have hval : (g₂ j₁).val = (g₂ j₂).val := congrArg Subtype.val heq
              have h1 : π ⟨r + j₁.val, by omega⟩ = π ⟨r + j₂.val, by omega⟩ := Subtype.ext hval
              have h2 : r + j₁.val = r + j₂.val := congrArg (Fin.val : Fin k → ℕ) (π.injective h1)
              exact Fin.ext (by omega), by
              rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hA]⟩
          (Equiv.ofBijective g₁ hg₁_bij, Equiv.ofBijective g₂ hg₂_bij)
        left_inv := fun ⟨π₁, π₂⟩ ↦ by
          apply Prod.ext
          · ext j
            have hsymm : eFin.symm ⟨j.val, by omega⟩ = Sum.inl j := eFin.symm_apply_eq.mpr rfl
            change (eSet ((Equiv.sumCongr π₁ π₂) (eFin.symm ⟨j.val, by omega⟩))).val = (π₁ j).val
            rw [hsymm]; rfl
          · ext j
            have hsymm : eFin.symm ⟨r + j.val, by omega⟩ = Sum.inr j := eFin.symm_apply_eq.mpr rfl
            change (eSet ((Equiv.sumCongr π₁ π₂) (eFin.symm ⟨r + j.val, by omega⟩))).val = (π₂ j).val
            rw [hsymm]; rfl
        right_inv := fun ⟨π, hπ⟩ ↦ by
          apply Subtype.ext
          ext i
          by_cases hi : i.val < r
          · have hsymm : eFin.symm i = Sum.inl ⟨i.val, hi⟩ := eFin.symm_apply_eq.mpr rfl
            change (eSet ((Equiv.sumCongr _ _) (eFin.symm i))).val = (π i).val
            rw [hsymm]; rfl
          · have hsymm : eFin.symm i = Sum.inr ⟨i.val - r, by omega⟩ :=
              eFin.symm_apply_eq.mpr (Fin.ext (by change i.val = r + (i.val - r); omega))
            change (eSet ((Equiv.sumCongr _ _) (eFin.symm i))).val = (π i).val
            rw [hsymm]
            have hadd : (⟨r + (i.val - r), by omega⟩ : Fin k) = i :=
              Fin.ext (by change r + (i.val - r) = i.val; omega)
            change (π ⟨r + (i.val - r), by omega⟩).val = (π i).val
            rw [hadd] }
    rw [← Fintype.card_coe (C A), ← Fintype.card_congr Φ, hP_card]
  -- Pairwise disjointness
  have hdisj : Set.PairwiseDisjoint (𝒜 : Set (Finset α)) C := by
    intro A hA B hB hne
    change Disjoint (C A) (C B)
    rw [Finset.disjoint_left]
    intro π hπA hπB
    rcases le_total A.card B.card with hle | hle
    · refine hanti A hA B hB hne (fun a ha ↦ ?_)
      rcases hsurj A (hsub A hA) π hπA a ha with ⟨j, hj⟩
      have hB' := (Finset.mem_filter.mp hπB).2
      rw [← hj]
      exact hB' ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_card (hsub A hA))⟩ (lt_of_lt_of_le j.isLt hle)
    · refine hanti B hB A hA hne.symm (fun b hb ↦ ?_)
      rcases hsurj B (hsub B hB) π hπB b hb with ⟨j, hj⟩
      have hA' := (Finset.mem_filter.mp hπA).2
      rw [← hj]
      exact hA' ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_card (hsub B hB))⟩ (lt_of_lt_of_le j.isLt hle)
  -- Pure-Nat LYM inequality
  have hsum_le : ∑ A ∈ 𝒜, A.card.factorial * (k - A.card).factorial ≤ k.factorial := by
    calc ∑ A ∈ 𝒜, A.card.factorial * (k - A.card).factorial
        = ∑ A ∈ 𝒜, (C A).card := Finset.sum_congr rfl (fun A hA ↦ (hC_card A (hsub A hA)).symm)
      _ = (𝒜.biUnion C).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card T := Finset.card_le_univ _
      _ = k.factorial := hT_card
  have hmul_le : 𝒜.card * k.factorial ≤ k.choose (k / 2) * k.factorial := by
    calc 𝒜.card * k.factorial
        = ∑ _A ∈ 𝒜, k.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ 𝒜, k.choose (k / 2) * (A.card.factorial * (k - A.card).factorial) := by
          refine Finset.sum_le_sum fun A hA ↦ ?_
          have hle : A.card ≤ k := Finset.card_le_card (hsub A hA)
          have hfac := Nat.choose_mul_factorial_mul_factorial hle
          have hmid := Nat.choose_le_middle A.card k
          calc k.factorial
              = k.choose A.card * (A.card.factorial * (k - A.card).factorial) := by
                  rw [← mul_assoc, hfac]
            _ ≤ k.choose (k / 2) * (A.card.factorial * (k - A.card).factorial) :=
                  Nat.mul_le_mul_right _ hmid
      _ = k.choose (k / 2) * ∑ A ∈ 𝒜, A.card.factorial * (k - A.card).factorial := by
          rw [Finset.mul_sum]
      _ ≤ k.choose (k / 2) * k.factorial := Nat.mul_le_mul_left _ hsum_le
  exact Nat.le_of_mul_le_mul_right hmul_le (Nat.factorial_pos k)

/-- Core Sperner antichain degree-blocking lemma for brace-minimal braces with 5 ≤ |U|:
if u₀ ∈ U has degree d ≥ 4 satisfying (|U| - d).choose ((|U| - d) / 2) < d, then there is a
degree-3 neighbor w₀ ∈ W of u₀ (with neighbors u₀, u₁, u₂) such that no tight set S ⊆ U
with |S| + 3 ≤ |U| contains u₀ and avoids u₁, u₂. -/
private lemma exists_degThreeW_no_small_tight_of_sperner_degU {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : 5 ≤ Fintype.card U) {u₀ : U}
    (hd4 : letI := G.decAdj; 4 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card)
    (hsperner : letI := G.decAdj;
      let d := (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card
      (Fintype.card U - d).choose ((Fintype.card U - d) / 2) < d) :
    ∃ (w₀ : W) (u₁ u₂ : U), HasDegThreeW G w₀ u₀ u₁ u₂ ∧
      ¬ ∃ S : Finset U, IsTightSet G S ∧ u₀ ∈ S ∧ u₁ ∉ S ∧ u₂ ∉ S ∧
        S.card + 3 ≤ Fintype.card U := by
  classical
  let _ := G.decAdj
  have hUW : Fintype.card U = Fintype.card W := hmin.1.1
  let Nu0 : Finset W := Finset.univ.filter (fun w : W ↦ G.adj u₀ w)
  have hNu0_ge4 : 4 ≤ Nu0.card := hd4
  have hdegW_ge3 : ∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
    intro w
    have h := (isBrace_dual hmin.1).2 {w} (Finset.singleton_nonempty w) (by simp; omega)
    have heq : (Finset.univ.filter (fun u : U ↦ ∃ y ∈ ({w} : Finset W), G.dual.adj y u)) =
        Finset.univ.filter (fun u : U ↦ G.adj u w) := by ext u; simp [BipGraph.dual]
    rw [heq] at h; simpa using h
  -- Suppose for contradiction no w₀ ∈ Nu0 satisfies the conclusion.
  by_contra hno
  push Not at hno
  -- Every w ∈ Nu0 admits a tight set S_w containing u₀ with |S_w| + 3 ≤ |U| and no other neighbor of w.
  have hex_tight : ∀ w ∈ Nu0, ∃ S : Finset U, IsTightSet G S ∧ u₀ ∈ S ∧
      S.card + 3 ≤ Fintype.card U ∧ ∀ u ∈ S, u ≠ u₀ → ¬ G.adj u w := by
    intro w hw
    have hadj_u0_w : G.adj u₀ w := (Finset.mem_filter.mp hw).2
    let Nw : Finset U := Finset.univ.filter (fun u : U ↦ G.adj u w)
    have hNw_ge3 : 3 ≤ Nw.card := hdegW_ge3 w
    by_cases hNw3 : Nw.card = 3
    · have hu0_Nw : u₀ ∈ Nw := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hadj_u0_w⟩
      have hrem2 : (Nw.erase u₀).card = 2 := by rw [Finset.card_erase_of_mem hu0_Nw, hNw3]
      rcases Finset.card_eq_two.mp hrem2 with ⟨u₁, u₂, hu12, hrem_eq⟩
      have hu1_mem : u₁ ∈ Nw.erase u₀ := hrem_eq ▸ Finset.mem_insert_self u₁ {u₂}
      have hu2_mem : u₂ ∈ Nw.erase u₀ := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      have hu1_ne0 : u₁ ≠ u₀ := (Finset.mem_erase.mp hu1_mem).1
      have hu2_ne0 : u₂ ≠ u₀ := (Finset.mem_erase.mp hu2_mem).1
      have hu1_adj : G.adj u₁ w := (Finset.mem_filter.mp (Finset.mem_erase.mp hu1_mem).2).2
      have hu2_adj : G.adj u₂ w := (Finset.mem_filter.mp (Finset.mem_erase.mp hu2_mem).2).2
      have hdeg3 : HasDegThreeW G w u₀ u₁ u₂ := by
        refine ⟨hu1_ne0.symm, hu2_ne0.symm, hu12, fun u ↦ ?_⟩
        constructor
        · intro hadj
          by_cases h0 : u = u₀
          · exact Or.inl h0
          · have hmem : u ∈ Nw.erase u₀ :=
              Finset.mem_erase.mpr ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩⟩
            rw [hrem_eq] at hmem
            rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp hmem'))
        · rintro (rfl | rfl | rfl)
          · exact hadj_u0_w
          · exact hu1_adj
          · exact hu2_adj
      rcases hno w u₁ u₂ hdeg3 with ⟨S, hS, hu0S, hu1not, hu2not, hS3⟩
      refine ⟨S, hS, hu0S, hS3, fun u huS hu_ne hadj_uw ↦ ?_⟩
      rcases (hdeg3.2.2.2 u).mp hadj_uw with rfl | rfl | rfl
      · exact hu_ne rfl
      · exact hu1not huS
      · exact hu2not huS
    · have hNw_ge4 : 4 ≤ Nw.card := by omega
      rcases (not_isRemovableEdge_iff_exists_blocking_tightSet hmin.1 hadj_u0_w).mp (hmin.2 u₀ w) with
        ⟨S, hblk⟩
      have hbd := card_blocking_tightSet_le_of_degW_ge hblk hNw_ge4
      exact ⟨S, hblk.1, hblk.2.1, by omega, hblk.2.2⟩
  -- Choose S_w for each w ∈ Nu0 and map w ↦ nbrs G S_w \ Nu0 ⊆ W \ Nu0.
  let Sw : W → Finset U := fun w ↦
    if h : w ∈ Nu0 then Classical.choose (hex_tight w h) else ∅
  have hSw : ∀ w (hw : w ∈ Nu0), IsTightSet G (Sw w) ∧ u₀ ∈ Sw w ∧
      (Sw w).card + 3 ≤ Fintype.card U ∧ ∀ u ∈ Sw w, u ≠ u₀ → ¬ G.adj u w := by
    intro w hw
    simp only [Sw, hw, dite_true]
    exact Classical.choose_spec (hex_tight w hw)
  let f : W → Finset W := fun w ↦ nbrs G (Sw w) \ Nu0
  -- Key antichain property: for distinct w₁, w₂ ∈ Nu0, ¬ (f w₁ ⊆ f w₂).
  have hnot_sub : ∀ w₁ ∈ Nu0, ∀ w₂ ∈ Nu0, w₁ ≠ w₂ → ¬ (f w₁ ⊆ f w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne hsub_f
    rcases hSw w₁ hw₁ with ⟨hS1, hu0_1, hcard1, hblk1⟩
    rcases hSw w₂ hw₂ with ⟨hS2, hu0_2, hcard2, hblk2⟩
    have hNu0_sub1 : Nu0 ⊆ nbrs G (Sw w₁) := fun w' hw' ↦
      mem_nbrs.mpr ⟨u₀, hu0_1, (Finset.mem_filter.mp hw').2⟩
    have hNu0_sub2 : Nu0 ⊆ nbrs G (Sw w₂) := fun w' hw' ↦
      mem_nbrs.mpr ⟨u₀, hu0_2, (Finset.mem_filter.mp hw').2⟩
    have hN1_sub_N2 : nbrs G (Sw w₁) ⊆ nbrs G (Sw w₂) := by
      intro w' hw'
      by_cases hmem : w' ∈ Nu0
      · exact hNu0_sub2 hmem
      · exact (Finset.mem_sdiff.mp (hsub_f (Finset.mem_sdiff.mpr ⟨hw', hmem⟩))).1
    have hNunion : nbrs G (Sw w₁ ∪ Sw w₂) = nbrs G (Sw w₂) := by
      ext w'
      simp only [mem_nbrs, Finset.mem_union]
      constructor
      · rintro ⟨u, hu1 | hu2, hadj⟩
        · exact mem_nbrs.mp (hN1_sub_N2 (mem_nbrs.mpr ⟨u, hu1, hadj⟩))
        · exact ⟨u, hu2, hadj⟩
      · rintro ⟨u, hu2, hadj⟩
        exact ⟨u, Or.inr hu2, hadj⟩
    -- W \ nbrs G (Sw w₂) is nonempty, so |Sw w₁ ∪ Sw w₂| ≤ |U| - 3.
    have hN2_lt : (nbrs G (Sw w₂)).card < Fintype.card W := by
      rw [hS2.2.2, ← hUW]; omega
    have hcomp_pos : 0 < (Finset.univ \ nbrs G (Sw w₂)).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    rcases Finset.card_pos.mp hcomp_pos with ⟨w', hw'⟩
    have hw'_notN2 : w' ∉ nbrs G (Sw w₂) := (Finset.mem_sdiff.mp hw').2
    have hNw'_sub : Finset.univ.filter (fun u : U ↦ G.adj u w') ⊆ Finset.univ \ (Sw w₁ ∪ Sw w₂) := by
      intro u hu
      have hadj : G.adj u w' := (Finset.mem_filter.mp hu).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huU ↦ hw'_notN2 ?_⟩
      rw [← hNunion, mem_nbrs]; exact ⟨u, huU, hadj⟩
    have hUnion_le : (Sw w₁ ∪ Sw w₂).card + 3 ≤ Fintype.card U := by
      have h3 := hdegW_ge3 w'
      have hle := Finset.card_le_card hNw'_sub
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hle
      have hsub_u : (Sw w₁ ∪ Sw w₂).card ≤ Fintype.card U := Finset.card_le_univ _
      omega
    -- Apply brace property to Sw w₁ ∪ Sw w₂ to deduce Sw w₁ ⊆ Sw w₂.
    have hbr_union := hmin.1.2 (Sw w₁ ∪ Sw w₂)
      ⟨u₀, Finset.mem_union_left _ hu0_1⟩ (by omega)
    change (Sw w₁ ∪ Sw w₂).card + 2 ≤ (nbrs G (Sw w₁ ∪ Sw w₂)).card at hbr_union
    rw [hNunion, hS2.2.2] at hbr_union
    have hS1_sub_S2 : Sw w₁ ⊆ Sw w₂ := by
      have heq : Sw w₂ = Sw w₁ ∪ Sw w₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      rw [heq]; exact Finset.subset_union_left
    -- Now S' = (Sw w₁).erase u₀ contradicts the brace property.
    let S' : Finset U := (Sw w₁).erase u₀
    have hN1_ge4 : 4 ≤ (nbrs G (Sw w₁)).card := by
      have := Finset.card_le_card hNu0_sub1; omega
    have hS1_ge2 : 2 ≤ (Sw w₁).card := by have := hS1.2.2; omega
    have hS'_card : S'.card + 1 = (Sw w₁).card := by
      rw [Finset.card_erase_of_mem hu0_1]; omega
    have hS'_nonempty : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hNS'_sub : nbrs G S' ⊆ ((nbrs G (Sw w₁)).erase w₁).erase w₂ := by
      intro w'' hw''
      rcases mem_nbrs.mp hw'' with ⟨u, huS', hadj⟩
      have hu_ne : u ≠ u₀ := (Finset.mem_erase.mp huS').1
      have hu1 : u ∈ Sw w₁ := (Finset.mem_erase.mp huS').2
      have hu2 : u ∈ Sw w₂ := hS1_sub_S2 hu1
      have hw''_ne1 : w'' ≠ w₁ := fun heq ↦ hblk1 u hu1 hu_ne (heq ▸ hadj)
      have hw''_ne2 : w'' ≠ w₂ := fun heq ↦ hblk2 u hu2 hu_ne (heq ▸ hadj)
      have hw''_N1 : w'' ∈ nbrs G (Sw w₁) := mem_nbrs.mpr ⟨u, hu1, hadj⟩
      exact Finset.mem_erase.mpr ⟨hw''_ne2, Finset.mem_erase.mpr ⟨hw''_ne1, hw''_N1⟩⟩
    have hw₁_N1 : w₁ ∈ nbrs G (Sw w₁) := hNu0_sub1 hw₁
    have hw₂_N1 : w₂ ∈ (nbrs G (Sw w₁)).erase w₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, hNu0_sub1 hw₂⟩
    have hbr_S' := hmin.1.2 S' hS'_nonempty (by omega)
    change S'.card + 2 ≤ (nbrs G S').card at hbr_S'
    have hle_S' := Finset.card_le_card hNS'_sub
    rw [Finset.card_erase_of_mem hw₂_N1, Finset.card_erase_of_mem hw₁_N1, hS1.2.2] at hle_S'
    omega
  -- Hence 𝒜 = Nu0.image f is an antichain of subsets of R = W \ Nu0 with |𝒜| = |Nu0|.
  let R : Finset W := Finset.univ \ Nu0
  let 𝒜 : Finset (Finset W) := Nu0.image f
  have hf_inj : Set.InjOn f (Nu0 : Set W) := by
    intro w₁ hw₁ w₂ hw₂ heq
    by_contra hne
    exact hnot_sub w₁ hw₁ w₂ hw₂ hne (heq ▸ Finset.Subset.refl _)
  have h𝒜_card : 𝒜.card = Nu0.card := Finset.card_image_of_injOn hf_inj
  have h𝒜_sub : ∀ A ∈ 𝒜, A ⊆ R := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨w, _, rfl⟩
    intro w' hw'
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w', (Finset.mem_sdiff.mp hw').2⟩
  have h𝒜_anti : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → ¬ (A ⊆ B) := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨w₂, hw₂, rfl⟩
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (congrArg f h)
    exact hnot_sub w₁ hw₁ w₂ hw₂ hw_ne
  have hsperner_le := card_le_choose_middle_of_antichain R 𝒜 h𝒜_sub h𝒜_anti
  have hR_card : R.card = Fintype.card U - Nu0.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← hUW]
  rw [h𝒜_card, hR_card] at hsperner_le
  exact absurd hsperner_le (not_le.mpr hsperner)

/-- **Sperner antichain degree-blocking thin-edge theorem (U-side, all |U| ≥ 5):**
In any brace-minimal bipartite brace G with 5 ≤ |U|, if u₀ ∈ U has degree d ≥ 4 satisfying
(|U| - d).choose ((|U| - d) / 2) < d, then u₀ is incident to a thin edge of G. -/
theorem exists_thinEdge_of_isBraceMinimal_of_sperner_degU {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : 5 ≤ Fintype.card U) {u₀ : U}
    (hd4 : letI := G.decAdj; 4 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card)
    (hsperner : letI := G.decAdj;
      let d := (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card
      (Fintype.card U - d).choose ((Fintype.card U - d) / 2) < d) :
    ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  rcases exists_degThreeW_no_small_tight_of_sperner_degU hmin h5 hd4 hsperner with
    ⟨w₀, u₁, u₂, hdeg, hno⟩
  exact ⟨w₀, isThinEdge_of_hasDegThreeW_of_no_small_tight hmin.1 hdeg hno⟩

/-- **Sperner antichain degree-blocking thin-edge theorem (W-side, all |U| ≥ 5):**
Dual of exists_thinEdge_of_isBraceMinimal_of_sperner_degU for a vertex w₀ ∈ W. -/
theorem exists_thinEdge_of_isBraceMinimal_of_sperner_degW {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : 5 ≤ Fintype.card U) {w₀ : W}
    (hd4 : letI := G.decAdj; 4 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card)
    (hsperner : letI := G.decAdj;
      let d := (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card
      (Fintype.card U - d).choose ((Fintype.card U - d) / 2) < d) :
    ∃ u₀ : U, IsThinEdge G u₀ w₀ := by
  have hW5 : 5 ≤ Fintype.card W := by rw [← hmin.1.1]; exact h5
  have hsperner' : letI := G.dual.decAdj;
      let d := (Finset.univ.filter (fun u : U ↦ G.dual.adj w₀ u)).card
      (Fintype.card W - d).choose ((Fintype.card W - d) / 2) < d := by
    rw [← hmin.1.1]; exact hsperner
  rcases exists_degThreeW_no_small_tight_of_sperner_degU (isBraceMinimal_dual.mp hmin) hW5 hd4 hsperner' with
    ⟨u₀, w₁, w₂, hdeg, hno⟩
  exact ⟨u₀, isThinEdge_of_hasDegThreeU_of_no_small_tight hmin.1 hdeg hno⟩

/-- **Unconditional thin-edge existence for degree |U| - 2 in U (all 6 ≤ |U|):** -/
theorem exists_thinEdge_of_isBraceMinimal_of_degU_eq_sub_two {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h6 : 6 ≤ Fintype.card U) {u₀ : U}
    (hu0 : letI := G.decAdj;
      (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = Fintype.card U - 2) :
    ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  refine exists_thinEdge_of_isBraceMinimal_of_sperner_degU hmin (by omega) (by omega) ?_
  dsimp only
  rw [hu0]
  have hsub : Fintype.card U - (Fintype.card U - 2) = 2 := by omega
  rw [hsub]
  have hch : Nat.choose 2 (2 / 2) = 2 := by decide
  rw [hch]; omega

/-- **Unconditional thin-edge existence for degree |U| - 2 in W (all 6 ≤ |U|):** -/
theorem exists_thinEdge_of_isBraceMinimal_of_degW_eq_sub_two {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h6 : 6 ≤ Fintype.card U) {w₀ : W}
    (hw0 : letI := G.decAdj;
      (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = Fintype.card U - 2) :
    ∃ u₀ : U, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  refine exists_thinEdge_of_isBraceMinimal_of_sperner_degW hmin (by omega) (by omega) ?_
  dsimp only
  rw [hw0]
  have hsub : Fintype.card U - (Fintype.card U - 2) = 2 := by omega
  rw [hsub]
  have hch : Nat.choose 2 (2 / 2) = 2 := by decide
  rw [hch]; omega

/-- **Unconditional thin-edge existence for degree |U| - 3 in U (all 7 ≤ |U|):** -/
theorem exists_thinEdge_of_isBraceMinimal_of_degU_eq_sub_three {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h7 : 7 ≤ Fintype.card U) {u₀ : U}
    (hu0 : letI := G.decAdj;
      (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = Fintype.card U - 3) :
    ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  refine exists_thinEdge_of_isBraceMinimal_of_sperner_degU hmin (by omega) (by omega) ?_
  dsimp only
  rw [hu0]
  have hsub : Fintype.card U - (Fintype.card U - 3) = 3 := by omega
  rw [hsub]
  have hch : Nat.choose 3 (3 / 2) = 3 := by decide
  rw [hch]; omega

/-- **Unconditional thin-edge existence for degree |U| - 3 in W (all 7 ≤ |U|):** -/
theorem exists_thinEdge_of_isBraceMinimal_of_degW_eq_sub_three {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h7 : 7 ≤ Fintype.card U) {w₀ : W}
    (hw0 : letI := G.decAdj;
      (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = Fintype.card U - 3) :
    ∃ u₀ : U, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  refine exists_thinEdge_of_isBraceMinimal_of_sperner_degW hmin (by omega) (by omega) ?_
  dsimp only
  rw [hw0]
  have hsub : Fintype.card U - (Fintype.card U - 3) = 3 := by omega
  rw [hsub]
  have hch : Nat.choose 3 (3 / 2) = 3 := by decide
  rw [hch]; omega

/-- **Combined all-n ≥ 6 dichotomy for brace-minimal braces with max degree ≥ |U| - 2:** -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_sub_two {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h6 : 6 ≤ Fintype.card U)
    (hdeg : letI := G.decAdj;
      (∃ u : U, Fintype.card U - 2 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card) ∨
      (∃ w : W, Fintype.card U - 2 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card)) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  have hUW := hmin.1.1
  rcases hdeg with ⟨u, hu⟩ | ⟨w, hw⟩
  · by_cases hge1 : Fintype.card U - 1 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card
    · exact mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_pred hmin (by omega)
        (Or.inl ⟨u, by omega⟩)
    · rcases exists_thinEdge_of_isBraceMinimal_of_degU_eq_sub_two hmin h6 (u₀ := u) (by omega) with ⟨w₀, hw₀⟩
      exact Or.inr ⟨u, w₀, hw₀⟩
  · by_cases hge1 : Fintype.card U - 1 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card
    · exact mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_pred hmin (by omega)
        (Or.inr ⟨w, by omega⟩)
    · rcases exists_thinEdge_of_isBraceMinimal_of_degW_eq_sub_two hmin h6 (w₀ := w) (by omega) with ⟨u₀, hu₀⟩
      exact Or.inr ⟨u₀, w, hu₀⟩

/-- **Combined all-n ≥ 7 dichotomy for brace-minimal braces with max degree ≥ |U| - 3:** -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_sub_three {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h7 : 7 ≤ Fintype.card U)
    (hdeg : letI := G.decAdj;
      (∃ u : U, Fintype.card U - 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card) ∨
      (∃ w : W, Fintype.card U - 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card)) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  rcases hdeg with ⟨u, hu⟩ | ⟨w, hw⟩
  · by_cases hge2 : Fintype.card U - 2 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card
    · exact mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_sub_two hmin (by omega)
        (Or.inl ⟨u, hge2⟩)
    · rcases exists_thinEdge_of_isBraceMinimal_of_degU_eq_sub_three hmin h7 (u₀ := u) (by omega) with ⟨w₀, hw₀⟩
      exact Or.inr ⟨u, w₀, hw₀⟩
  · by_cases hge2 : Fintype.card U - 2 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card
    · exact mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_sub_two hmin (by omega)
        (Or.inr ⟨w, hge2⟩)
    · rcases exists_thinEdge_of_isBraceMinimal_of_degW_eq_sub_three hmin h7 (w₀ := w) (by omega) with ⟨u₀, hu₀⟩
      exact Or.inr ⟨u₀, w, hu₀⟩

/-- **General Sperner-regime dichotomy for brace-minimal braces (5 ≤ |U|):** -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_sperner {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h5 : 5 ≤ Fintype.card U)
    (hdeg : letI := G.decAdj;
      (∃ u : U, let d := (Finset.univ.filter (fun w : W ↦ G.adj u w)).card
        4 ≤ d ∧ (Fintype.card U - d).choose ((Fintype.card U - d) / 2) < d) ∨
      (∃ w : W, let d := (Finset.univ.filter (fun u : U ↦ G.adj u w)).card
        4 ≤ d ∧ (Fintype.card U - d).choose ((Fintype.card U - d) / 2) < d)) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  rcases hdeg with ⟨u, hd4, hs⟩ | ⟨w, hd4, hs⟩
  · rcases exists_thinEdge_of_isBraceMinimal_of_sperner_degU hmin h5 hd4 hs with ⟨w₀, hw₀⟩
    exact Or.inr ⟨u, w₀, hw₀⟩
  · rcases exists_thinEdge_of_isBraceMinimal_of_sperner_degW hmin h5 hd4 hs with ⟨u₀, hu₀⟩
    exact Or.inr ⟨u₀, w, hu₀⟩

/-- **Reduction of McCuaigMinimalThinEdgeDichotomy at |U| = 7 to 3-regular (cubic) braces:**
Every brace-minimal bipartite brace with |U| = 7 is either a McCuaig primitive brace, has a
thin edge, or is 3-regular on both sides. -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_card_seven_or_cubic {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h7 : Fintype.card U = 7) :
    IsMcCuaigPrimitiveBrace G ∨
      (∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀) ∨
      (letI := G.decAdj;
        (∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3) ∧
        (∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3)) := by
  let _ := G.decAdj
  have hW7 : Fintype.card W = 7 := by rw [← hmin.1.1, h7]
  have hdegU_ge3 : ∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
    intro u
    have h := hmin.1.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
    have heq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
        Finset.univ.filter (fun w : W ↦ G.adj u w) := by ext w; simp
    rw [heq] at h; simpa using h
  have hdegW_ge3 : ∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
    intro w
    have h := (isBrace_dual hmin.1).2 {w} (Finset.singleton_nonempty w) (by simp; omega)
    have heq : (Finset.univ.filter (fun u : U ↦ ∃ y ∈ ({w} : Finset W), G.dual.adj y u)) =
        Finset.univ.filter (fun u : U ↦ G.adj u w) := by ext u; simp [BipGraph.dual]
    rw [heq] at h; simpa using h
  by_cases hhigh : (∃ u : U, 4 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card) ∨
      (∃ w : W, 4 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card)
  · have hge3 : (∃ u : U, Fintype.card U - 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card) ∨
        (∃ w : W, Fintype.card U - 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card) := by
      rw [h7]; exact hhigh
    rcases mcCuaigMinimalThinEdgeDichotomy_of_exists_deg_ge_sub_three hmin (by omega) hge3 with hp | ht
    · exact Or.inl hp
    · exact Or.inr (Or.inl ht)
  · push Not at hhigh
    refine Or.inr (Or.inr ⟨fun u ↦ ?_, fun w ↦ ?_⟩)
    · have := hdegU_ge3 u; have := hhigh.1 u; omega
    · have := hdegW_ge3 w; have := hhigh.2 w; omega


/-! ### 19. D3-10: Complete Thin-Edge Dichotomy at |U| = 7 -/

/-- Local obstruction criterion for double bicontraction on a 3-regular bipartite brace
with |U| = 7: an edge (u₀, w₀) with N(w₀) = {u₀, u₁, u₂} and N(u₀) = {w₀, w₁, w₂}
is thin unless one of three explicit small obstructions occurs (a common neighbor of w₁, w₂
outside {u₀, u₁, u₂}; a tight pair {x, y} outside {u₀, u₁, u₂} whose 4-element neighborhood
contains w₁, w₂; or a common neighbor of u₁, u₂ outside {w₀, w₁, w₂}). -/
private lemma isThinEdge_of_cubic_card_seven_crit {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h7 : Fintype.card U = 7)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3)
    {u₀ u₁ u₂ : U} {w₀ w₁ w₂ : W}
    (hdegW0 : HasDegThreeW G w₀ u₀ u₁ u₂)
    (hdegU0 : HasDegThreeU G u₀ w₀ w₁ w₂)
    (hA : ¬ ∃ x : U, x ≠ u₀ ∧ x ≠ u₁ ∧ x ≠ u₂ ∧ G.adj x w₁ ∧ G.adj x w₂)
    (hB : ¬ ∃ x y : U, x ≠ y ∧ x ≠ u₀ ∧ x ≠ u₁ ∧ x ≠ u₂ ∧ y ≠ u₀ ∧ y ≠ u₁ ∧ y ≠ u₂ ∧
      (nbrs G {x, y}).card = 4 ∧ w₁ ∈ nbrs G {x, y} ∧ w₂ ∈ nbrs G {x, y})
    (hC : ¬ ∃ w' : W, w' ≠ w₀ ∧ w' ≠ w₁ ∧ w' ≠ w₂ ∧ G.adj u₁ w' ∧ G.adj u₂ w') :
    IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  have hW7 : Fintype.card W = 7 := by rw [← hb.1, h7]
  refine isThinEdge_of_hasDegThree_both hb hdegW0 hdegU0 ?_ ?_
  · rintro ⟨S, hS, hu0, hu1, hu2, hw1, hw2, hScard⟩
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hS.1
    have hSle3 : S.card ≤ 3 := by omega
    by_cases hS1 : S.card = 1
    · rcases Finset.card_eq_one.mp hS1 with ⟨x, rfl⟩
      have hx0 : x ≠ u₀ := fun h ↦ hu0 (by simp [h])
      have hx1 : x ≠ u₁ := fun h ↦ hu1 (by simp [h])
      have hx2 : x ≠ u₂ := fun h ↦ hu2 (by simp [h])
      have hxw1 : G.adj x w₁ := by
        rcases mem_nbrs.mp hw1 with ⟨a, ha, hadj⟩
        simp only [Finset.mem_singleton] at ha; rwa [← ha]
      have hxw2 : G.adj x w₂ := by
        rcases mem_nbrs.mp hw2 with ⟨a, ha, hadj⟩
        simp only [Finset.mem_singleton] at ha; rwa [← ha]
      exact hA ⟨x, hx0, hx1, hx2, hxw1, hxw2⟩
    · by_cases hS2 : S.card = 2
      · rcases Finset.card_eq_two.mp hS2 with ⟨x, y, hxy, rfl⟩
        have hx0 : x ≠ u₀ := fun h ↦ hu0 (by simp [h])
        have hx1 : x ≠ u₁ := fun h ↦ hu1 (by simp [h])
        have hx2 : x ≠ u₂ := fun h ↦ hu2 (by simp [h])
        have hy0 : y ≠ u₀ := fun h ↦ hu0 (by simp [h])
        have hy1 : y ≠ u₁ := fun h ↦ hu1 (by simp [h])
        have hy2 : y ≠ u₂ := fun h ↦ hu2 (by simp [h])
        have hN4 : (nbrs G {x, y}).card = 4 := by
          have h2 : ({x, y} : Finset U).card = 2 := by rw [Finset.card_pair hxy]
          have := hS.2.2; omega
        exact hB ⟨x, y, hxy, hx0, hx1, hx2, hy0, hy1, hy2, hN4, hw1, hw2⟩
      · have hS3 : S.card = 3 := by omega
        have hN5 : (nbrs G S).card = 5 := by have := hS.2.2; omega
        have hw0_notN : w₀ ∉ nbrs G S := by
          intro hmem
          rcases mem_nbrs.mp hmem with ⟨u, huS, hadj⟩
          rcases (hdegW0.2.2.2 u).mp hadj with rfl | rfl | rfl
          · exact hu0 huS
          · exact hu1 huS
          · exact hu2 huS
        have hcomp_card : (Finset.univ \ nbrs G S).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW7, hN5]
        have hw0_in_comp : w₀ ∈ Finset.univ \ nbrs G S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw0_notN⟩
        have herase_card : ((Finset.univ \ nbrs G S).erase w₀).card = 1 := by
          rw [Finset.card_erase_of_mem hw0_in_comp, hcomp_card]
        rcases Finset.card_eq_one.mp herase_card with ⟨w', hw'_eq⟩
        have hw'_mem : w' ∈ (Finset.univ \ nbrs G S).erase w₀ := by
          rw [hw'_eq]; exact Finset.mem_singleton_self w'
        have hw'0 : w' ≠ w₀ := (Finset.mem_erase.mp hw'_mem).1
        have hw'_notN : w' ∉ nbrs G S := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw'_mem).2).2
        have hw'1 : w' ≠ w₁ := fun h ↦ hw'_notN (h ▸ hw1)
        have hw'2 : w' ≠ w₂ := fun h ↦ hw'_notN (h ▸ hw2)
        have hu0_not_w' : ¬ G.adj u₀ w' := by
          intro hadj
          rcases (hdegU0.2.2.2 w').mp hadj with rfl | rfl | rfl
          · exact hw'0 rfl
          · exact hw'1 rfl
          · exact hw'2 rfl
        have hNw'_sub : Finset.univ.filter (fun u : U ↦ G.adj u w') ⊆
            Finset.univ \ insert u₀ S := by
          intro u hu
          have hadj : G.adj u w' := (Finset.mem_filter.mp hu).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hmem ↦ ?_⟩
          rcases Finset.mem_insert.mp hmem with rfl | huS
          · exact hu0_not_w' hadj
          · exact hw'_notN (mem_nbrs.mpr ⟨u, huS, hadj⟩)
        have hcompU_card : (Finset.univ \ insert u₀ S).card = 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h7,
              Finset.card_insert_of_notMem hu0, hS3]
        have hNw'_eq : Finset.univ.filter (fun u : U ↦ G.adj u w') =
            Finset.univ \ insert u₀ S :=
          Finset.eq_of_subset_of_card_le hNw'_sub (by rw [hdegW w', hcompU_card])
        have hu1_in : u₁ ∈ Finset.univ.filter (fun u : U ↦ G.adj u w') := by
          rw [hNw'_eq]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₁, fun hmem ↦ ?_⟩
          rcases Finset.mem_insert.mp hmem with h | h
          · exact hdegW0.1 h.symm
          · exact hu1 h
        have hu2_in : u₂ ∈ Finset.univ.filter (fun u : U ↦ G.adj u w') := by
          rw [hNw'_eq]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₂, fun hmem ↦ ?_⟩
          rcases Finset.mem_insert.mp hmem with h | h
          · exact hdegW0.2.1 h.symm
          · exact hu2 h
        exact hC ⟨w', hw'0, hw'1, hw'2, (Finset.mem_filter.mp hu1_in).2,
          (Finset.mem_filter.mp hu2_in).2⟩
  · -- hno2 is impossible in any brace whenever u₀ has degree 3:
    -- N(u₀) = {w₀, w₁, w₂} ⊆ nbrs G S forces nbrs G (insert u₀ S) = nbrs G S.
    rintro ⟨S, hS, hu0, hu1, _, hw1, hw2, hScard⟩
    have hw0_in : w₀ ∈ nbrs G S :=
      mem_nbrs.mpr ⟨u₁, hu1, (hdegW0.2.2.2 u₁).mpr (Or.inr (Or.inl rfl))⟩
    have hnbrs_eq : nbrs G (insert u₀ S) = nbrs G S := by
      ext w
      simp only [mem_nbrs, Finset.mem_insert]
      constructor
      · rintro ⟨u, rfl | huS, hadj⟩
        · rcases (hdegU0.2.2.2 w).mp hadj with rfl | rfl | rfl
          · exact mem_nbrs.mp hw0_in
          · exact mem_nbrs.mp hw1
          · exact mem_nbrs.mp hw2
        · exact ⟨u, huS, hadj⟩
      · rintro ⟨u, huS, hadj⟩
        exact ⟨u, Or.inr huS, hadj⟩
    have hbr := hb.2 (insert u₀ S) (Finset.insert_nonempty u₀ S)
      (by rw [Finset.card_insert_of_notMem hu0]; omega)
    have hcard_ins : (insert u₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hu0
    have hS_tight : (nbrs G S).card = S.card + 2 := hS.2.2
    change (insert u₀ S).card + 2 ≤ (nbrs G (insert u₀ S)).card at hbr
    rw [hnbrs_eq, hcard_ins, hS_tight] at hbr
    omega

/-- Helper for 3-regular braces at |U| = 7: on a 4-cycle (u₀, w₀, u₁, w₁) with distinct
third neighbors u₂, u₃ (of w₀, w₁) and w₂, w₃ (of u₀, u₁), if neither cross-edge
(u₃, w₂) nor (u₂, w₃) is present, then at least one of the opposite edges (u₀, w₀), (u₁, w₁)
is thin. -/
private lemma exists_thinEdge_of_cubic_card_seven_fourCycle_clean {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h7 : Fintype.card U = 7)
    (hdegU : letI := G.decAdj; ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3)
    {u₀ u₁ u₂ u₃ : U} {w₀ w₁ w₂ w₃ : W}
    (hu23 : u₂ ≠ u₃) (hw23 : w₂ ≠ w₃)
    (hdegW0 : HasDegThreeW G w₀ u₀ u₁ u₂)
    (hdegW1 : HasDegThreeW G w₁ u₀ u₁ u₃)
    (hdegU0 : HasDegThreeU G u₀ w₀ w₁ w₂)
    (hdegU1 : HasDegThreeU G u₁ w₀ w₁ w₃)
    (hno32 : ¬ G.adj u₃ w₂) (hno23 : ¬ G.adj u₂ w₃) :
    IsThinEdge G u₀ w₀ ∨ IsThinEdge G u₁ w₁ := by
  let _ := G.decAdj
  have hW7 : Fintype.card W = 7 := by rw [← hb.1, h7]
  have hu01 : u₀ ≠ u₁ := hdegW0.1
  have hu02 : u₀ ≠ u₂ := hdegW0.2.1
  have hu12 : u₁ ≠ u₂ := hdegW0.2.2.1
  have hu03 : u₀ ≠ u₃ := hdegW1.2.1
  have hu13 : u₁ ≠ u₃ := hdegW1.2.2.1
  have hw01 : w₀ ≠ w₁ := hdegU0.1
  have hw02 : w₀ ≠ w₂ := hdegU0.2.1
  have hw12 : w₁ ≠ w₂ := hdegU0.2.2.1
  have hw03 : w₀ ≠ w₃ := hdegU1.2.1
  have hw13 : w₁ ≠ w₃ := hdegU1.2.2.1
  have hadj02 : G.adj u₀ w₂ := (hdegU0.2.2.2 w₂).mpr (Or.inr (Or.inr rfl))
  have hadj13 : G.adj u₁ w₃ := (hdegU1.2.2.2 w₃).mpr (Or.inr (Or.inr rfl))
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hnot0, hnot1⟩
  have extract_obst : ∀ (a₀ a₁ a₂ a₃ : U) (b₀ b₁ b₂ b₃ : W),
      HasDegThreeW G b₀ a₀ a₁ a₂ → HasDegThreeW G b₁ a₀ a₁ a₃ →
      HasDegThreeU G a₀ b₀ b₁ b₂ → HasDegThreeU G a₁ b₀ b₁ b₃ →
      ¬ G.adj a₃ b₂ → ¬ G.adj a₂ b₃ → ¬ IsThinEdge G a₀ b₀ →
      ∃ (y : U) (A : Finset W),
        y ≠ a₀ ∧ y ≠ a₁ ∧ y ≠ a₂ ∧ y ≠ a₃ ∧
        G.adj y b₂ ∧ A.card = 2 ∧
        b₀ ∉ A ∧ b₁ ∉ A ∧ b₂ ∉ A ∧
        (Finset.univ.filter (fun w : W ↦ G.adj a₃ w)) = insert b₁ A ∧
        (Finset.univ.filter (fun w : W ↦ G.adj y w)) = insert b₂ A := by
    intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ hdW0 hdW1 hdU0 hdU1 h32 h23 hnot
    have hA_ok : ¬ ∃ x : U, x ≠ a₀ ∧ x ≠ a₁ ∧ x ≠ a₂ ∧ G.adj x b₁ ∧ G.adj x b₂ := by
      rintro ⟨x, hx0, hx1, _, hxb1, hxb2⟩
      rcases (hdW1.2.2.2 x).mp hxb1 with rfl | rfl | rfl
      · exact hx0 rfl
      · exact hx1 rfl
      · exact h32 hxb2
    have hC_ok : ¬ ∃ w' : W, w' ≠ b₀ ∧ w' ≠ b₁ ∧ w' ≠ b₂ ∧ G.adj a₁ w' ∧ G.adj a₂ w' := by
      rintro ⟨w', hw'0, hw'1, _, ha1w', ha2w'⟩
      rcases (hdU1.2.2.2 w').mp ha1w' with rfl | rfl | rfl
      · exact hw'0 rfl
      · exact hw'1 rfl
      · exact h23 ha2w'
    have hB_fail : ∃ x y : U, x ≠ y ∧ x ≠ a₀ ∧ x ≠ a₁ ∧ x ≠ a₂ ∧ y ≠ a₀ ∧ y ≠ a₁ ∧ y ≠ a₂ ∧
        (nbrs G {x, y}).card = 4 ∧ b₁ ∈ nbrs G {x, y} ∧ b₂ ∈ nbrs G {x, y} := by
      by_contra hB_ok
      exact hnot (isThinEdge_of_cubic_card_seven_crit hb h7 hdegW hdW0 hdU0 hA_ok hB_ok hC_ok)
    rcases hB_fail with ⟨x, y, hxy, hx0, hx1, hx2, hy0, hy1, hy2, hN4, hb1_in, hb2_in⟩
    have hmem_a3 : x = a₃ ∨ y = a₃ := by
      rcases mem_nbrs.mp hb1_in with ⟨u, hu, hadj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases (hdW1.2.2.2 u).mp hadj with rfl | rfl | rfl
      · rcases hu with h | h
        · exact (hx0 h.symm).elim
        · exact (hy0 h.symm).elim
      · rcases hu with h | h
        · exact (hx1 h.symm).elim
        · exact (hy1 h.symm).elim
      · exact hu.imp Eq.symm Eq.symm
    have hex_y : ∃ y' : U, y' ≠ a₀ ∧ y' ≠ a₁ ∧ y' ≠ a₂ ∧ y' ≠ a₃ ∧
        (nbrs G {a₃, y'}).card = 4 ∧ b₂ ∈ nbrs G {a₃, y'} := by
      rcases hmem_a3 with rfl | rfl
      · exact ⟨y, hy0, hy1, hy2, hxy.symm, hN4, hb2_in⟩
      · have hpair : ({x, y} : Finset U) = {y, x} := Finset.pair_comm x y
        rw [hpair] at hN4 hb2_in
        exact ⟨x, hx0, hx1, hx2, hxy, hN4, hb2_in⟩
    rcases hex_y with ⟨y', hy'0, hy'1, hy'2, hy'3, hN4', hb2_in'⟩
    have hy'b2 : G.adj y' b₂ := by
      rcases mem_nbrs.mp hb2_in' with ⟨u, hu, hadj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (h32 hadj).elim
      · exact hadj
    have hnot_y'b0 : ¬ G.adj y' b₀ := by
      intro hadj
      rcases (hdW0.2.2.2 y').mp hadj with rfl | rfl | rfl
      · exact hy'0 rfl
      · exact hy'1 rfl
      · exact hy'2 rfl
    have hnot_y'b1 : ¬ G.adj y' b₁ := by
      intro hadj
      rcases (hdW1.2.2.2 y').mp hadj with rfl | rfl | rfl
      · exact hy'0 rfl
      · exact hy'1 rfl
      · exact hy'3 rfl
    let Na3 : Finset W := Finset.univ.filter (fun w : W ↦ G.adj a₃ w)
    let Ny' : Finset W := Finset.univ.filter (fun w : W ↦ G.adj y' w)
    let A : Finset W := Na3 ∩ Ny'
    have hunion : Na3 ∪ Ny' = nbrs G {a₃, y'} := by
      ext w
      simp only [Na3, Ny', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_nbrs, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact ⟨a₃, Or.inl rfl, h⟩
        · exact ⟨y', Or.inr rfl, h⟩
      · rintro ⟨u, rfl | rfl, h⟩
        · exact Or.inl h
        · exact Or.inr h
    have hA_card : A.card = 2 := by
      have hci := Finset.card_union_add_card_inter Na3 Ny'
      rw [hunion, hN4', hdegU a₃, hdegU y'] at hci
      dsimp only [A]; omega
    have hb0_notA : b₀ ∉ A := fun h ↦ hnot_y'b0 (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
    have hb1_notA : b₁ ∉ A := fun h ↦ hnot_y'b1 (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
    have hb2_notA : b₂ ∉ A := fun h ↦ h32 (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
    have hNa3_eq : Na3 = insert b₁ A := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwA
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdW1.2.2.2 a₃).mpr (Or.inr (Or.inr rfl))⟩
        · exact (Finset.mem_inter.mp hwA).1
      · rw [Finset.card_insert_of_notMem hb1_notA, hA_card, hdegU a₃]
    have hNy'_eq : Ny' = insert b₂ A := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwA
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'b2⟩
        · exact (Finset.mem_inter.mp hwA).2
      · rw [Finset.card_insert_of_notMem hb2_notA, hA_card, hdegU y']
    exact ⟨y', A, hy'0, hy'1, hy'2, hy'3, hy'b2, hA_card, hb0_notA, hb1_notA, hb2_notA,
      hNa3_eq, hNy'_eq⟩
  rcases extract_obst u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ hdegW0 hdegW1 hdegU0 hdegU1 hno32 hno23 hnot0 with
    ⟨y, A, hy0, hy1, hy2, hy3, hyw2, hA2, hw0_notA, hw1_notA, hw2_notA, hNu3, hNy⟩
  have hdegW1' : HasDegThreeW G w₁ u₁ u₀ u₃ :=
    ⟨hu01.symm, hu13, hu03, fun u ↦ by rw [hdegW1.2.2.2 u]; tauto⟩
  have hdegW0' : HasDegThreeW G w₀ u₁ u₀ u₂ :=
    ⟨hu01.symm, hu12, hu02, fun u ↦ by rw [hdegW0.2.2.2 u]; tauto⟩
  have hdegU1' : HasDegThreeU G u₁ w₁ w₀ w₃ :=
    ⟨hw01.symm, hw13, hw03, fun w ↦ by rw [hdegU1.2.2.2 w]; tauto⟩
  have hdegU0' : HasDegThreeU G u₀ w₁ w₀ w₂ :=
    ⟨hw01.symm, hw12, hw02, fun w ↦ by rw [hdegU0.2.2.2 w]; tauto⟩
  rcases extract_obst u₁ u₀ u₃ u₂ w₁ w₀ w₃ w₂ hdegW1' hdegW0' hdegU1' hdegU0' hno23 hno32 hnot1 with
    ⟨z, B, hz1, hz0, hz3, hz2, hzw3, hB2, hw1_notB, hw0_notB, hw3_notB, hNu2, hNz⟩
  by_cases hyz : y = z
  · -- Subcase y = z: N({u₀, u₁, u₂, u₃, y}) ⊆ {w₀, w₁, w₂} ∪ A has size ≤ 5 < 7, contradicting hb.
    subst hyz
    have hAB_eq : insert w₂ A = insert w₃ B := hNy.symm.trans hNz
    have hw3_inA : w₃ ∈ A := by
      have hmem : w₃ ∈ insert w₂ A := by rw [hAB_eq]; exact Finset.mem_insert_self w₃ B
      rcases Finset.mem_insert.mp hmem with h | h
      · exact (hw23 h.symm).elim
      · exact h
    have hB_sub : B ⊆ insert w₂ A := by
      intro w hw
      rw [hAB_eq]
      exact Finset.mem_insert_of_mem hw
    let S : Finset U := {u₀, u₁, u₂, u₃, y}
    have hScard : S.card = 5 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hy3.symm]
      · simp [hu23, hy2.symm]
      · simp [hu12, hu13, hy1.symm]
      · simp [hu01, hu02, hu03, hy0.symm]
    have hNS_sub : nbrs G S ⊆ ({w₀, w₁, w₂} : Finset W) ∪ A := by
      intro w hw
      rcases mem_nbrs.mp hw with ⟨u, huS, hadj⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl | rfl | rfl
      · rcases (hdegU0.2.2.2 w).mp hadj with rfl | rfl | rfl <;> simp
      · rcases (hdegU1.2.2.2 w).mp hadj with rfl | rfl | rfl
        · simp
        · simp
        · exact Finset.mem_union_right _ hw3_inA
      · have hw_in : w ∈ insert w₀ B := by
          rw [← hNu2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩
        rcases Finset.mem_insert.mp hw_in with rfl | hwB
        · simp
        · rcases Finset.mem_insert.mp (hB_sub hwB) with rfl | hwA
          · simp
          · exact Finset.mem_union_right _ hwA
      · have hw_in : w ∈ insert w₁ A := by
          rw [← hNu3]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩
        rcases Finset.mem_insert.mp hw_in with rfl | hwA
        · simp
        · exact Finset.mem_union_right _ hwA
      · have hw_in : w ∈ insert w₂ A := by
          rw [← hNy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩
        rcases Finset.mem_insert.mp hw_in with rfl | hwA
        · simp
        · exact Finset.mem_union_right _ hwA
    have hbr := hb.2 S (by simp [S]) (by rw [hScard, h7])
    change S.card + 2 ≤ (nbrs G S).card at hbr
    have hle1 : (nbrs G S).card ≤ (({w₀, w₁, w₂} : Finset W) ∪ A).card := Finset.card_le_card hNS_sub
    have hle2 : (({w₀, w₁, w₂} : Finset W) ∪ A).card ≤ ({w₀, w₁, w₂} : Finset W).card + A.card :=
      Finset.card_union_le _ _
    have hle3 : ({w₀, w₁, w₂} : Finset W).card ≤ 3 := by
      calc ({w₀, w₁, w₂} : Finset W).card
          ≤ ({w₁, w₂} : Finset W).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({w₂} : Finset W).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    omega
  · -- Subcase y ≠ z: w₃ ∉ A and w₂ ∉ B (else deg ≥ 4), so A, B ⊆ W \ {w₀, w₁, w₂, w₃} (card 3),
    -- forcing A ∩ B nonempty and a vertex w' of degree ≥ 4 (neighbors u₂, u₃, y, z).
    have hw3_notA : w₃ ∉ A := by
      intro hw3A
      have hu3w3 : G.adj u₃ w₃ := by
        have h : w₃ ∈ Finset.univ.filter (fun w : W ↦ G.adj u₃ w) := by
          rw [hNu3]; exact Finset.mem_insert_of_mem hw3A
        exact (Finset.mem_filter.mp h).2
      have hyw3 : G.adj y w₃ := by
        have h : w₃ ∈ Finset.univ.filter (fun w : W ↦ G.adj y w) := by
          rw [hNy]; exact Finset.mem_insert_of_mem hw3A
        exact (Finset.mem_filter.mp h).2
      have hsub : ({u₁, u₃, y, z} : Finset U) ⊆ Finset.univ.filter (fun u : U ↦ G.adj u w₃) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        rcases hu with rfl | rfl | rfl | rfl
        · exact hadj13
        · exact hu3w3
        · exact hyw3
        · exact hzw3
      have hcard4 : ({u₁, u₃, y, z} : Finset U).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz]
        · simp [hy3.symm, hz3.symm]
        · simp [hu13, hy1.symm, hz1.symm]
      have hle := Finset.card_le_card hsub
      rw [hcard4, hdegW w₃] at hle; omega
    have hw2_notB : w₂ ∉ B := by
      intro hw2B
      have hu2w2 : G.adj u₂ w₂ := by
        have h : w₂ ∈ Finset.univ.filter (fun w : W ↦ G.adj u₂ w) := by
          rw [hNu2]; exact Finset.mem_insert_of_mem hw2B
        exact (Finset.mem_filter.mp h).2
      have hzw2 : G.adj z w₂ := by
        have h : w₂ ∈ Finset.univ.filter (fun w : W ↦ G.adj z w) := by
          rw [hNz]; exact Finset.mem_insert_of_mem hw2B
        exact (Finset.mem_filter.mp h).2
      have hsub : ({u₀, u₂, y, z} : Finset U) ⊆ Finset.univ.filter (fun u : U ↦ G.adj u w₂) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        rcases hu with rfl | rfl | rfl | rfl
        · exact hadj02
        · exact hu2w2
        · exact hyw2
        · exact hzw2
      have hcard4 : ({u₀, u₂, y, z} : Finset U).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz]
        · simp [hy2.symm, hz2.symm]
        · simp [hu02, hy0.symm, hz0.symm]
      have hle := Finset.card_le_card hsub
      rw [hcard4, hdegW w₂] at hle; omega
    let R : Finset W := Finset.univ \ {w₀, w₁, w₂, w₃}
    have hRcard : R.card = 3 := by
      have h4 : ({w₀, w₁, w₂, w₃} : Finset W).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw23]
        · simp [hw12, hw13]
        · simp [hw01, hw02, hw03]
      dsimp only [R]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW7, h4]
    have hA_sub : A ⊆ R := by
      intro w hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hmem ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hw0_notA hw
      · exact hw1_notA hw
      · exact hw2_notA hw
      · exact hw3_notA hw
    have hB_sub : B ⊆ R := by
      intro w hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hmem ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hw0_notB hw
      · exact hw1_notB hw
      · exact hw2_notB hw
      · exact hw3_notB hw
    have hAB_pos : 0 < (A ∩ B).card := by
      have hci := Finset.card_union_add_card_inter A B
      have hle : (A ∪ B).card ≤ R.card := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
      omega
    rcases Finset.card_pos.mp hAB_pos with ⟨w', hw'AB⟩
    have hw'A : w' ∈ A := (Finset.mem_inter.mp hw'AB).1
    have hw'B : w' ∈ B := (Finset.mem_inter.mp hw'AB).2
    have hu3w' : G.adj u₃ w' := by
      have h : w' ∈ Finset.univ.filter (fun w : W ↦ G.adj u₃ w) := by
        rw [hNu3]; exact Finset.mem_insert_of_mem hw'A
      exact (Finset.mem_filter.mp h).2
    have hyw' : G.adj y w' := by
      have h : w' ∈ Finset.univ.filter (fun w : W ↦ G.adj y w) := by
        rw [hNy]; exact Finset.mem_insert_of_mem hw'A
      exact (Finset.mem_filter.mp h).2
    have hu2w' : G.adj u₂ w' := by
      have h : w' ∈ Finset.univ.filter (fun w : W ↦ G.adj u₂ w) := by
        rw [hNu2]; exact Finset.mem_insert_of_mem hw'B
      exact (Finset.mem_filter.mp h).2
    have hzw' : G.adj z w' := by
      have h : w' ∈ Finset.univ.filter (fun w : W ↦ G.adj z w) := by
        rw [hNz]; exact Finset.mem_insert_of_mem hw'B
      exact (Finset.mem_filter.mp h).2
    have hsub : ({u₂, u₃, y, z} : Finset U) ⊆ Finset.univ.filter (fun u : U ↦ G.adj u w') := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      rcases hu with rfl | rfl | rfl | rfl
      · exact hu2w'
      · exact hu3w'
      · exact hyw'
      · exact hzw'
    have hcard4 : ({u₂, u₃, y, z} : Finset U).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyz]
      · simp [hy3.symm, hz3.symm]
      · simp [hu23, hy2.symm, hz2.symm]
    have hle := Finset.card_le_card hsub
    rw [hcard4, hdegW w'] at hle; omega

/-- **Unconditional thin-edge existence for 3-regular (cubic) braces at |U| = 7:**
Every 3-regular bipartite brace G with |U| = 7 has a thin edge (via double bicontraction). -/
theorem exists_thinEdge_of_cubic_card_seven {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h7 : Fintype.card U = 7)
    (hdegU : letI := G.decAdj; ∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card = 3)
    (hdegW : letI := G.decAdj; ∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card = 3) :
    ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  have hW7 : Fintype.card W = 7 := by rw [← hb.1, h7]
  have mkDeg3W : ∀ (w : W) (a b c : U), a ≠ b → a ≠ c → b ≠ c →
      G.adj a w → G.adj b w → G.adj c w → HasDegThreeW G w a b c := by
    intro w a b c hab hac hbc ha hb' hc
    refine ⟨hab, hac, hbc, fun u ↦ ?_⟩
    have hsub : ({a, b, c} : Finset U) ⊆ Finset.univ.filter (fun u' : U ↦ G.adj u' w) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset U).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have heq : ({a, b, c} : Finset U) = Finset.univ.filter (fun u' : U ↦ G.adj u' w) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hdegW w, hcard3])
    have hiff : u ∈ ({a, b, c} : Finset U) ↔ u ∈ Finset.univ.filter (fun u' : U ↦ G.adj u' w) := by
      rw [heq]
    simpa [or_assoc] using hiff.symm
  have mkDeg3U : ∀ (u : U) (a b c : W), a ≠ b → a ≠ c → b ≠ c →
      G.adj u a → G.adj u b → G.adj u c → HasDegThreeU G u a b c := by
    intro u a b c hab hac hbc ha hb' hc
    refine ⟨hab, hac, hbc, fun w ↦ ?_⟩
    have hsub : ({a, b, c} : Finset W) ⊆ Finset.univ.filter (fun w' : W ↦ G.adj u w') := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have heq : ({a, b, c} : Finset W) = Finset.univ.filter (fun w' : W ↦ G.adj u w') :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hdegU u, hcard3])
    have hiff : w ∈ ({a, b, c} : Finset W) ↔ w ∈ Finset.univ.filter (fun w' : W ↦ G.adj u w') := by
      rw [heq]
    simpa [or_assoc] using hiff.symm
  by_cases hc4 : ∃ (u₀ u₁ : U) (w₀ w₁ : W), u₀ ≠ u₁ ∧ w₀ ≠ w₁ ∧
      G.adj u₀ w₀ ∧ G.adj u₀ w₁ ∧ G.adj u₁ w₀ ∧ G.adj u₁ w₁
  · -- Case 1: G has a 4-cycle (u₀, w₀, u₁, w₁).
    rcases hc4 with ⟨u₀, u₁, w₀, w₁, hu01, hw01, hadj00, hadj01, hadj10, hadj11⟩
    have getThirdW : ∀ (w : W) (a b : U), a ≠ b → G.adj a w → G.adj b w →
        ∃ c : U, c ≠ a ∧ c ≠ b ∧ G.adj c w := by
      intro w a b hab ha hb'
      have hcard : (((Finset.univ.filter (fun u : U ↦ G.adj u w)).erase a).erase b).card = 1 := by
        have ha_in : a ∈ Finset.univ.filter (fun u : U ↦ G.adj u w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        have hb_in : b ∈ (Finset.univ.filter (fun u : U ↦ G.adj u w)).erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩⟩
        rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in, hdegW w]
      rcases Finset.card_eq_one.mp hcard with ⟨c, hc_eq⟩
      have hc_in : c ∈ ((Finset.univ.filter (fun u : U ↦ G.adj u w)).erase a).erase b := by
        rw [hc_eq]; exact Finset.mem_singleton_self c
      exact ⟨c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in).2).1,
        (Finset.mem_erase.mp hc_in).1,
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in).2).2).2⟩
    have getThirdU : ∀ (u : U) (a b : W), a ≠ b → G.adj u a → G.adj u b →
        ∃ c : W, c ≠ a ∧ c ≠ b ∧ G.adj u c := by
      intro u a b hab ha hb'
      have hcard : (((Finset.univ.filter (fun w : W ↦ G.adj u w)).erase a).erase b).card = 1 := by
        have ha_in : a ∈ Finset.univ.filter (fun w : W ↦ G.adj u w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        have hb_in : b ∈ (Finset.univ.filter (fun w : W ↦ G.adj u w)).erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩⟩
        rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in, hdegU u]
      rcases Finset.card_eq_one.mp hcard with ⟨c, hc_eq⟩
      have hc_in : c ∈ ((Finset.univ.filter (fun w : W ↦ G.adj u w)).erase a).erase b := by
        rw [hc_eq]; exact Finset.mem_singleton_self c
      exact ⟨c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in).2).1,
        (Finset.mem_erase.mp hc_in).1,
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in).2).2).2⟩
    rcases getThirdW w₀ u₀ u₁ hu01 hadj00 hadj10 with ⟨u₂, hu20, hu21, hadj20⟩
    rcases getThirdW w₁ u₀ u₁ hu01 hadj01 hadj11 with ⟨u₃, hu30, hu31, hadj31⟩
    rcases getThirdU u₀ w₀ w₁ hw01 hadj00 hadj01 with ⟨w₂, hw20, hw21, hadj02⟩
    rcases getThirdU u₁ w₀ w₁ hw01 hadj10 hadj11 with ⟨w₃, hw30, hw31, hadj13⟩
    have hdegW0 : HasDegThreeW G w₀ u₀ u₁ u₂ :=
      mkDeg3W w₀ u₀ u₁ u₂ hu01 hu20.symm hu21.symm hadj00 hadj10 hadj20
    have hdegW1 : HasDegThreeW G w₁ u₀ u₁ u₃ :=
      mkDeg3W w₁ u₀ u₁ u₃ hu01 hu30.symm hu31.symm hadj01 hadj11 hadj31
    have hdegU0 : HasDegThreeU G u₀ w₀ w₁ w₂ :=
      mkDeg3U u₀ w₀ w₁ w₂ hw01 hw20.symm hw21.symm hadj00 hadj01 hadj02
    have hdegU1 : HasDegThreeU G u₁ w₀ w₁ w₃ :=
      mkDeg3U u₁ w₀ w₁ w₃ hw01 hw30.symm hw31.symm hadj10 hadj11 hadj13
    have hw23 : w₂ ≠ w₃ := by
      intro heq; subst heq
      have hsub : nbrs G {u₀, u₁} ⊆ {w₀, w₁, w₂} := by
        intro w hw
        rcases mem_nbrs.mp hw with ⟨u, hu, hadj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · rcases (hdegU0.2.2.2 w).mp hadj with rfl | rfl | rfl <;> simp
        · rcases (hdegU1.2.2.2 w).mp hadj with rfl | rfl | rfl <;> simp
      have hbr := hb.2 {u₀, u₁} (by simp) (by rw [Finset.card_pair hu01, h7]; omega)
      change ({u₀, u₁} : Finset U).card + 2 ≤ (nbrs G {u₀, u₁}).card at hbr
      have hle := Finset.card_le_card hsub
      have h3 : ({w₀, w₁, w₂} : Finset W).card ≤ 3 := by
        calc ({w₀, w₁, w₂} : Finset W).card
            ≤ ({w₁, w₂} : Finset W).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({w₂} : Finset W).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      rw [Finset.card_pair hu01] at hbr; omega
    have hu23 : u₂ ≠ u₃ := by
      intro heq; subst heq
      have hsub : nbrs G.dual {w₀, w₁} ⊆ {u₀, u₁, u₂} := by
        intro u hu
        rcases mem_nbrs.mp hu with ⟨w, hw, hadj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rcases (hdegW0.2.2.2 u).mp hadj with rfl | rfl | rfl <;> simp
        · rcases (hdegW1.2.2.2 u).mp hadj with rfl | rfl | rfl <;> simp
      have hbr := (isBrace_dual hb).2 {w₀, w₁} (by simp) (by rw [Finset.card_pair hw01, hW7]; omega)
      change ({w₀, w₁} : Finset W).card + 2 ≤ (nbrs G.dual {w₀, w₁}).card at hbr
      have hle := Finset.card_le_card hsub
      have h3 : ({u₀, u₁, u₂} : Finset U).card ≤ 3 := by
        calc ({u₀, u₁, u₂} : Finset U).card
            ≤ ({u₁, u₂} : Finset U).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({u₂} : Finset U).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      rw [Finset.card_pair hw01] at hbr; omega
    have hclean : (¬ G.adj u₃ w₂ ∧ ¬ G.adj u₂ w₃) ∨ (¬ G.adj u₂ w₂ ∧ ¬ G.adj u₃ w₃) := by
      by_contra hboth
      push Not at hboth
      have hcard4W : ({w₀, w₁, w₂, w₃} : Finset W).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw23]
        · simp [hw21.symm, hw31.symm]
        · simp [hw01, hw20.symm, hw30.symm]
      have hcard4U : ({u₀, u₁, u₂, u₃} : Finset U).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hu23]
        · simp [hu21.symm, hu31.symm]
        · simp [hu01, hu20.symm, hu30.symm]
      have contraU : ∀ (a : U), a ≠ u₀ → a ≠ u₁ →
          (∀ w : W, G.adj a w → w ∈ ({w₀, w₁, w₂, w₃} : Finset W)) → False := by
        intro a ha0 ha1 hwa
        have hsub : nbrs G {u₀, u₁, a} ⊆ {w₀, w₁, w₂, w₃} := by
          intro w hw
          rcases mem_nbrs.mp hw with ⟨u, hu, hadj⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · rcases (hdegU0.2.2.2 w).mp hadj with rfl | rfl | rfl <;> simp
          · rcases (hdegU1.2.2.2 w).mp hadj with rfl | rfl | rfl <;> simp
          · exact hwa w hadj
        have h3 : ({u₀, u₁, a} : Finset U).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ha1.symm]
          · simp [hu01, ha0.symm]
        have hbr := hb.2 {u₀, u₁, a} (by simp) (by rw [h3, h7]; omega)
        change ({u₀, u₁, a} : Finset U).card + 2 ≤ (nbrs G {u₀, u₁, a}).card at hbr
        have hle := Finset.card_le_card hsub
        rw [h3] at hbr; rw [hcard4W] at hle; omega
      have contraW : ∀ (b : W), b ≠ w₀ → b ≠ w₁ →
          (∀ u : U, G.adj u b → u ∈ ({u₀, u₁, u₂, u₃} : Finset U)) → False := by
        intro b hb0 hb1 hub
        have hsub : nbrs G.dual {w₀, w₁, b} ⊆ {u₀, u₁, u₂, u₃} := by
          intro u hu
          rcases mem_nbrs.mp hu with ⟨w, hw, hadj⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · rcases (hdegW0.2.2.2 u).mp hadj with rfl | rfl | rfl <;> simp
          · rcases (hdegW1.2.2.2 u).mp hadj with rfl | rfl | rfl <;> simp
          · exact hub u hadj
        have h3 : ({w₀, w₁, b} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hb1.symm]
          · simp [hw01, hb0.symm]
        have hbr := (isBrace_dual hb).2 {w₀, w₁, b} (by simp) (by rw [h3, hW7]; omega)
        change ({w₀, w₁, b} : Finset W).card + 2 ≤ (nbrs G.dual {w₀, w₁, b}).card at hbr
        have hle := Finset.card_le_card hsub
        rw [h3] at hbr; rw [hcard4U] at hle; omega
      by_cases h32 : G.adj u₃ w₂
      · by_cases h22 : G.adj u₂ w₂
        · have hdW2 := mkDeg3W w₂ u₀ u₂ u₃ hu20.symm hu30.symm hu23 hadj02 h22 h32
          exact contraW w₂ hw20 hw21 (fun u hu ↦ by
            rcases (hdW2.2.2.2 u).mp hu with rfl | rfl | rfl <;> simp)
        · have h33 : G.adj u₃ w₃ := hboth.2 h22
          have hdU3 := mkDeg3U u₃ w₁ w₂ w₃ hw21.symm hw31.symm hw23 hadj31 h32 h33
          exact contraU u₃ hu30 hu31 (fun w hw ↦ by
            rcases (hdU3.2.2.2 w).mp hw with rfl | rfl | rfl <;> simp)
      · have h23 : G.adj u₂ w₃ := hboth.1 h32
        by_cases h22 : G.adj u₂ w₂
        · have hdU2 := mkDeg3U u₂ w₀ w₂ w₃ hw20.symm hw30.symm hw23 hadj20 h22 h23
          exact contraU u₂ hu20 hu21 (fun w hw ↦ by
            rcases (hdU2.2.2.2 w).mp hw with rfl | rfl | rfl <;> simp)
        · have h33 : G.adj u₃ w₃ := hboth.2 h22
          have hdW3 := mkDeg3W w₃ u₁ u₂ u₃ hu21.symm hu31.symm hu23 hadj13 h23 h33
          exact contraW w₃ hw30 hw31 (fun u hu ↦ by
            rcases (hdW3.2.2.2 u).mp hu with rfl | rfl | rfl <;> simp)
    rcases hclean with ⟨hno32, hno23⟩ | ⟨hno22, hno33⟩
    · rcases exists_thinEdge_of_cubic_card_seven_fourCycle_clean hb h7 hdegU hdegW
        hu23 hw23 hdegW0 hdegW1 hdegU0 hdegU1 hno32 hno23 with ht | ht
      · exact ⟨u₀, w₀, ht⟩
      · exact ⟨u₁, w₁, ht⟩
    · have hdegU0' : HasDegThreeU G u₀ w₁ w₀ w₂ :=
        ⟨hw01.symm, hw21.symm, hw20.symm, fun w ↦ by rw [hdegU0.2.2.2 w]; tauto⟩
      have hdegU1' : HasDegThreeU G u₁ w₁ w₀ w₃ :=
        ⟨hw01.symm, hw31.symm, hw30.symm, fun w ↦ by rw [hdegU1.2.2.2 w]; tauto⟩
      rcases exists_thinEdge_of_cubic_card_seven_fourCycle_clean hb h7 hdegU hdegW
        hu23.symm hw23 hdegW1 hdegW0 hdegU0' hdegU1' hno22 hno33 with ht | ht
      · exact ⟨u₀, w₁, ht⟩
      · exact ⟨u₁, w₀, ht⟩
  · -- Case 2: G has no 4-cycle. Every edge is thin!
    have hUpos : 0 < (Finset.univ : Finset U).card := by rw [Finset.card_univ, h7]; omega
    rcases Finset.card_pos.mp hUpos with ⟨u₀, _⟩
    have hNu0 : (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 3 := hdegU u₀
    rcases Finset.card_eq_three.mp hNu0 with ⟨w₀, w₁, w₂, hw01, hw02, hw12, hNu0_eq⟩
    have hadj00 : G.adj u₀ w₀ :=
      (Finset.mem_filter.mp (hNu0_eq ▸ Finset.mem_insert_self w₀ {w₁, w₂})).2
    have hadj01 : G.adj u₀ w₁ :=
      (Finset.mem_filter.mp (hNu0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w₁ {w₂}))).2
    have hadj02 : G.adj u₀ w₂ :=
      (Finset.mem_filter.mp (hNu0_eq ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)))).2
    have hdegU0 : HasDegThreeU G u₀ w₀ w₁ w₂ := mkDeg3U u₀ w₀ w₁ w₂ hw01 hw02 hw12 hadj00 hadj01 hadj02
    have hNw0_erase : ((Finset.univ.filter (fun u : U ↦ G.adj u w₀)).erase u₀).card = 2 := by
      have hu0_in : u₀ ∈ Finset.univ.filter (fun u : U ↦ G.adj u w₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hadj00⟩
      rw [Finset.card_erase_of_mem hu0_in, hdegW w₀]
    rcases Finset.card_eq_two.mp hNw0_erase with ⟨u₁, u₂, hu12, hNw0_eq⟩
    have hu1_mem : u₁ ∈ (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).erase u₀ := by
      rw [hNw0_eq]; exact Finset.mem_insert_self u₁ {u₂}
    have hu2_mem : u₂ ∈ (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).erase u₀ := by
      rw [hNw0_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
    have hdegW0 : HasDegThreeW G w₀ u₀ u₁ u₂ :=
      mkDeg3W w₀ u₀ u₁ u₂ (Finset.mem_erase.mp hu1_mem).1.symm
        (Finset.mem_erase.mp hu2_mem).1.symm hu12 hadj00
        (Finset.mem_filter.mp (Finset.mem_erase.mp hu1_mem).2).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hu2_mem).2).2
    refine ⟨u₀, w₀, isThinEdge_of_cubic_card_seven_crit hb h7 hdegW hdegW0 hdegU0 ?_ ?_ ?_⟩
    · rintro ⟨x, hx0, _, _, hxw1, hxw2⟩
      exact hc4 ⟨u₀, x, w₁, w₂, hx0.symm, hw12, hadj01, hadj02, hxw1, hxw2⟩
    · rintro ⟨x, y, hxy, _, _, _, _, _, _, hN4, _, _⟩
      let Nx : Finset W := Finset.univ.filter (fun w : W ↦ G.adj x w)
      let Ny : Finset W := Finset.univ.filter (fun w : W ↦ G.adj y w)
      have hunion : Nx ∪ Ny = nbrs G {x, y} := by
        ext w
        simp only [Nx, Ny, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_nbrs, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · exact ⟨x, Or.inl rfl, h⟩
          · exact ⟨y, Or.inr rfl, h⟩
        · rintro ⟨u, rfl | rfl, h⟩
          · exact Or.inl h
          · exact Or.inr h
      have hinter_card : (Nx ∩ Ny).card = 2 := by
        have hci := Finset.card_union_add_card_inter Nx Ny
        rw [hunion, hN4, hdegU x, hdegU y] at hci; omega
      rcases Finset.card_eq_two.mp hinter_card with ⟨wa, wb, hwab, hab_eq⟩
      have hwa : wa ∈ Nx ∩ Ny := hab_eq ▸ Finset.mem_insert_self wa {wb}
      have hwb : wb ∈ Nx ∩ Ny := hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self wb)
      exact hc4 ⟨x, y, wa, wb, hxy, hwab,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hwa).1).2,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hwb).1).2,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hwa).2).2,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hwb).2).2⟩
    · rintro ⟨w', hw'0, _, _, hu1w', hu2w'⟩
      exact hc4 ⟨u₁, u₂, w₀, w', hu12, hw'0.symm,
        (Finset.mem_filter.mp (Finset.mem_erase.mp hu1_mem).2).2, hu1w',
        (Finset.mem_filter.mp (Finset.mem_erase.mp hu2_mem).2).2, hu2w'⟩

/-- **Unconditional complete McCuaigMinimalThinEdgeDichotomy at |U| = 7:**
Every brace-minimal bipartite brace G with |U| = 7 is either a McCuaig primitive brace
or has a thin edge. -/
theorem mcCuaigMinimalThinEdgeDichotomy_of_card_seven {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hmin : IsBraceMinimal G) (h7 : Fintype.card U = 7) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  rcases mcCuaigMinimalThinEdgeDichotomy_of_card_seven_or_cubic hmin h7 with
    hprim | hthin | ⟨hdegU, hdegW⟩
  · exact Or.inl hprim
  · exact Or.inr hthin
  · exact Or.inr (exists_thinEdge_of_cubic_card_seven hmin.1 h7 hdegU hdegW)

/-- **Unconditional complete McCuaigThinEdgeDichotomy at |U| = 7:**
Every bipartite brace G (minimal or not) with |U| = 7 is either a McCuaig primitive brace
or has a thin edge. -/
theorem mcCuaigThinEdgeDichotomy_of_card_seven {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h7 : Fintype.card U = 7) :
    IsMcCuaigPrimitiveBrace G ∨ ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  by_cases hmin : IsBraceMinimal G
  · exact mcCuaigMinimalThinEdgeDichotomy_of_card_seven hmin h7
  · exact Or.inr (exists_thinEdge_of_not_isBraceMinimal hb hmin)

end MathLean.Erdos151.D3

namespace MathLean.Erdos151.D3

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3
  MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2

/-! ### 20. Uniform Carvalho–Lucchesi–Murty Rank Augmentation Proof of Thin Edges (all |U| ≥ 5) -/

section CLMThinEdge

/-- A tight set of G - (u₀, w₀) on the U-side: 1 ≤ |S| ≤ |U| - 2 and |N_{G-e}(S)| = |S| + 1. -/
private def TightU {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) (S : Finset U) : Prop :=
  1 ≤ S.card ∧ S.card + 2 ≤ Fintype.card U ∧ (nbrs (deleteEdge G u₀ w₀) S).card = S.card + 1

private lemma nbrs_deleteEdge_subset {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) (S : Finset U) :
    nbrs (deleteEdge G u₀ w₀) S ⊆ nbrs G S := by
  intro w hw
  rcases mem_nbrs.mp hw with ⟨u, hu, hadj, _⟩
  exact mem_nbrs.mpr ⟨u, hu, hadj⟩

private lemma nbrs_subset_insert_deleteEdge {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) (S : Finset U) :
    nbrs G S ⊆ insert w₀ (nbrs (deleteEdge G u₀ w₀) S) := by
  intro w hw
  by_cases hww : w = w₀
  · subst hww; exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ?_
    rcases mem_nbrs.mp hw with ⟨u, hu, hadj⟩
    exact mem_nbrs.mpr ⟨u, hu, hadj, fun h ↦ hww h.2⟩

private lemma nbrs_deleteEdge_eq_of_not_mem {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) {S : Finset U}
    (hu : u₀ ∉ S) :
    nbrs (deleteEdge G u₀ w₀) S = nbrs G S := by
  ext w
  simp only [mem_nbrs, deleteEdge]
  constructor
  · rintro ⟨u, huS, hadj, _⟩; exact ⟨u, huS, hadj⟩
  · rintro ⟨u, huS, hadj⟩; exact ⟨u, huS, hadj, fun h ↦ hu (h.1 ▸ huS)⟩

private lemma nbrs_deleteEdge_eq_of_mem_w0 {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) {S : Finset U}
    (hw : w₀ ∈ nbrs (deleteEdge G u₀ w₀) S) :
    nbrs (deleteEdge G u₀ w₀) S = nbrs G S := by
  apply Finset.Subset.antisymm (nbrs_deleteEdge_subset G u₀ w₀ S)
  intro w hmem
  by_cases hww : w = w₀
  · rwa [hww]
  · rcases mem_nbrs.mp hmem with ⟨u, huS, hadj⟩
    exact mem_nbrs.mpr ⟨u, huS, hadj, fun h ↦ hww h.2⟩

private lemma card_nbrs_ge_of_isBrace {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {S : Finset U} (h1 : 1 ≤ S.card) (h2 : S.card + 2 ≤ Fintype.card U) :
    S.card + 2 ≤ (nbrs G S).card := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have h := hb.2 S hne h2
  have heq : nbrs G S = Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w) := by
    ext w; simp [mem_nbrs]
  rwa [heq]

private lemma card_nbrs_deleteEdge_ge {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (u₀ : U) (w₀ : W) {S : Finset U} (h1 : 1 ≤ S.card) (h2 : S.card + 2 ≤ Fintype.card U) :
    S.card + 1 ≤ (nbrs (deleteEdge G u₀ w₀) S).card := by
  have hG := card_nbrs_ge_of_isBrace hb h1 h2
  have hsub := Finset.card_le_card (nbrs_subset_insert_deleteEdge G u₀ w₀ S)
  have hins := Finset.card_insert_le w₀ (nbrs (deleteEdge G u₀ w₀) S)
  omega

private lemma tightU_mem_u0 {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {u₀ : U} {w₀ : W} {S : Finset U} (hT : TightU G u₀ w₀ S) :
    u₀ ∈ S := by
  by_contra hnot
  have heq := nbrs_deleteEdge_eq_of_not_mem G u₀ w₀ hnot
  have hG := card_nbrs_ge_of_isBrace hb hT.1 hT.2.1
  rw [← heq, hT.2.2] at hG
  omega

private lemma tightU_not_mem_w0 {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {u₀ : U} {w₀ : W} {S : Finset U} (hT : TightU G u₀ w₀ S) :
    w₀ ∉ nbrs (deleteEdge G u₀ w₀) S := by
  intro hw
  have heq := nbrs_deleteEdge_eq_of_mem_w0 G u₀ w₀ hw
  have hG := card_nbrs_ge_of_isBrace hb hT.1 hT.2.1
  rw [← heq, hT.2.2] at hG
  omega

private lemma tightU_eq_u0_of_adj_w0 {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {u₀ : U} {w₀ : W} {S : Finset U} (hT : TightU G u₀ w₀ S)
    {x : U} (hx : x ∈ S) (hadj : G.adj x w₀) : x = u₀ := by
  by_contra hne
  exact tightU_not_mem_w0 hb hT (mem_nbrs.mpr ⟨x, hx, hadj, fun h ↦ hne h.1⟩)

private lemma degU_ge_three_of_isBrace' {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) (u : U) :
    letI := G.decAdj
    3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
  let _ := G.decAdj
  have h := card_nbrs_ge_of_isBrace hb (S := {u}) (by simp) (by simp; omega)
  have heq : nbrs G {u} = Finset.univ.filter (fun w : W ↦ G.adj u w) := by
    ext w; simp [mem_nbrs]
  rw [heq] at h
  simpa using h

private lemma degW_ge_three_of_isBrace' {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) (w : W) :
    letI := G.decAdj
    3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
  have hW3 : 3 ≤ Fintype.card W := by rw [← hb.1]; exact h3
  exact degU_ge_three_of_isBrace' (isBrace_dual hb) hW3 w

private lemma tightU_inter_and_union {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) {u₀ : U} {w₀ : W} {A B : Finset U}
    (hA : TightU G u₀ w₀ A) (hB : TightU G u₀ w₀ B) :
    TightU G u₀ w₀ (A ∩ B) ∧ TightU G u₀ w₀ (A ∪ B) := by
  let _ := G.decAdj
  have huA : u₀ ∈ A := tightU_mem_u0 hb hA
  have huB : u₀ ∈ B := tightU_mem_u0 hb hB
  have h1_inter : 1 ≤ (A ∩ B).card :=
    Finset.card_pos.mpr ⟨u₀, Finset.mem_inter.mpr ⟨huA, huB⟩⟩
  have h2_inter : (A ∩ B).card + 2 ≤ Fintype.card U := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    have := hA.2.1; omega
  have h1_union : 1 ≤ (A ∪ B).card :=
    Finset.card_pos.mpr ⟨u₀, Finset.mem_union_left B huA⟩
  have h2_union : (A ∪ B).card + 2 ≤ Fintype.card U := by
    let Nw := (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).erase u₀
    have hNw_card : 2 ≤ Nw.card := by
      have hd := degW_ge_three_of_isBrace' hb h3 w₀
      have hle := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun u : U ↦ G.adj u w₀)) (a := u₀)
      dsimp only [Nw]; omega
    have hdisj : Disjoint Nw (A ∪ B) := by
      rw [Finset.disjoint_left]
      intro x hxNw hxAB
      rcases Finset.mem_erase.mp hxNw with ⟨hne, hxF⟩
      have hadj : G.adj x w₀ := (Finset.mem_filter.mp hxF).2
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact hne (tightU_eq_u0_of_adj_w0 hb hA hxA hadj)
      · exact hne (tightU_eq_u0_of_adj_w0 hb hB hxB hadj)
    have hsum : Nw.card + (A ∪ B).card ≤ Fintype.card U := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    omega
  have hsub := card_nbrs_union_add_inter_le (deleteEdge G u₀ w₀) A B
  have hci := Finset.card_union_add_card_inter A B
  have hli := card_nbrs_deleteEdge_ge hb u₀ w₀ h1_inter h2_inter
  have hlu := card_nbrs_deleteEdge_ge hb u₀ w₀ h1_union h2_union
  have hAc := hA.2.2
  have hBc := hB.2.2
  exact ⟨⟨h1_inter, h2_inter, by omega⟩, ⟨h1_union, h2_union, by omega⟩⟩

private lemma deleteEdge_dual {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) :
    (deleteEdge G u₀ w₀).dual = deleteEdge G.dual w₀ u₀ := by
  apply bipGraph_ext; intro w u
  simp [BipGraph.dual, deleteEdge, and_comm]

private lemma tightU_dual_compl {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    {u₀ : U} {w₀ : W} {S : Finset U} (hT : TightU G u₀ w₀ S) :
    let S' := (nbrs (deleteEdge G u₀ w₀) S)ᶜ
    TightU G.dual w₀ u₀ S' ∧
    S'.card + S.card + 1 = Fintype.card U ∧
    (nbrs (deleteEdge G.dual w₀ u₀) S')ᶜ = S := by
  intro S'
  have hUW := hb.1
  have hS'_card : S'.card = Fintype.card U - (S.card + 1) := by
    dsimp only [S']
    rw [Finset.card_compl, hT.2.2, hUW]
  have hsum : S'.card + S.card + 1 = Fintype.card U := by
    have := hT.2.1; omega
  have h1 : 1 ≤ S'.card := by have := hT.2.1; omega
  have h2 : S'.card + 2 ≤ Fintype.card W := by rw [← hUW]; have := hT.1; omega
  have hsub : nbrs (deleteEdge G.dual w₀ u₀) S' ⊆ Sᶜ := by
    intro u hu
    rw [Finset.mem_compl]
    intro huS
    rcases mem_nbrs.mp hu with ⟨w, hwS', hadj⟩
    have hwN : w ∈ nbrs (deleteEdge G u₀ w₀) S := by
      refine mem_nbrs.mpr ⟨u, huS, ?_⟩
      change (deleteEdge G u₀ w₀).dual.adj w u
      rw [deleteEdge_dual]
      exact hadj
    exact (Finset.mem_compl.mp hwS') hwN
  have hle : (nbrs (deleteEdge G.dual w₀ u₀) S').card ≤ S'.card + 1 := by
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_compl] at h1'
    omega
  have hge := card_nbrs_deleteEdge_ge (isBrace_dual hb) w₀ u₀ h1 h2
  have heq_card : (nbrs (deleteEdge G.dual w₀ u₀) S').card = S'.card + 1 := by omega
  have hSc_card : Sᶜ.card = S'.card + 1 := by rw [Finset.card_compl]; omega
  have hNeq : nbrs (deleteEdge G.dual w₀ u₀) S' = Sᶜ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨⟨h1, h2, heq_card⟩, hsum, ?_⟩
  rw [hNeq, compl_compl]

private lemma card_filter_eq_three_iff_hasDegThreeU {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W)
    (hadj : G.adj u₀ w₀) :
    (letI := G.decAdj; (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 3) ↔
      ∃ w₁ w₂ : W, HasDegThreeU G u₀ w₀ w₁ w₂ := by
  let _ := G.decAdj
  constructor
  · intro h3
    let N := (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).erase w₀
    have hw0_mem : w₀ ∈ Finset.univ.filter (fun w : W ↦ G.adj u₀ w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    have hN2 : N.card = 2 := by
      dsimp only [N]; rw [Finset.card_erase_of_mem hw0_mem, h3]
    rcases Finset.card_eq_two.mp hN2 with ⟨w₁, w₂, hw12, hNeq⟩
    have hw1N : w₁ ∈ N := hNeq.symm ▸ Finset.mem_insert_self _ _
    have hw2N : w₂ ∈ N := hNeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine ⟨w₁, w₂, (Finset.mem_erase.mp hw1N).1.symm, (Finset.mem_erase.mp hw2N).1.symm, hw12, fun w ↦ ?_⟩
    constructor
    · intro h
      by_cases hww : w = w₀
      · exact Or.inl hww
      · have hwN : w ∈ N := Finset.mem_erase.mpr ⟨hww, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        rw [hNeq] at hwN
        rcases Finset.mem_insert.mp hwN with rfl | hw2'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Finset.mem_singleton.mp hw2'))
    · rintro (rfl | rfl | rfl)
      · exact hadj
      · exact (Finset.mem_filter.mp (Finset.mem_erase.mp hw1N).2).2
      · exact (Finset.mem_filter.mp (Finset.mem_erase.mp hw2N).2).2
  · rintro ⟨w₁, w₂, h01, h02, h12, hiff⟩
    have heq : Finset.univ.filter (fun w : W ↦ G.adj u₀ w) = {w₀, w₁, w₂} := by
      ext w; simp [hiff]
    rw [heq]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma card_filter_eq_three_iff_hasDegThreeW {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W)
    (hadj : G.adj u₀ w₀) :
    (letI := G.decAdj; (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 3) ↔
      ∃ u₁ u₂ : U, HasDegThreeW G w₀ u₀ u₁ u₂ :=
  card_filter_eq_three_iff_hasDegThreeU G.dual w₀ u₀ hadj

private lemma isThinEdge_of_no_medium_tightU {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h5 : 5 ≤ Fintype.card U) {u₀ : U} {w₀ : W} (hadj : G.adj u₀ w₀)
    (hno : ∀ S : Finset U, TightU G u₀ w₀ S → S.card = 1 ∨ S.card + 2 = Fintype.card U) :
    IsThinEdge G u₀ w₀ := by
  let _ := G.decAdj
  have hdegU_ge3 := degU_ge_three_of_isBrace' hb (by omega) u₀
  have hdegW_ge3 := degW_ge_three_of_isBrace' hb (by omega) w₀
  by_cases hU3 : (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).card = 3
  · by_cases hW3 : (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 3
    · rcases (card_filter_eq_three_iff_hasDegThreeU G u₀ w₀ hadj).mp hU3 with ⟨w₁, w₂, hdegU⟩
      rcases (card_filter_eq_three_iff_hasDegThreeW G u₀ w₀ hadj).mp hW3 with ⟨u₁, u₂, hdegW⟩
      refine isThinEdge_of_hasDegThree_both hb hdegW hdegU ?_ ?_
      · rintro ⟨S, hSt, hu0, hu1, hu2, hw1, hw2, hS4⟩
        let T := insert u₀ S
        have hTcard : T.card = S.card + 1 := Finset.card_insert_of_notMem hu0
        have hTN : nbrs (deleteEdge G u₀ w₀) T = nbrs G S := by
          ext w
          simp only [mem_nbrs, deleteEdge, T, Finset.mem_insert]
          constructor
          · rintro ⟨x, rfl | hxS, hxw, hne⟩
            · rcases (hdegU.2.2.2 w).mp hxw with rfl | rfl | rfl
              · exact (hne ⟨rfl, rfl⟩).elim
              · exact mem_nbrs.mp hw1
              · exact mem_nbrs.mp hw2
            · exact ⟨x, hxS, hxw⟩
          · rintro ⟨x, hxS, hxw⟩
            exact ⟨x, Or.inr hxS, hxw, fun h ↦ hu0 (h.1 ▸ hxS)⟩
        have hTtight : TightU G u₀ w₀ T := by
          refine ⟨by have := hSt.1.card_pos; omega, by omega, ?_⟩
          rw [hTN, hSt.2.2]; omega
        rcases hno T hTtight with h1 | h2
        · have := hSt.1.card_pos; omega
        · omega
      · rintro ⟨S, hSt, hu0, hu1, hu2, hw1, hw2, hS3⟩
        let T := insert u₀ S
        have hTcard : T.card = S.card + 1 := Finset.card_insert_of_notMem hu0
        have hTN : nbrs G T ⊆ nbrs G S := by
          intro w hw
          rcases mem_nbrs.mp hw with ⟨x, hxT, hxw⟩
          rcases Finset.mem_insert.mp hxT with rfl | hxS
          · rcases (hdegU.2.2.2 w).mp hxw with rfl | rfl | rfl
            · exact mem_nbrs.mpr ⟨u₁, hu1, (hdegW.2.2.2 u₁).mpr (Or.inr (Or.inl rfl))⟩
            · exact hw1
            · exact hw2
          · exact mem_nbrs.mpr ⟨x, hxS, hxw⟩
        have hG := card_nbrs_ge_of_isBrace hb (S := T) (by omega) (by omega)
        have hle := Finset.card_le_card hTN
        rw [hSt.2.2] at hle
        omega
    · rcases (card_filter_eq_three_iff_hasDegThreeU G u₀ w₀ hadj).mp hU3 with ⟨w₁, w₂, hdegU⟩
      refine isThinEdge_of_hasDegThreeU_of_no_small_tight hb hdegU ?_
      rintro ⟨T, hTt, hw0T, hw1T, hw2T, hT3⟩
      have hTN : nbrs (deleteEdge G.dual w₀ u₀) T = (nbrs G.dual T).erase u₀ := by
        ext u
        simp only [mem_nbrs, deleteEdge, Finset.mem_erase, BipGraph.dual]
        constructor
        · rintro ⟨w, hwT, huw, hne⟩
          refine ⟨fun huu ↦ ?_, ⟨w, hwT, huw⟩⟩
          subst huu
          rcases (hdegU.2.2.2 w).mp huw with rfl | rfl | rfl
          · exact hne ⟨rfl, rfl⟩
          · exact hw1T hwT
          · exact hw2T hwT
        · rintro ⟨huu, ⟨w, hwT, huw⟩⟩
          exact ⟨w, hwT, huw, fun h ↦ huu h.2⟩
      have hu0_mem : u₀ ∈ nbrs G.dual T := mem_nbrs.mpr ⟨w₀, hw0T, hadj⟩
      have hTcard : (nbrs (deleteEdge G.dual w₀ u₀) T).card = T.card + 1 := by
        rw [hTN, Finset.card_erase_of_mem hu0_mem, hTt.2.2]; omega
      have hTtight : TightU G.dual w₀ u₀ T := ⟨hTt.1.card_pos, by omega, hTcard⟩
      have hdual := tightU_dual_compl (isBrace_dual hb) hTtight
      have hStight : TightU G u₀ w₀ (nbrs (deleteEdge G.dual w₀ u₀) T)ᶜ := hdual.1
      have hsum : (nbrs (deleteEdge G.dual w₀ u₀) T)ᶜ.card + T.card + 1 = Fintype.card W := hdual.2.1
      have hUW := hb.1
      rcases hno _ hStight with h1 | h2
      · omega
      · have hT1 : T.card = 1 := by omega
        have hTeq : T = {w₀} := Finset.card_eq_one.mp hT1 |>.elim fun x hx ↦ by
          have : w₀ = x := Finset.mem_singleton.mp (hx ▸ hw0T)
          rwa [← this] at hx
        have hN_eq : nbrs G.dual T = Finset.univ.filter (fun u : U ↦ G.adj u w₀) := by
          ext u; simp [mem_nbrs, hTeq, BipGraph.dual]
        have := hTt.2.2
        rw [hN_eq, hT1] at this
        omega
  · by_cases hW3 : (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).card = 3
    · rcases (card_filter_eq_three_iff_hasDegThreeW G u₀ w₀ hadj).mp hW3 with ⟨u₁, u₂, hdegW⟩
      refine isThinEdge_of_hasDegThreeW_of_no_small_tight hb hdegW ?_
      rintro ⟨S, hSt, hu0S, hu1S, hu2S, hS3⟩
      have hSN : nbrs (deleteEdge G u₀ w₀) S = (nbrs G S).erase w₀ := by
        ext w
        simp only [mem_nbrs, deleteEdge, Finset.mem_erase]
        constructor
        · rintro ⟨u, huS, huw, hne⟩
          refine ⟨fun hww ↦ ?_, ⟨u, huS, huw⟩⟩
          subst hww
          rcases (hdegW.2.2.2 u).mp huw with rfl | rfl | rfl
          · exact hne ⟨rfl, rfl⟩
          · exact hu1S huS
          · exact hu2S huS
        · rintro ⟨hww, ⟨u, huS, huw⟩⟩
          exact ⟨u, huS, huw, fun h ↦ hww h.2⟩
      have hw0_mem : w₀ ∈ nbrs G S := mem_nbrs.mpr ⟨u₀, hu0S, hadj⟩
      have hScard : (nbrs (deleteEdge G u₀ w₀) S).card = S.card + 1 := by
        rw [hSN, Finset.card_erase_of_mem hw0_mem, hSt.2.2]; omega
      have hStight : TightU G u₀ w₀ S := ⟨hSt.1.card_pos, by omega, hScard⟩
      rcases hno S hStight with h1 | h2
      · have hSeq : S = {u₀} := Finset.card_eq_one.mp h1 |>.elim fun x hx ↦ by
          have : u₀ = x := Finset.mem_singleton.mp (hx ▸ hu0S)
          rwa [← this] at hx
        have hN_eq : nbrs G S = Finset.univ.filter (fun w : W ↦ G.adj u₀ w) := by
          ext w; simp [mem_nbrs, hSeq]
        have := hSt.2.2
        rw [hN_eq, h1] at this
        omega
      · omega
    · refine isThinEdge_of_isRemovableEdge ⟨hadj, hb.1, fun S hSne hS2 ↦ ?_⟩
      have hge := card_nbrs_deleteEdge_ge hb u₀ w₀ hSne.card_pos hS2
      by_contra hlt
      push Not at hlt
      have heq_nbr : nbrs (deleteEdge G u₀ w₀) S =
          Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, (deleteEdge G u₀ w₀).adj u w) := by
        ext w; simp [mem_nbrs]
      rw [heq_nbr] at hge
      have hT : TightU G u₀ w₀ S := ⟨hSne.card_pos, hS2, by rw [heq_nbr]; omega⟩
      rcases hno S hT with h1 | h2
      · have hu0S := tightU_mem_u0 hb hT
        have hSeq : S = {u₀} := Finset.card_eq_one.mp h1 |>.elim fun x hx ↦ by
          have : u₀ = x := Finset.mem_singleton.mp (hx ▸ hu0S)
          rwa [← this] at hx
        have hsub : (Finset.univ.filter (fun w : W ↦ G.adj u₀ w)).erase w₀ ⊆
            nbrs (deleteEdge G u₀ w₀) S := by
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hne, hwf⟩
          exact mem_nbrs.mpr ⟨u₀, hu0S, (Finset.mem_filter.mp hwf).2, fun h ↦ hne h.2⟩
        have hw0_mem : w₀ ∈ Finset.univ.filter (fun w : W ↦ G.adj u₀ w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hw0_mem, hT.2.2, h1] at hle
        omega
      · let Nw := (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).erase u₀
        have hsub : Nw ⊆ Sᶜ := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hne, hxf⟩
          rw [Finset.mem_compl]
          intro hxS
          exact hne (tightU_eq_u0_of_adj_w0 hb hT hxS (Finset.mem_filter.mp hxf).2)
        have hu0_mem : u₀ ∈ Finset.univ.filter (fun u : U ↦ G.adj u w₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_compl] at hle
        dsimp only [Nw] at hle
        rw [Finset.card_erase_of_mem hu0_mem] at hle
        omega

/-! #### Intervals, edge rank, and duality invariance -/

/-- An empty interval (A, B) in the lattice TightU G u₀ w₀ ∪ {∅, univ}. -/
private def IsTightInterval {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) (A B : Finset U) : Prop :=
  A ⊂ B ∧
  (A = ∅ ∨ TightU G u₀ w₀ A) ∧
  (B = Finset.univ ∨ TightU G u₀ w₀ B) ∧
  ∀ C : Finset U, TightU G u₀ w₀ C → ¬ (A ⊂ C ∧ C ⊂ B)

/-- CLM rank score of an interval (A, B). -/
private def intervalScore {U : Type*} [DecidableEq U] [Fintype U]
    (n : ℕ) (A B : Finset U) : ℕ :=
  if A = ∅ then
    if B = Finset.univ then 2 * n else 2 * B.card + 2
  else
    if B = Finset.univ then 2 * (n - A.card) else 2 * (B.card - A.card) + 3

private noncomputable def tightIntervalFinset {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) :
    Finset (Finset U × Finset U) := by
  classical
  exact Finset.univ.filter (fun p ↦ IsTightInterval G u₀ w₀ p.1 p.2)

private noncomputable def edgeRank {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₀ : W) : ℕ :=
  (tightIntervalFinset G u₀ w₀).sup (fun p ↦ intervalScore (Fintype.card U) p.1 p.2)

private lemma intervalScore_le_edgeRank {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₀ : W}
    {A B : Finset U} (hI : IsTightInterval G u₀ w₀ A B) :
    intervalScore (Fintype.card U) A B ≤ edgeRank G u₀ w₀ := by
  classical
  have hmem : (A, B) ∈ tightIntervalFinset G u₀ w₀ := by
    simp [tightIntervalFinset, hI]
  exact Finset.le_sup (f := fun p : Finset U × Finset U ↦ intervalScore (Fintype.card U) p.1 p.2) hmem

private lemma exists_tightInterval {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (h1 : 1 ≤ Fintype.card U)
    (u₀ : U) (w₀ : W) :
    ∃ A B : Finset U, IsTightInterval G u₀ w₀ A B := by
  classical
  let 𝒯 := Finset.univ.filter (fun S : Finset U ↦ TightU G u₀ w₀ S)
  by_cases hne : 𝒯.Nonempty
  · rcases Finset.exists_min_image 𝒯 Finset.card hne with ⟨B, hBmem, hBmin⟩
    have hBT : TightU G u₀ w₀ B := (Finset.mem_filter.mp hBmem).2
    refine ⟨∅, B, Finset.empty_ssubset.mpr (Finset.card_pos.mp (by have := hBT.1; omega)),
      Or.inl rfl, Or.inr hBT, ?_⟩
    rintro C hCT ⟨_, hCB⟩
    have hle := hBmin C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCT⟩)
    have hlt := Finset.card_lt_card hCB
    omega
  · refine ⟨∅, Finset.univ, Finset.empty_ssubset.mpr (Finset.card_pos.mp (by rw [Finset.card_univ]; omega)),
      Or.inl rfl, Or.inl rfl, ?_⟩
    rintro C hCT _
    exact hne ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCT⟩⟩

private lemma exists_max_tightInterval {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (h1 : 1 ≤ Fintype.card U)
    (u₀ : U) (w₀ : W) :
    ∃ A B : Finset U, IsTightInterval G u₀ w₀ A B ∧
      intervalScore (Fintype.card U) A B = edgeRank G u₀ w₀ := by
  classical
  rcases exists_tightInterval G h1 u₀ w₀ with ⟨A₀, B₀, hI₀⟩
  have hne : (tightIntervalFinset G u₀ w₀).Nonempty :=
    ⟨(A₀, B₀), by simp [tightIntervalFinset, hI₀]⟩
  rcases Finset.exists_mem_eq_sup (tightIntervalFinset G u₀ w₀) hne
    (fun p ↦ intervalScore (Fintype.card U) p.1 p.2) with ⟨⟨A, B⟩, hmem, hsup⟩
  exact ⟨A, B, by simpa [tightIntervalFinset] using hmem, hsup.symm⟩

private lemma edgeRank_le_dual {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) (u₀ : U) (w₀ : W) :
    edgeRank G u₀ w₀ ≤ edgeRank G.dual w₀ u₀ := by
  have hUW := hb.1
  rcases exists_max_tightInterval G (by omega) u₀ w₀ with ⟨A, B, hI, hscore⟩
  rw [← hscore]
  let φ : Finset U → Finset W := fun S ↦
    if S = ∅ then Finset.univ
    else if S = Finset.univ then ∅
    else (nbrs (deleteEdge G u₀ w₀) S)ᶜ
  have hneU : (Finset.univ : Finset U) ≠ ∅ :=
    Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  have hφ0 : φ ∅ = Finset.univ := by simp [φ]
  have hφU : φ Finset.univ = ∅ := by simp [φ, hneU]
  have hφ_tight : ∀ S, TightU G u₀ w₀ S →
      φ S = (nbrs (deleteEdge G u₀ w₀) S)ᶜ ∧
      TightU G.dual w₀ u₀ (φ S) ∧
      (φ S).card + S.card + 1 = Fintype.card U := by
    intro S hT
    have hne0 : S ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have := hT.1; omega))
    have hneS : S ≠ Finset.univ := fun h ↦ by
      have := hT.2.1; rw [h, Finset.card_univ] at this; omega
    have hdef : φ S = (nbrs (deleteEdge G u₀ w₀) S)ᶜ := by simp [φ, hne0, hneS]
    have hd := tightU_dual_compl hb hT
    rw [hdef]
    exact ⟨rfl, hd.1, hd.2.1⟩
  have hI_dual : IsTightInterval G.dual w₀ u₀ (φ B) (φ A) := by
    rcases hI with ⟨hAB, hA, hB, hno⟩
    have hA' : φ A = Finset.univ ∨ TightU G.dual w₀ u₀ (φ A) := by
      rcases hA with rfl | hAT
      · exact Or.inl hφ0
      · exact Or.inr (hφ_tight A hAT).2.1
    have hB' : φ B = ∅ ∨ TightU G.dual w₀ u₀ (φ B) := by
      rcases hB with rfl | hBT
      · exact Or.inl hφU
      · exact Or.inr (hφ_tight B hBT).2.1
    have hss : φ B ⊂ φ A := by
      rcases hA with rfl | hAT
      · rcases hB with rfl | hBT
        · rw [hφ0, hφU]
          exact Finset.empty_ssubset.mpr (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
        · have hBT' := (hφ_tight B hBT).2.1
          have hneW : φ B ≠ Finset.univ := fun h ↦ by
            have := hBT'.2.1; rw [h, Finset.card_univ] at this; omega
          rw [hφ0]
          exact Finset.ssubset_univ_iff.mpr hneW
      · rcases hB with rfl | hBT
        · have hAT' := (hφ_tight A hAT).2.1
          rw [hφU]
          exact Finset.empty_ssubset.mpr (Finset.card_pos.mp (by have := hAT'.1; omega))
        · rcases hφ_tight A hAT with ⟨hAdef, _, hAsum⟩
          rcases hφ_tight B hBT with ⟨hBdef, _, hBsum⟩
          have hsubN : nbrs (deleteEdge G u₀ w₀) A ⊆ nbrs (deleteEdge G u₀ w₀) B := by
            intro w hw
            rcases mem_nbrs.mp hw with ⟨u, huA, hadj⟩
            exact mem_nbrs.mpr ⟨u, hAB.1 huA, hadj⟩
          have hsubC : φ B ⊆ φ A := by
            rw [hAdef, hBdef]; exact Finset.compl_subset_compl.mpr hsubN
          have hlt : (φ B).card < (φ A).card := by
            have := Finset.card_lt_card hAB; omega
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubC, fun h ↦ by rw [h] at hlt; omega⟩
    refine ⟨hss, hB', hA', ?_⟩
    rintro C' hC' ⟨hBC', hC'A⟩
    have hdC := tightU_dual_compl (isBrace_dual hb) hC'
    let C := (nbrs (deleteEdge G.dual w₀ u₀) C')ᶜ
    have hCT : TightU G u₀ w₀ C := hdC.1
    have hCsum : C.card + C'.card + 1 = Fintype.card W := hdC.2.1
    have hAC : A ⊂ C := by
      rcases hA with rfl | hAT
      · exact Finset.empty_ssubset.mpr (Finset.card_pos.mp (by have := hCT.1; omega))
      · rcases hφ_tight A hAT with ⟨hAdef, _, hAsum⟩
        have hsubN : nbrs (deleteEdge G.dual w₀ u₀) C' ⊆ nbrs (deleteEdge G.dual w₀ u₀) (φ A) := by
          intro u hu
          rcases mem_nbrs.mp hu with ⟨w, hwC', hadj⟩
          exact mem_nbrs.mpr ⟨w, hC'A.1 hwC', hadj⟩
        have hsubA : A ⊆ C := by
          have hAeq : (nbrs (deleteEdge G.dual w₀ u₀) (φ A))ᶜ = A := by
            rw [hAdef]; exact (tightU_dual_compl hb hAT).2.2
          rw [← hAeq]
          exact Finset.compl_subset_compl.mpr hsubN
        have hlt : A.card < C.card := by
          have := Finset.card_lt_card hC'A; omega
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubA, fun h ↦ by rw [h] at hlt; omega⟩
    have hCB : C ⊂ B := by
      rcases hB with rfl | hBT
      · exact Finset.ssubset_univ_iff.mpr (fun h ↦ by
          have := hCT.2.1; rw [h, Finset.card_univ] at this; omega)
      · rcases hφ_tight B hBT with ⟨hBdef, _, hBsum⟩
        have hsubN : nbrs (deleteEdge G.dual w₀ u₀) (φ B) ⊆ nbrs (deleteEdge G.dual w₀ u₀) C' := by
          intro u hu
          rcases mem_nbrs.mp hu with ⟨w, hwB', hadj⟩
          exact mem_nbrs.mpr ⟨w, hBC'.1 hwB', hadj⟩
        have hsubB : C ⊆ B := by
          have hBeq : (nbrs (deleteEdge G.dual w₀ u₀) (φ B))ᶜ = B := by
            rw [hBdef]; exact (tightU_dual_compl hb hBT).2.2
          rw [← hBeq]
          exact Finset.compl_subset_compl.mpr hsubN
        have hlt : C.card < B.card := by
          have := Finset.card_lt_card hBC'; omega
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubB, fun h ↦ by rw [h] at hlt; omega⟩
    exact hno C hCT ⟨hAC, hCB⟩
  have hscore_eq : intervalScore (Fintype.card W) (φ B) (φ A) = intervalScore (Fintype.card U) A B := by
    rcases hI with ⟨_, hA, hB, _⟩
    rcases hA with rfl | hAT
    · rcases hB with rfl | hBT
      · simp [intervalScore, hφ0, hφU, hUW]
      · rcases hφ_tight B hBT with ⟨_, hBT', hBsum⟩
        have hBneU : B ≠ Finset.univ := fun h ↦ by
          have := hBT.2.1; rw [h, Finset.card_univ] at this; omega
        have hB'ne0 : φ B ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have := hBT'.1; omega))
        simp only [intervalScore, hφ0, hBneU, hB'ne0, ite_true, ite_false]
        omega
    · rcases hφ_tight A hAT with ⟨_, hAT', hAsum⟩
      have hAne0 : A ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have := hAT.1; omega))
      have hA'neU : φ A ≠ Finset.univ := fun h ↦ by
        have := hAT'.2.1; rw [h, Finset.card_univ] at this; omega
      rcases hB with rfl | hBT
      · simp only [intervalScore, hφU, hAne0, hA'neU, ite_true, ite_false]
        omega
      · rcases hφ_tight B hBT with ⟨_, hBT', hBsum⟩
        have hBneU : B ≠ Finset.univ := fun h ↦ by
          have := hBT.2.1; rw [h, Finset.card_univ] at this; omega
        have hB'ne0 : φ B ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have := hBT'.1; omega))
        simp only [intervalScore, hAne0, hBneU, hB'ne0, hA'neU, ite_false]
        omega
  rw [← hscore_eq]
  exact intervalScore_le_edgeRank hI_dual

private lemma edgeRank_dual {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) (u₀ : U) (w₀ : W) :
    edgeRank G.dual w₀ u₀ = edgeRank G u₀ w₀ := by
  have hW3 : 3 ≤ Fintype.card W := by rw [← hb.1]; exact h3
  exact le_antisymm (edgeRank_le_dual (isBrace_dual hb) hW3 w₀ u₀) (edgeRank_le_dual hb h3 u₀ w₀)

private lemma interval_has_large_shore_of_not_thin {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h5 : 5 ≤ Fintype.card U) {u₀ : U} {w₀ : W} (hadj : G.adj u₀ w₀)
    (hnot : ¬ IsThinEdge G u₀ w₀) {A B : Finset U} (hI : IsTightInterval G u₀ w₀ A B) :
    (A ≠ ∅ ∧ 2 ≤ A.card) ∨ (B ≠ Finset.univ ∧ B.card + 3 ≤ Fintype.card U) := by
  let _ := G.decAdj
  have hex : ∃ C₀ : Finset U, TightU G u₀ w₀ C₀ ∧ 2 ≤ C₀.card ∧ C₀.card + 3 ≤ Fintype.card U := by
    by_contra hno
    push Not at hno
    refine hnot (isThinEdge_of_no_medium_tightU hb h5 hadj fun S hST ↦ ?_)
    by_cases h1 : S.card = 1
    · exact Or.inl h1
    · have := hST.1; have := hST.2.1; have := hno S hST (by omega); exact Or.inr (by omega)
  rcases hex with ⟨C₀, hC₀, hC0_ge2, hC0_le⟩
  by_contra hbad
  push Not at hbad
  rcases hbad with ⟨hA_small, hB_big⟩
  have hAC₀ : A ⊂ C₀ := by
    rcases hI.2.1 with rfl | hAT
    · exact Finset.empty_ssubset.mpr (Finset.card_pos.mp (by omega))
    · have hAne : A.Nonempty := Finset.card_pos.mp (by have := hAT.1; omega)
      have hA1 : A.card = 1 := by have := hA_small hAne; have := hAT.1; omega
      have hu0A := tightU_mem_u0 hb hAT
      have hAeq : A = {u₀} := Finset.card_eq_one.mp hA1 |>.elim fun x hx ↦ by
        have : u₀ = x := Finset.mem_singleton.mp (hx ▸ hu0A); rwa [← this] at hx
      rw [hAeq]
      have hsub : ({u₀} : Finset U) ⊆ C₀ := Finset.singleton_subset_iff.mpr (tightU_mem_u0 hb hC₀)
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ by rw [← h] at hC0_ge2; simp at hC0_ge2⟩
  have hC₀B : C₀ ⊂ B := by
    rcases hI.2.2.1 with rfl | hBT
    · exact Finset.ssubset_univ_iff.mpr (fun h ↦ by rw [h, Finset.card_univ] at hC0_le; omega)
    · have hBne : B ≠ Finset.univ := fun h ↦ by
        have := hBT.2.1; rw [h, Finset.card_univ] at this; omega
      have hBcard : B.card + 2 = Fintype.card U := by
        have := hB_big hBne; have := hBT.2.1; omega
      let Nw := (Finset.univ.filter (fun u : U ↦ G.adj u w₀)).erase u₀
      have hNw_sub_Bc : Nw ⊆ Bᶜ := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hxf⟩
        rw [Finset.mem_compl]
        intro hxB
        exact hne (tightU_eq_u0_of_adj_w0 hb hBT hxB (Finset.mem_filter.mp hxf).2)
      have hNw_card : 2 ≤ Nw.card := by
        have hd := degW_ge_three_of_isBrace' hb (by omega) w₀
        have hle := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun u : U ↦ G.adj u w₀)) (a := u₀)
        dsimp only [Nw]; omega
      have hBc_card : Bᶜ.card = 2 := by rw [Finset.card_compl]; omega
      have hNw_eq_Bc : Nw = Bᶜ := Finset.eq_of_subset_of_card_le hNw_sub_Bc (by omega)
      have hsub : C₀ ⊆ B := by
        intro x hxC
        by_contra hxB
        have hxNw : x ∈ Nw := hNw_eq_Bc.symm ▸ Finset.mem_compl.mpr hxB
        rcases Finset.mem_erase.mp hxNw with ⟨hne, hxf⟩
        exact hne (tightU_eq_u0_of_adj_w0 hb hC₀ hxC (Finset.mem_filter.mp hxf).2)
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ by rw [h] at hC0_le; omega⟩
  exact hI.2.2.2 C₀ hC₀ ⟨hAC₀, hC₀B⟩

/-! #### At most one bad neighbor of s ∈ A \ {u₀} -/

private def GoodNeighbor {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) (s : U) (t : W) : Prop :=
  ∀ Z : Finset U, 1 ≤ Z.card → Z.card + 2 ≤ Fintype.card U →
    Z.card + 1 ≤ (nbrs (deleteEdge (deleteEdge G u₀ w₀) s t) Z).card

private lemma exists_two_good_neighbors {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) {u₀ s : U} {w₀ : W} (hsu : s ≠ u₀) :
    ∃ t₁ t₂ : W, t₁ ≠ t₂ ∧ G.adj s t₁ ∧ G.adj s t₂ ∧
      GoodNeighbor G u₀ w₀ s t₁ ∧ GoodNeighbor G u₀ w₀ s t₂ := by
  let _ := G.decAdj
  have hatmost1 : ∀ t₁ t₂ : W, G.adj s t₁ → G.adj s t₂ →
      ¬ GoodNeighbor G u₀ w₀ s t₁ → ¬ GoodNeighbor G u₀ w₀ s t₂ → t₁ = t₂ := by
    intro t₁ t₂ hst₁ hst₂ hbad₁ hbad₂
    by_contra hne
    unfold GoodNeighbor at hbad₁ hbad₂
    push Not at hbad₁ hbad₂
    rcases hbad₁ with ⟨Z₁, hZ₁1, hZ₁2, hZ₁lt⟩
    rcases hbad₂ with ⟨Z₂, hZ₂1, hZ₂2, hZ₂lt⟩
    have hZ_props : ∀ (t : W) (Z : Finset U), 1 ≤ Z.card → Z.card + 2 ≤ Fintype.card U →
        (nbrs (deleteEdge (deleteEdge G u₀ w₀) s t) Z).card < Z.card + 1 →
        TightU G u₀ w₀ Z ∧ s ∈ Z := by
      intro t Z h1 h2 hlt
      have hge := card_nbrs_deleteEdge_ge hb u₀ w₀ h1 h2
      have hsub := nbrs_subset_insert_deleteEdge (deleteEdge G u₀ w₀) s t Z
      have hins := Finset.card_insert_le t (nbrs (deleteEdge (deleteEdge G u₀ w₀) s t) Z)
      have hcard_le := Finset.card_le_card hsub
      have hT : TightU G u₀ w₀ Z := ⟨h1, h2, by omega⟩
      have hsZ : s ∈ Z := by
        by_contra hns
        have heq := nbrs_deleteEdge_eq_of_not_mem (deleteEdge G u₀ w₀) s t hns
        rw [heq] at hlt; omega
      exact ⟨hT, hsZ⟩
    rcases hZ_props t₁ Z₁ hZ₁1 hZ₁2 hZ₁lt with ⟨hT₁, hsZ₁⟩
    rcases hZ_props t₂ Z₂ hZ₂1 hZ₂2 hZ₂lt with ⟨hT₂, hsZ₂⟩
    have huZ₁ : u₀ ∈ Z₁ := tightU_mem_u0 hb hT₁
    have huZ₂ : u₀ ∈ Z₂ := tightU_mem_u0 hb hT₂
    have hUnion_tight : TightU G u₀ w₀ (Z₁ ∪ Z₂) := (tightU_inter_and_union hb h3 hT₁ hT₂).2
    have ht₁_in_2 : t₁ ∈ nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₂) Z₂ :=
      mem_nbrs.mpr ⟨s, hsZ₂, ⟨hst₁, fun h ↦ hsu h.1⟩, fun h ↦ hne h.2⟩
    have ht₂_in_1 : t₂ ∈ nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₁) Z₁ :=
      mem_nbrs.mpr ⟨s, hsZ₁, ⟨hst₂, fun h ↦ hsu h.1⟩, fun h ↦ hne h.2.symm⟩
    have hU_sub : nbrs (deleteEdge G u₀ w₀) (Z₁ ∪ Z₂) ⊆
        nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₁) Z₁ ∪
        nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₂) Z₂ := by
      intro w hw
      rw [nbrs_union] at hw
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · by_cases hwt : w = t₁
        · exact Finset.mem_union_right _ (hwt ▸ ht₁_in_2)
        · refine Finset.mem_union_left _ ?_
          rcases mem_nbrs.mp hw₁ with ⟨x, hx, hadj⟩
          exact mem_nbrs.mpr ⟨x, hx, hadj, fun h ↦ hwt h.2⟩
      · by_cases hwt : w = t₂
        · exact Finset.mem_union_left _ (hwt ▸ ht₂_in_1)
        · refine Finset.mem_union_right _ ?_
          rcases mem_nbrs.mp hw₂ with ⟨x, hx, hadj⟩
          exact mem_nbrs.mpr ⟨x, hx, hadj, fun h ↦ hwt h.2⟩
    let Z₀ := (Z₁ ∩ Z₂).erase s
    have hs_inter : s ∈ Z₁ ∩ Z₂ := Finset.mem_inter.mpr ⟨hsZ₁, hsZ₂⟩
    have hu_Z0 : u₀ ∈ Z₀ := Finset.mem_erase.mpr ⟨hsu.symm, Finset.mem_inter.mpr ⟨huZ₁, huZ₂⟩⟩
    have hZ0_card : Z₀.card + 1 = (Z₁ ∩ Z₂).card := by
      dsimp only [Z₀]; rw [Finset.card_erase_of_mem hs_inter]
      have := Finset.card_pos.mpr ⟨s, hs_inter⟩; omega
    have hZ0_1 : 1 ≤ Z₀.card := Finset.card_pos.mpr ⟨u₀, hu_Z0⟩
    have hZ0_2 : Z₀.card + 2 ≤ Fintype.card U := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := Z₁) (s₂ := Z₂))
      omega
    have hI_sub : nbrs (deleteEdge G u₀ w₀) Z₀ ⊆
        nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₁) Z₁ ∩
        nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₂) Z₂ := by
      intro w hw
      rcases mem_nbrs.mp hw with ⟨x, hxZ0, hadj⟩
      rcases Finset.mem_erase.mp hxZ0 with ⟨hxs, hx12⟩
      rcases Finset.mem_inter.mp hx12 with ⟨hx1, hx2⟩
      exact Finset.mem_inter.mpr
        ⟨mem_nbrs.mpr ⟨x, hx1, hadj, fun h ↦ hxs h.1⟩,
         mem_nbrs.mpr ⟨x, hx2, hadj, fun h ↦ hxs h.1⟩⟩
    have hU_le := Finset.card_le_card hU_sub
    have hI_le := Finset.card_le_card hI_sub
    have hUI := Finset.card_union_add_card_inter
      (nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₁) Z₁)
      (nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₂) Z₂)
    have hZ12 := Finset.card_union_add_card_inter Z₁ Z₂
    have hZ0_ge := card_nbrs_deleteEdge_ge hb u₀ w₀ hZ0_1 hZ0_2
    have hU_eq := hUnion_tight.2.2
    have hlt1 : (nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₁) Z₁).card ≤ Z₁.card := by omega
    have hlt2 : (nbrs (deleteEdge (deleteEdge G u₀ w₀) s t₂) Z₂).card ≤ Z₂.card := by omega
    omega
  have hd3 := degU_ge_three_of_isBrace' hb h3 s
  let Ns := Finset.univ.filter (fun w : W ↦ G.adj s w)
  have hNs3 : 3 ≤ Ns.card := hd3
  rcases Finset.card_pos.mp (by omega : 0 < Ns.card) with ⟨w₁, hw₁⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw₁]; omega : 0 < (Ns.erase w₁).card) with ⟨w₂, hw₂⟩
  rcases Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hw₂, Finset.card_erase_of_mem hw₁]; omega :
      0 < ((Ns.erase w₁).erase w₂).card) with ⟨w₃, hw₃⟩
  have hw21 : w₂ ≠ w₁ := (Finset.mem_erase.mp hw₂).1
  have hw32 : w₃ ≠ w₂ := (Finset.mem_erase.mp hw₃).1
  have hw31 : w₃ ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₃).2).1
  have hadj1 : G.adj s w₁ := (Finset.mem_filter.mp hw₁).2
  have hadj2 : G.adj s w₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂).2).2
  have hadj3 : G.adj s w₃ := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw₃).2).2).2
  by_cases hg1 : GoodNeighbor G u₀ w₀ s w₁
  · by_cases hg2 : GoodNeighbor G u₀ w₀ s w₂
    · exact ⟨w₁, w₂, hw21.symm, hadj1, hadj2, hg1, hg2⟩
    · by_cases hg3 : GoodNeighbor G u₀ w₀ s w₃
      · exact ⟨w₁, w₃, hw31.symm, hadj1, hadj3, hg1, hg3⟩
      · exact (hw32 (hatmost1 w₃ w₂ hadj3 hadj2 hg3 hg2)).elim
  · by_cases hg2 : GoodNeighbor G u₀ w₀ s w₂
    · by_cases hg3 : GoodNeighbor G u₀ w₀ s w₃
      · exact ⟨w₂, w₃, hw32.symm, hadj2, hadj3, hg2, hg3⟩
      · exact (hw31 (hatmost1 w₃ w₁ hadj3 hadj1 hg3 hg1)).elim
    · exact (hw21 (hatmost1 w₂ w₁ hadj2 hadj1 hg2 hg1)).elim

/-! #### Rank Augmentation Step (CLM Theorem 26 in Finset U) -/

private lemma rank_augmentation_one_edge {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h5 : 5 ≤ Fintype.card U) {u₀ s : U} {w₀ t : W}
    (hadj_e : G.adj u₀ w₀) (hadj_f : G.adj s t)
    {A B : Finset U} (hI : IsTightInterval G u₀ w₀ A B)
    (hscore : intervalScore (Fintype.card U) A B = edgeRank G u₀ w₀)
    (hA_ne : A ≠ ∅) (hA_max : ∀ A' B' : Finset U, IsTightInterval G u₀ w₀ A' B' →
      intervalScore (Fintype.card U) A' B' = edgeRank G u₀ w₀ → A'.card ≤ A.card)
    (hsA : s ∈ A) (hsu : s ≠ u₀) (hgood : GoodNeighbor G u₀ w₀ s t)
    (hle_rank : edgeRank G s t ≤ edgeRank G u₀ w₀) :
    TightU G u₀ w₀ B ∧
      ∃ Y : Finset U, TightU G s t Y ∧ A ∪ Y = B := by
  classical
  have hAT : TightU G u₀ w₀ A := hI.2.1.resolve_left hA_ne
  have hA_le_n : A.card + 2 ≤ Fintype.card U := hAT.2.1
  have htw : t ≠ w₀ := fun h ↦ hsu (tightU_eq_u0_of_adj_w0 hb hAT hsA (h ▸ hadj_f))
  have ht_in_NA : t ∈ nbrs (deleteEdge G u₀ w₀) A :=
    mem_nbrs.mpr ⟨s, hsA, hadj_f, fun h ↦ hsu h.1⟩
  have hrank_le : edgeRank G u₀ w₀ ≤ 2 * (Fintype.card U - A.card) := by
    rw [← hscore]; unfold intervalScore
    simp only [hA_ne, ite_false]
    split_ifs with hBU
    · omega
    · have hBT : TightU G u₀ w₀ B := hI.2.2.1.resolve_left hBU
      have := hBT.2.1; have := Finset.card_le_card hI.1.1; omega
  let isTypeL : Finset U → Prop := fun Y ↦ Y ⊆ A ∧ u₀ ∉ Y
  let isTypeR : Finset U → Prop := fun Y ↦ A ∪ Y = Finset.univ
  let Cross := Finset.univ.filter (fun Y : Finset U ↦ TightU G s t Y ∧ ¬ isTypeL Y ∧ ¬ isTypeR Y)
  have hbiU : ∀ F : Finset (Finset U), F.Nonempty → (∀ X ∈ F, TightU G s t X) →
      TightU G s t (F.biUnion id) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
    | @insert X F' hXF' ih =>
      intro _ hTall
      by_cases hF'ne : F'.Nonempty
      · rw [Finset.biUnion_insert]
        exact (tightU_inter_and_union hb (by omega)
          (hTall X (Finset.mem_insert_self _ _))
          (ih hF'ne (fun Z hZ ↦ hTall Z (Finset.mem_insert_of_mem hZ)))).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF'ne]
        simpa using hTall X (Finset.mem_insert_self _ _)
  by_cases hCross : Cross.Nonempty
  · rcases Finset.exists_min_image Cross Finset.card hCross with ⟨Y, hYmem, hYmin⟩
    rcases (Finset.mem_filter.mp hYmem).2 with ⟨hYT, hYnotL, hYnotR⟩
    have hsY : s ∈ Y := tightU_mem_u0 hb hYT
    have hsAY : s ∈ A ∩ Y := Finset.mem_inter.mpr ⟨hsA, hsY⟩
    have hAY_inter_1 : 1 ≤ (A ∩ Y).card := Finset.card_pos.mpr ⟨s, hsAY⟩
    have hAY_inter_2 : (A ∩ Y).card + 2 ≤ Fintype.card U := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := Y))
      omega
    let SubY := Finset.univ.filter (fun Y' : Finset U ↦ TightU G s t Y' ∧ Y' ⊂ Y)
    have hSubY_L : ∀ Y' ∈ SubY, isTypeL Y' := by
      intro Y' hY'm
      rcases (Finset.mem_filter.mp hY'm).2 with ⟨hY'T, hY'Y⟩
      by_contra hnotL
      have hnotR : ¬ isTypeR Y' := by
        intro hR
        apply hYnotR
        exact Finset.eq_univ_iff_forall.mpr fun x ↦ by
          have hx := Finset.eq_univ_iff_forall.mp hR x
          rcases Finset.mem_union.mp hx with hxA | hxY'
          · exact Finset.mem_union_left _ hxA
          · exact Finset.mem_union_right _ (hY'Y.1 hxY')
      have hY'C : Y' ∈ Cross := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY'T, hnotL, hnotR⟩
      have hle := hYmin Y' hY'C
      have hlt := Finset.card_lt_card hY'Y
      omega
    have hS_exists : ∃ S : Finset U, (S = ∅ ∨ TightU G s t S) ∧ S ⊆ A ∩ Y ∧
        IsTightInterval G s t S Y := by
      by_cases hSub : SubY.Nonempty
      · let S := SubY.biUnion id
        have hST : TightU G s t S := hbiU SubY hSub (fun X hX ↦ (Finset.mem_filter.mp hX).2.1)
        have hSA : S ⊆ A := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨Y', hY'm, hxY'⟩
          exact (hSubY_L Y' hY'm).1 hxY'
        have hSY : S ⊆ Y := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨Y', hY'm, hxY'⟩
          exact (Finset.mem_filter.mp hY'm).2.2.1 hxY'
        have hSu0 : u₀ ∉ S := by
          intro huS
          rcases Finset.mem_biUnion.mp huS with ⟨Y', hY'm, huY'⟩
          exact (hSubY_L Y' hY'm).2 huY'
        have hSssY : S ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨hSY, fun heq ↦
          hYnotL ⟨heq ▸ hSA, heq ▸ hSu0⟩⟩
        refine ⟨S, Or.inr hST, Finset.subset_inter hSA hSY, hSssY, Or.inr hST, Or.inr hYT, ?_⟩
        rintro C hCT ⟨hSC, hCY⟩
        have hCmem : C ∈ SubY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCT, hCY⟩
        have hCsubS : C ⊆ S := Finset.subset_biUnion_of_mem id hCmem
        exact (Finset.ssubset_iff_subset_ne.mp hSC).2 (Finset.Subset.antisymm hSC.1 hCsubS)
      · refine ⟨∅, Or.inl rfl, Finset.empty_subset _,
          Finset.empty_ssubset.mpr (Finset.card_pos.mp (by have := hYT.1; omega)),
          Or.inl rfl, Or.inr hYT, ?_⟩
        rintro C hCT ⟨_, hCY⟩
        exact hSub ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCT, hCY⟩⟩
    rcases hS_exists with ⟨S, _, hSAY, hISY⟩
    have hSY_score_le : intervalScore (Fintype.card U) S Y ≤ edgeRank G u₀ w₀ :=
      (intervalScore_le_edgeRank hISY).trans hle_rank
    have hYneU : Y ≠ Finset.univ := fun h ↦ by
      have := hYT.2.1; rw [h, Finset.card_univ] at this; omega
    have hS_le_AY : S.card ≤ (A ∩ Y).card := Finset.card_le_card hSAY
    have hcard_AY := Finset.card_union_add_card_inter A Y
    have hAUY_lt : (A ∪ Y).card < Fintype.card U := by
      have hss : A ∪ Y ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hYnotR
      simpa using Finset.card_lt_card hss
    by_cases hCase21 : (A ∪ Y).card + 1 = Fintype.card U
    · unfold intervalScore at hSY_score_le
      simp only [hYneU, ite_false] at hSY_score_le
      split_ifs at hSY_score_le with hS0
      · omega
      · omega
    · have hAUY_2 : (A ∪ Y).card + 2 ≤ Fintype.card U := by omega
      have hAUY_1 : 1 ≤ (A ∪ Y).card := Finset.card_pos.mpr ⟨s, Finset.mem_union_left _ hsA⟩
      let Gef := deleteEdge (deleteEdge G u₀ w₀) s t
      have hsub_mod := card_nbrs_union_add_inter_le Gef A Y
      have hGef_A_le : (nbrs Gef A).card ≤ A.card + 1 := by
        have h1 := Finset.card_le_card (nbrs_deleteEdge_subset (deleteEdge G u₀ w₀) s t A)
        have h2 := hAT.2.2
        dsimp only [Gef]; omega
      have hGef_Y_le : (nbrs Gef Y).card ≤ Y.card + 1 := by
        have hsubY : nbrs Gef Y ⊆ nbrs (deleteEdge G s t) Y := by
          intro w hw
          rcases mem_nbrs.mp hw with ⟨x, hx, ⟨hadj, _⟩, hst⟩
          exact mem_nbrs.mpr ⟨x, hx, hadj, hst⟩
        have h1 := Finset.card_le_card hsubY
        have h2 := hYT.2.2
        omega
      have hGef_inter_ge : (A ∩ Y).card + 1 ≤ (nbrs Gef (A ∩ Y)).card := hgood (A ∩ Y) hAY_inter_1 hAY_inter_2
      have hGef_union_ge : (A ∪ Y).card + 1 ≤ (nbrs Gef (A ∪ Y)).card := hgood (A ∪ Y) hAUY_1 hAUY_2
      have hGef_A_eq : nbrs Gef A = nbrs (deleteEdge G u₀ w₀) A := by
        refine Finset.eq_of_subset_of_card_le (nbrs_deleteEdge_subset (deleteEdge G u₀ w₀) s t A) ?_
        have h2 := hAT.2.2
        omega
      have ht_in_Gef_AUY : t ∈ nbrs Gef (A ∪ Y) := by
        rw [nbrs_union]
        exact Finset.mem_union_left _ (hGef_A_eq.symm ▸ ht_in_NA)
      have hAUY_nbrs_eq : nbrs Gef (A ∪ Y) = nbrs (deleteEdge G u₀ w₀) (A ∪ Y) :=
        nbrs_deleteEdge_eq_of_mem_w0 (deleteEdge G u₀ w₀) s t ht_in_Gef_AUY
      have hAUY_tight : TightU G u₀ w₀ (A ∪ Y) := ⟨hAUY_1, hAUY_2, by rw [← hAUY_nbrs_eq]; omega⟩
      have hu0_not_Y : u₀ ∉ Y := by
        intro huY
        have hw0_in_GfY : w₀ ∈ nbrs (deleteEdge G s t) Y :=
          mem_nbrs.mpr ⟨u₀, huY, hadj_e, fun h ↦ htw h.2.symm⟩
        have hw0_not_GefY : w₀ ∉ nbrs Gef Y := by
          intro hw
          rcases mem_nbrs.mp hw with ⟨x, hxY, ⟨hadj, hne⟩, _⟩
          have hx_eq : x = u₀ := tightU_eq_u0_of_adj_w0 hb hAUY_tight (Finset.mem_union_right _ hxY) hadj
          exact hne ⟨hx_eq, rfl⟩
        have hsub : nbrs Gef Y ⊆ (nbrs (deleteEdge G s t) Y).erase w₀ := by
          intro w hw
          refine Finset.mem_erase.mpr ⟨fun h ↦ hw0_not_GefY (h ▸ hw), ?_⟩
          rcases mem_nbrs.mp hw with ⟨x, hx, ⟨hadj, _⟩, hst⟩
          exact mem_nbrs.mpr ⟨x, hx, hadj, hst⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hw0_in_GfY, hYT.2.2] at hle
        have hge : Y.card + 1 ≤ (nbrs Gef Y).card := hgood Y hYT.1 hYT.2.1
        omega
      have hA_ss_AUY : A ⊂ A ∪ Y := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
        apply hYnotL
        exact ⟨Finset.union_eq_left.mp heq.symm, hu0_not_Y⟩
      have hBneU : B ≠ Finset.univ := by
        intro hBU
        subst hBU
        exact hI.2.2.2 (A ∪ Y) hAUY_tight ⟨hA_ss_AUY, Finset.ssubset_univ_iff.mpr hYnotR⟩
      have hBT : TightU G u₀ w₀ B := hI.2.2.1.resolve_left hBneU
      have hrank_eq : edgeRank G u₀ w₀ = 2 * (B.card - A.card) + 3 := by
        rw [← hscore]; simp [intervalScore, hA_ne, hBneU]
      rcases tightU_inter_and_union hb (by omega) hBT hAUY_tight with ⟨hBI_tight, hBU_tight⟩
      have hA_sub_BI : A ⊆ B ∩ (A ∪ Y) := Finset.subset_inter hI.1.1 Finset.subset_union_left
      have hBI_sub_B : B ∩ (A ∪ Y) ⊆ B := Finset.inter_subset_left
      by_cases hBI_eq_B : B ∩ (A ∪ Y) = B
      · have hB_sub_AUY : B ⊆ A ∪ Y := Finset.inter_eq_left.mp hBI_eq_B
        have hB_le_AUY : B.card ≤ (A ∪ Y).card := Finset.card_le_card hB_sub_AUY
        have hA_le_B : A.card ≤ B.card := Finset.card_le_card hI.1.1
        have hS_le_Y : S.card ≤ Y.card := Finset.card_le_card hISY.1.1
        unfold intervalScore at hSY_score_le
        simp only [hYneU, ite_false] at hSY_score_le
        rw [hrank_eq] at hSY_score_le
        split_ifs at hSY_score_le with hS0
        · omega
        · have hAUY_eq_B : A ∪ Y = B :=
            (Finset.eq_of_subset_of_card_le hB_sub_AUY (by omega)).symm
          exact ⟨hBT, Y, hYT, hAUY_eq_B⟩
      · have hBI_eq_A : B ∩ (A ∪ Y) = A := by
          by_contra hneA
          exact hI.2.2.2 (B ∩ (A ∪ Y)) hBI_tight
            ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub_BI, Ne.symm hneA⟩,
             Finset.ssubset_iff_subset_ne.mpr ⟨hBI_sub_B, hBI_eq_B⟩⟩
        let A' := A ∪ Y
        let B' := B ∪ A'
        have hcard_BA' : B'.card + A.card = B.card + A'.card := by
          have := Finset.card_union_add_card_inter B A'
          dsimp only [A', B'] at this ⊢
          rw [hBI_eq_A] at this
          exact this
        have hA_le_B : A.card ≤ B.card := Finset.card_le_card hI.1.1
        have hA'_le_B' : A'.card ≤ B'.card := Finset.card_le_card Finset.subset_union_right
        have hdiff_eq : B'.card - A'.card = B.card - A.card := by omega
        have hA'ssB' : A' ⊂ B' := by
          have hlt : A'.card < B'.card := by
            have := Finset.card_lt_card hI.1; omega
          exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h ↦ by rw [h] at hlt; omega⟩
        have hI' : IsTightInterval G u₀ w₀ A' B' := by
          refine ⟨hA'ssB', Or.inr hAUY_tight, Or.inr hBU_tight, ?_⟩
          rintro C hCT ⟨hA'C, hCB'⟩
          rcases tightU_inter_and_union hb (by omega) hCT hBT with ⟨hCB_inter, _⟩
          have hA_sub_CB : A ⊆ C ∩ B :=
            Finset.subset_inter (Finset.subset_union_left.trans hA'C.1) hI.1.1
          by_cases hCB_eq_B : C ∩ B = B
          · have hB_sub_C : B ⊆ C := Finset.inter_eq_right.mp hCB_eq_B
            have hB'_sub_C : B' ⊆ C := Finset.union_subset hB_sub_C hA'C.1
            exact (Finset.ssubset_iff_subset_ne.mp hCB').2 (Finset.Subset.antisymm hCB'.1 hB'_sub_C)
          · have hCB_eq_A : C ∩ B = A := by
              by_contra hneA
              exact hI.2.2.2 (C ∩ B) hCB_inter
                ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub_CB, Ne.symm hneA⟩,
                 Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hCB_eq_B⟩⟩
            have hCB_u_eq : C ∪ B = B' := by
              apply Finset.Subset.antisymm
              · exact Finset.union_subset hCB'.1 Finset.subset_union_left
              · exact Finset.union_subset Finset.subset_union_right (hA'C.1.trans Finset.subset_union_left)
            have hcard_CB := Finset.card_union_add_card_inter C B
            rw [hCB_u_eq, hCB_eq_A] at hcard_CB
            have hlt := Finset.card_lt_card hA'C
            omega
        have hA'ne0 : A' ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have : 1 ≤ A'.card := hAUY_tight.1; omega))
        have hB'neU : B' ≠ Finset.univ := fun h ↦ by
          have h2 : B'.card + 2 ≤ Fintype.card U := hBU_tight.2.1
          rw [h, Finset.card_univ] at h2
          exact absurd h2 (by omega)
        have hscore' : intervalScore (Fintype.card U) A' B' = edgeRank G u₀ w₀ := by
          simp only [intervalScore, hA'ne0, hB'neU, ite_false, hdiff_eq, hrank_eq]
        have hleA := hA_max A' B' hI' hscore'
        have hltA : A.card < A'.card := Finset.card_lt_card hA_ss_AUY
        omega
  · -- Case 1: No Y ∈ TightU G s t crosses A
    have hAllLR : ∀ Y : Finset U, TightU G s t Y → isTypeL Y ∨ isTypeR Y := by
      intro Y hYT
      by_contra hnot
      push Not at hnot
      exact hCross ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYT, hnot.1, hnot.2⟩⟩
    let FamL := Finset.univ.filter (fun Y : Finset U ↦ TightU G s t Y ∧ isTypeL Y)
    let FamR := Finset.univ.filter (fun Y : Finset U ↦ TightU G s t Y ∧ isTypeR Y)
    have hbiI : ∀ (F : Finset (Finset U)) (hFne : F.Nonempty), (∀ X ∈ F, TightU G s t X) →
        TightU G s t (F.inf' hFne id) := by
      intro F hFne
      induction hFne using Finset.Nonempty.cons_induction with
      | singleton X => intro hT; simpa using hT X (Finset.mem_singleton_self _)
      | cons X F' hXF' hF'ne ih =>
        intro hTall
        rw [Finset.inf'_cons]
        exact (tightU_inter_and_union hb (by omega)
          (hTall X (Finset.mem_cons_self _ _))
          (ih (fun Z hZ ↦ hTall Z (Finset.mem_cons.mpr (Or.inr hZ))))).1
    let Smax : Finset U := if FamL.Nonempty then FamL.biUnion id else ∅
    have hSmax_or : Smax = ∅ ∨ TightU G s t Smax := by
      by_cases hL : FamL.Nonempty
      · refine Or.inr ?_
        simp only [Smax, hL, ite_true]
        exact hbiU FamL hL (fun X hX ↦ (Finset.mem_filter.mp hX).2.1)
      · exact Or.inl (by simp [Smax, hL])
    have hSmax_sub_A : Smax ⊆ A := by
      by_cases hL : FamL.Nonempty
      · simp only [Smax, hL, ite_true]
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨Y, hYm, hxY⟩
        exact (Finset.mem_filter.mp hYm).2.2.1 hxY
      · simp [Smax, hL]
    have hSmax_no_u0 : u₀ ∉ Smax := by
      by_cases hL : FamL.Nonempty
      · simp only [Smax, hL, ite_true]
        intro hu
        rcases Finset.mem_biUnion.mp hu with ⟨Y, hYm, huY⟩
        exact (Finset.mem_filter.mp hYm).2.2.2 huY
      · simp [Smax, hL]
    have hSmax_lt_A : Smax.card + 1 ≤ A.card := by
      have hu0A := tightU_mem_u0 hb hAT
      have hss : Smax ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hSmax_sub_A, fun h ↦ hSmax_no_u0 (h ▸ hu0A)⟩
      exact Finset.card_lt_card hss
    have hL_sub_Smax : ∀ C : Finset U, TightU G s t C → isTypeL C → C ⊆ Smax := by
      intro C hCT hCL
      have hCm : C ∈ FamL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCT, hCL⟩
      have hL : FamL.Nonempty := ⟨C, hCm⟩
      simp only [Smax, hL, ite_true]
      exact Finset.subset_biUnion_of_mem id hCm
    by_cases hR : FamR.Nonempty
    · let Tmin := FamR.inf' hR id
      have hTmin_T : TightU G s t Tmin := hbiI FamR hR (fun X hX ↦ (Finset.mem_filter.mp hX).2.1)
      have hTmin_R : isTypeR Tmin := by
        refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
        by_cases hxA : x ∈ A
        · exact Finset.mem_union_left _ hxA
        · refine Finset.mem_union_right _ ?_
          rw [Finset.mem_inf']
          intro Y hYm
          have hYR := (Finset.mem_filter.mp hYm).2.2
          have := Finset.eq_univ_iff_forall.mp hYR x
          exact (Finset.mem_union.mp this).resolve_left hxA
      let Bstar := Tmin ∪ Smax
      have hBstar_T : TightU G s t Bstar := by
        rcases hSmax_or with hS0 | hST
        · simpa [Bstar, hS0] using hTmin_T
        · exact (tightU_inter_and_union hb (by omega) hTmin_T hST).2
      have hAc_sub_Bstar : Aᶜ ⊆ Bstar := by
        intro x hx
        have hxA : x ∉ A := Finset.mem_compl.mp hx
        have hxT := (Finset.mem_union.mp (Finset.eq_univ_iff_forall.mp hTmin_R x)).resolve_left hxA
        exact Finset.mem_union_left _ hxT
      have hDisj : Disjoint Aᶜ Smax := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_compl.mp hx1) (hSmax_sub_A hx2)
      have hAcU_sub : Aᶜ ∪ Smax ⊆ Bstar := Finset.union_subset hAc_sub_Bstar Finset.subset_union_right
      have hcard_le : Aᶜ.card + Smax.card ≤ Bstar.card := by
        rw [← Finset.card_union_of_disjoint hDisj]
        exact Finset.card_le_card hAcU_sub
      have hSmax_ss_Bstar : Smax ⊂ Bstar := by
        have hAc_pos : 0 < Aᶜ.card := by rw [Finset.card_compl]; omega
        exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h ↦ by rw [h] at hcard_le; omega⟩
      have hI_star : IsTightInterval G s t Smax Bstar := by
        refine ⟨hSmax_ss_Bstar, hSmax_or, Or.inr hBstar_T, ?_⟩
        rintro C hCT ⟨hSmaxC, hCBstar⟩
        rcases hAllLR C hCT with hCL | hCR
        · have hsub := hL_sub_Smax C hCT hCL
          exact (Finset.ssubset_iff_subset_ne.mp hSmaxC).2 (Finset.Subset.antisymm hSmaxC.1 hsub)
        · have hCm : C ∈ FamR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCT, hCR⟩
          have hTmin_sub : Tmin ⊆ C := Finset.inf'_le id hCm
          have hBstar_sub : Bstar ⊆ C := Finset.union_subset hTmin_sub hSmaxC.1
          exact (Finset.ssubset_iff_subset_ne.mp hCBstar).2 (Finset.Subset.antisymm hCBstar.1 hBstar_sub)
      have hscore_le := (intervalScore_le_edgeRank hI_star).trans hle_rank
      have hBstar_neU : Bstar ≠ Finset.univ := fun h ↦ by
        have := hBstar_T.2.1; rw [h, Finset.card_univ] at this; omega
      have hAc_card : Aᶜ.card = Fintype.card U - A.card := Finset.card_compl A
      unfold intervalScore at hscore_le
      simp only [hBstar_neU, ite_false] at hscore_le
      split_ifs at hscore_le with hS0
      · have hsB : s ∈ Bstar := tightU_mem_u0 hb hBstar_T
        have hs_not_Ac : s ∉ Aᶜ := by simp [hsA]
        have hsub : insert s Aᶜ ⊆ Bstar := Finset.insert_subset_iff.mpr ⟨hsB, hAc_sub_Bstar⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hs_not_Ac, hAc_card] at hle
        omega
      · omega
    · have hSmax_ss_U : Smax ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦
        hSmax_no_u0 (h ▸ Finset.mem_univ u₀)
      have hI_star : IsTightInterval G s t Smax Finset.univ := by
        refine ⟨hSmax_ss_U, hSmax_or, Or.inl rfl, ?_⟩
        rintro C hCT ⟨hSmaxC, _⟩
        rcases hAllLR C hCT with hCL | hCR
        · have hsub := hL_sub_Smax C hCT hCL
          exact (Finset.ssubset_iff_subset_ne.mp hSmaxC).2 (Finset.Subset.antisymm hSmaxC.1 hsub)
        · exact hR ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCT, hCR⟩⟩
      have hscore_le := (intervalScore_le_edgeRank hI_star).trans hle_rank
      unfold intervalScore at hscore_le
      simp only [ite_true] at hscore_le
      split_ifs at hscore_le with hS0
      · have := hAT.1; omega
      · omega

/-! #### Final two-neighbor Hall contradiction -/

private lemma no_max_rank_large_left_shore {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hb : G.IsBrace)
    (h5 : 5 ≤ Fintype.card U) {u₀ : U} {w₀ : W} (hadj : G.adj u₀ w₀)
    (hmax_e : ∀ u : U, ∀ w : W, G.adj u w → edgeRank G u w ≤ edgeRank G u₀ w₀)
    (hexA : ∃ A B : Finset U, IsTightInterval G u₀ w₀ A B ∧
      intervalScore (Fintype.card U) A B = edgeRank G u₀ w₀ ∧ A ≠ ∅ ∧ 2 ≤ A.card) :
    False := by
  classical
  let _ := G.decAdj
  let MaxInt := Finset.univ.filter (fun p : Finset U × Finset U ↦
    IsTightInterval G u₀ w₀ p.1 p.2 ∧ intervalScore (Fintype.card U) p.1 p.2 = edgeRank G u₀ w₀)
  rcases hexA with ⟨A₀, B₀, hI₀, hsc₀, _, hA₀2⟩
  have hMax_ne : MaxInt.Nonempty := ⟨(A₀, B₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀, hsc₀⟩⟩
  rcases Finset.exists_max_image MaxInt (fun p ↦ p.1.card) hMax_ne with ⟨⟨A, B⟩, hABm, hABmax⟩
  rcases (Finset.mem_filter.mp hABm).2 with ⟨hI, hscore⟩
  dsimp only at hI hscore
  have hA2 : 2 ≤ A.card := le_trans hA₀2 (hABmax (A₀, B₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀, hsc₀⟩))
  have hAne : A ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by omega))
  have hAmax : ∀ A' B' : Finset U, IsTightInterval G u₀ w₀ A' B' →
      intervalScore (Fintype.card U) A' B' = edgeRank G u₀ w₀ → A'.card ≤ A.card := by
    intro A' B' hI' hsc'
    exact hABmax (A', B') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI', hsc'⟩)
  have hAT : TightU G u₀ w₀ A := hI.2.1.resolve_left hAne
  have hu0A : u₀ ∈ A := tightU_mem_u0 hb hAT
  have hAs_pos : 0 < (A.erase u₀).card := by rw [Finset.card_erase_of_mem hu0A]; omega
  rcases Finset.card_pos.mp hAs_pos with ⟨s, hs_er⟩
  rcases Finset.mem_erase.mp hs_er with ⟨hsu, hsA⟩
  rcases exists_two_good_neighbors hb (by omega) hsu with ⟨t₁, t₂, ht12, hst₁, hst₂, hgood₁, hgood₂⟩
  rcases rank_augmentation_one_edge hb h5 hadj hst₁ hI hscore hAne hAmax hsA hsu hgood₁
    (hmax_e s t₁ hst₁) with ⟨hBT, Y, hYT, hAYB⟩
  rcases rank_augmentation_one_edge hb h5 hadj hst₂ hI hscore hAne hAmax hsA hsu hgood₂
    (hmax_e s t₂ hst₂) with ⟨_, Z, hZT, hAZB⟩
  have hBc2 : 2 ≤ Bᶜ.card := by rw [Finset.card_compl]; have := hBT.2.1; omega
  rcases Finset.card_pos.mp (by omega : 0 < Bᶜ.card) with ⟨a₁, ha₁⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁]; omega : 0 < (Bᶜ.erase a₁).card) with ⟨a₂, ha₂⟩
  have ha12 : a₁ ≠ a₂ := (Finset.mem_erase.mp ha₂).1.symm
  have ha₁B : a₁ ∉ B := Finset.mem_compl.mp ha₁
  have ha₂B : a₂ ∉ B := Finset.mem_compl.mp (Finset.mem_erase.mp ha₂).2
  have hNA_ss_NB : nbrs (deleteEdge G u₀ w₀) A ⊂ nbrs (deleteEdge G u₀ w₀) B := by
    have hsub : nbrs (deleteEdge G u₀ w₀) A ⊆ nbrs (deleteEdge G u₀ w₀) B := by
      intro w hw; rcases mem_nbrs.mp hw with ⟨u, hu, h⟩; exact mem_nbrs.mpr ⟨u, hI.1.1 hu, h⟩
    have hlt : (nbrs (deleteEdge G u₀ w₀) A).card < (nbrs (deleteEdge G u₀ w₀) B).card := by
      have := Finset.card_lt_card hI.1; rw [hAT.2.2, hBT.2.2]; omega
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ by rw [h] at hlt; omega⟩
  rcases Finset.exists_of_ssubset hNA_ss_NB with ⟨b₁, hb₁NB, hb₁NA⟩
  have hNs3 := degU_ge_three_of_isBrace' hb (by omega) s
  let Ns := Finset.univ.filter (fun w : W ↦ G.adj s w)
  have ht₁Ns : t₁ ∈ Ns := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst₁⟩
  have ht₂Ns : t₂ ∈ Ns.erase t₁ := Finset.mem_erase.mpr ⟨ht12.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst₂⟩⟩
  have hNs_er2 : 0 < ((Ns.erase t₁).erase t₂).card := by
    rw [Finset.card_erase_of_mem ht₂Ns, Finset.card_erase_of_mem ht₁Ns]
    dsimp only [Ns]; omega
  rcases Finset.card_pos.mp hNs_er2 with ⟨b₂, hb₂m⟩
  have hb₂t₂ : b₂ ≠ t₂ := (Finset.mem_erase.mp hb₂m).1
  have hb₂t₁ : b₂ ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₂m).2).1
  have hsb₂ : G.adj s b₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb₂m).2).2).2
  have hb₂NA : b₂ ∈ nbrs (deleteEdge G u₀ w₀) A := mem_nbrs.mpr ⟨s, hsA, hsb₂, fun h ↦ hsu h.1⟩
  have hb12 : b₁ ≠ b₂ := fun h ↦ hb₁NA (h ▸ hb₂NA)
  have ht₁NA : t₁ ∈ nbrs (deleteEdge G u₀ w₀) A := mem_nbrs.mpr ⟨s, hsA, hst₁, fun h ↦ hsu h.1⟩
  have ht₂NA : t₂ ∈ nbrs (deleteEdge G u₀ w₀) A := mem_nbrs.mpr ⟨s, hsA, hst₂, fun h ↦ hsu h.1⟩
  have hb₁t₁ : b₁ ≠ t₁ := fun h ↦ hb₁NA (h ▸ ht₁NA)
  have hb₁t₂ : b₁ ≠ t₂ := fun h ↦ hb₁NA (h ▸ ht₂NA)
  rcases mem_nbrs.mp hb₁NB with ⟨x₁, hx₁B, hx₁b₁, hx₁ne⟩
  have hx₁notA : x₁ ∉ A := fun hxA ↦ hb₁NA (mem_nbrs.mpr ⟨x₁, hxA, hx₁b₁, hx₁ne⟩)
  have hx₁Y : x₁ ∈ Y := (Finset.mem_union.mp (hAYB.symm ▸ hx₁B)).resolve_left hx₁notA
  have hx₁Z : x₁ ∈ Z := (Finset.mem_union.mp (hAZB.symm ▸ hx₁B)).resolve_left hx₁notA
  have hb₁NY : b₁ ∈ nbrs (deleteEdge G s t₁) Y := mem_nbrs.mpr ⟨x₁, hx₁Y, hx₁b₁, fun h ↦ hb₁t₁ h.2⟩
  have hb₁NZ : b₁ ∈ nbrs (deleteEdge G s t₂) Z := mem_nbrs.mpr ⟨x₁, hx₁Z, hx₁b₁, fun h ↦ hb₁t₂ h.2⟩
  have hsY : s ∈ Y := tightU_mem_u0 hb hYT
  have hsZ : s ∈ Z := tightU_mem_u0 hb hZT
  have hb₂NY : b₂ ∈ nbrs (deleteEdge G s t₁) Y := mem_nbrs.mpr ⟨s, hsY, hsb₂, fun h ↦ hb₂t₁ h.2⟩
  have hb₂NZ : b₂ ∈ nbrs (deleteEdge G s t₂) Z := mem_nbrs.mpr ⟨s, hsZ, hsb₂, fun h ↦ hb₂t₂ h.2⟩
  let U' := {x : U // x ≠ a₁ ∧ x ≠ a₂}
  let W' := {y : W // y ≠ b₁ ∧ y ≠ b₂}
  let adj' : U' → Finset W' := fun x ↦ Finset.univ.filter (fun y : W' ↦ G.adj x.val y.val)
  have hHall : ∀ K : Finset U', K.card ≤ (K.biUnion adj').card := by
    intro K
    by_cases hKne : K.Nonempty
    · let K₀ : Finset U := K.map ⟨Subtype.val, Subtype.val_injective⟩
      have hK₀_card : K₀.card = K.card := Finset.card_map _
      have ha₁K₀ : a₁ ∉ K₀ := by
        intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩; exact x.prop.1 (by simpa using hx)
      have ha₂K₀ : a₂ ∉ K₀ := by
        intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩; exact x.prop.2 (by simpa using hx)
      have hK₀_le : K₀.card + 2 ≤ Fintype.card U := by
        have hsub : K₀ ⊆ (Finset.univ.erase a₁).erase a₂ := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun h ↦ ha₂K₀ (h ▸ hx),
            Finset.mem_erase.mpr ⟨fun h ↦ ha₁K₀ (h ▸ hx), Finset.mem_univ _⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
        omega
      have hN_ge := card_nbrs_ge_of_isBrace hb (by rw [hK₀_card]; exact hKne.card_pos) hK₀_le
      have hsubW : ((nbrs G K₀).erase b₁).erase b₂ ⊆
          (K.biUnion adj').map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwb₂, hw'⟩
        rcases Finset.mem_erase.mp hw' with ⟨hwb₁, hwN⟩
        rcases mem_nbrs.mp hwN with ⟨u, huK₀, hadj_uw⟩
        rcases Finset.mem_map.mp huK₀ with ⟨x, hxK, rfl⟩
        exact Finset.mem_map.mpr ⟨⟨w, hwb₁, hwb₂⟩,
          Finset.mem_biUnion.mpr ⟨x, hxK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_uw⟩⟩, rfl⟩
      have hleW := Finset.card_le_card hsubW
      rw [Finset.card_map] at hleW
      have he1 := Finset.pred_card_le_card_erase (s := nbrs G K₀) (a := b₁)
      have he2 := Finset.pred_card_le_card_erase (s := (nbrs G K₀).erase b₁) (a := b₂)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hKne]
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective adj').mp hHall with ⟨M, hMinj, hMadj⟩
  have hMs_eq : ∀ (t : W) (T : Finset U), TightU G s t T → T ⊆ B →
      b₁ ∈ nbrs (deleteEdge G s t) T → b₂ ∈ nbrs (deleteEdge G s t) T →
      (M ⟨s, fun h ↦ ha₁B (h ▸ hI.1.1 hsA), fun h ↦ ha₂B (h ▸ hI.1.1 hsA)⟩).val = t := by
    intro t T hTT hTB hb₁NT hb₂NT
    let T' : Finset U' := Finset.univ.filter (fun x : U' ↦ x.val ∈ T)
    have hT'_card : T'.card = T.card := by
      have hbij : T'.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
        ext x
        simp only [Finset.mem_map, T', Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          exact ⟨⟨x, fun h ↦ ha₁B (h ▸ hTB hx), fun h ↦ ha₂B (h ▸ hTB hx)⟩, hx, rfl⟩
      rw [← hbij, Finset.card_map]
    let R : Finset W := ((nbrs (deleteEdge G s t) T).erase b₁).erase b₂
    have hR_card : R.card + 2 = T.card + 1 := by
      dsimp only [R]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, hb₂NT⟩),
          Finset.card_erase_of_mem hb₁NT, hTT.2.2]
      have := hTT.1; omega
    let img := T'.image (fun x : U' ↦ (M x).val)
    have himg_card : img.card = T.card := by
      dsimp only [img]
      rw [Finset.card_image_of_injective _ (fun x y h ↦ hMinj (Subtype.ext h)), hT'_card]
    have hnot_sub : ¬ img ⊆ R := fun hsub ↦ by
      have := Finset.card_le_card hsub; omega
    rcases Finset.not_subset.mp hnot_sub with ⟨w, hw_img, hw_notR⟩
    rcases Finset.mem_image.mp hw_img with ⟨x, hxT', rfl⟩
    have hxT : x.val ∈ T := (Finset.mem_filter.mp hxT').2
    have hMx_adj : G.adj x.val (M x).val := (Finset.mem_filter.mp (hMadj x)).2
    have hMx_not_NT : (M x).val ∉ nbrs (deleteEdge G s t) T := by
      intro hmem
      exact hw_notR (Finset.mem_erase.mpr ⟨(M x).prop.2, Finset.mem_erase.mpr ⟨(M x).prop.1, hmem⟩⟩)
    have hxeq : x.val = s ∧ (M x).val = t := by
      by_contra hne
      exact hMx_not_NT (mem_nbrs.mpr ⟨x.val, hxT, hMx_adj, hne⟩)
    have hx_sub : x = ⟨s, fun h ↦ ha₁B (h ▸ hI.1.1 hsA), fun h ↦ ha₂B (h ▸ hI.1.1 hsA)⟩ :=
      Subtype.ext hxeq.1
    rw [← hx_sub]
    exact hxeq.2
  have hYsubB : Y ⊆ B := hAYB ▸ Finset.subset_union_right
  have hZsubB : Z ⊆ B := hAZB ▸ Finset.subset_union_right
  have h1 := hMs_eq t₁ Y hYT hYsubB hb₁NY hb₂NY
  have h2 := hMs_eq t₂ Z hZT hZsubB hb₁NZ hb₂NZ
  exact ht12 (h1.symm.trans h2)

end CLMThinEdge

/-- **Uniform Thin-Edge Existence Theorem for Braces (Carvalho–Lucchesi–Murty 2015, all 5 ≤ |U|):**
Every bipartite brace G with 5 ≤ |U| has a thin edge (u₀, w₀). -/
theorem exists_thinEdge_of_isBrace {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hb : G.IsBrace) (h5 : 5 ≤ Fintype.card U) :
    ∃ u₀ : U, ∃ w₀ : W, IsThinEdge G u₀ w₀ := by
  classical
  have hUpos : 0 < Fintype.card U := by omega
  rcases Fintype.card_pos_iff.mp hUpos with ⟨u_init⟩
  have hd_init := degU_ge_three_of_isBrace' hb (by omega) u_init
  let _ := G.decAdj
  rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun w : W ↦ G.adj u_init w)).card) with ⟨w_init, hw_init⟩
  have hadj_init : G.adj u_init w_init := (Finset.mem_filter.mp hw_init).2
  have hE_ne : (edgeFinset G).Nonempty := ⟨(u_init, w_init), mem_edgeFinset.mpr hadj_init⟩
  rcases Finset.exists_max_image (edgeFinset G) (fun e ↦ edgeRank G e.1 e.2) hE_ne with
    ⟨⟨u₀, w₀⟩, he_mem, he_max⟩
  have hadj : G.adj u₀ w₀ := mem_edgeFinset.mp he_mem
  have hmax_e : ∀ u : U, ∀ w : W, G.adj u w → edgeRank G u w ≤ edgeRank G u₀ w₀ :=
    fun u w h ↦ he_max (u, w) (mem_edgeFinset.mpr h)
  by_contra hno_thin
  push Not at hno_thin
  have hnot_e : ¬ IsThinEdge G u₀ w₀ := hno_thin u₀ w₀
  rcases exists_max_tightInterval G (by omega) u₀ w₀ with ⟨A, B, hI, hscore⟩
  rcases interval_has_large_shore_of_not_thin hb h5 hadj hnot_e hI with ⟨hAne, hA2⟩ | ⟨hBneU, hB3⟩
  · exact no_max_rank_large_left_shore hb h5 hadj hmax_e ⟨A, B, hI, hscore, hAne, hA2⟩
  · have hBT : TightU G u₀ w₀ B := hI.2.2.1.resolve_left hBneU
    have hW5 : 5 ≤ Fintype.card W := by rw [← hb.1]; exact h5
    have hmax_dual : ∀ w : W, ∀ u : U, G.dual.adj w u → edgeRank G.dual w u ≤ edgeRank G.dual w₀ u₀ := by
      intro w u h
      rw [edgeRank_dual hb (by omega) u w, edgeRank_dual hb (by omega) u₀ w₀]
      exact hmax_e u w h
    let B' := (nbrs (deleteEdge G u₀ w₀) B)ᶜ
    have hdB := tightU_dual_compl hb hBT
    have hB'T : TightU G.dual w₀ u₀ B' := hdB.1
    have hB'sum : B'.card + B.card + 1 = Fintype.card U := hdB.2.1
    have hB'2 : 2 ≤ B'.card := by omega
    have hB'ne : B' ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by omega))
    let A' : Finset W := if A = ∅ then Finset.univ else (nbrs (deleteEdge G u₀ w₀) A)ᶜ
    have hA'_or : A' = Finset.univ ∨ TightU G.dual w₀ u₀ A' := by
      rcases hI.2.1 with rfl | hAT
      · exact Or.inl (by simp [A'])
      · have hAne : A ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have := hAT.1; omega))
        simp only [A', hAne, ite_false]
        exact Or.inr (tightU_dual_compl hb hAT).1
    have hB'ssA' : B' ⊂ A' := by
      rcases hI.2.1 with rfl | hAT
      · simp only [A', ite_true]
        exact Finset.ssubset_univ_iff.mpr (fun h ↦ by
          have := hB'T.2.1; rw [h, Finset.card_univ] at this; omega)
      · have hAne : A ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have := hAT.1; omega))
        simp only [A', hAne, ite_false]
        have hsubN : nbrs (deleteEdge G u₀ w₀) A ⊆ nbrs (deleteEdge G u₀ w₀) B := by
          intro w hw; rcases mem_nbrs.mp hw with ⟨u, hu, h⟩; exact mem_nbrs.mpr ⟨u, hI.1.1 hu, h⟩
        have hsubC : B' ⊆ (nbrs (deleteEdge G u₀ w₀) A)ᶜ := Finset.compl_subset_compl.mpr hsubN
        have hAsum := (tightU_dual_compl hb hAT).2.1
        have hlt : B'.card < (nbrs (deleteEdge G u₀ w₀) A)ᶜ.card := by
          have := Finset.card_lt_card hI.1; omega
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubC, fun h ↦ by rw [h] at hlt; omega⟩
    have hI_dual : IsTightInterval G.dual w₀ u₀ B' A' := by
      refine ⟨hB'ssA', Or.inr hB'T, hA'_or, ?_⟩
      rintro C' hC' ⟨hB'C', hC'A'⟩
      have hdC := tightU_dual_compl (isBrace_dual hb) hC'
      let C := (nbrs (deleteEdge G.dual w₀ u₀) C')ᶜ
      have hCT : TightU G u₀ w₀ C := hdC.1
      have hCsum : C.card + C'.card + 1 = Fintype.card W := hdC.2.1
      have hUW := hb.1
      have hAC : A ⊂ C := by
        rcases hI.2.1 with rfl | hAT
        · exact Finset.empty_ssubset.mpr (Finset.card_pos.mp (by have := hCT.1; omega))
        · have hAne : A ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have := hAT.1; omega))
          have hA'eq : A' = (nbrs (deleteEdge G u₀ w₀) A)ᶜ := by simp [A', hAne]
          have hsubN : nbrs (deleteEdge G.dual w₀ u₀) C' ⊆ nbrs (deleteEdge G.dual w₀ u₀) A' := by
            intro u hu; rcases mem_nbrs.mp hu with ⟨w, hw, h⟩; exact mem_nbrs.mpr ⟨w, hC'A'.1 hw, h⟩
          have hAeq : (nbrs (deleteEdge G.dual w₀ u₀) A')ᶜ = A := by
            rw [hA'eq]; exact (tightU_dual_compl hb hAT).2.2
          have hsub : A ⊆ C := hAeq ▸ Finset.compl_subset_compl.mpr hsubN
          have hAsum := (tightU_dual_compl hb hAT).2.1
          have hlt : A.card < C.card := by
            have := Finset.card_lt_card hC'A'; rw [hA'eq] at this; omega
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ by rw [h] at hlt; omega⟩
      have hCB : C ⊂ B := by
        have hsubN : nbrs (deleteEdge G.dual w₀ u₀) B' ⊆ nbrs (deleteEdge G.dual w₀ u₀) C' := by
          intro u hu; rcases mem_nbrs.mp hu with ⟨w, hw, h⟩; exact mem_nbrs.mpr ⟨w, hB'C'.1 hw, h⟩
        have hBeq : (nbrs (deleteEdge G.dual w₀ u₀) B')ᶜ = B := hdB.2.2
        have hsub : C ⊆ B := hBeq ▸ Finset.compl_subset_compl.mpr hsubN
        have hlt : C.card < B.card := by
          have := Finset.card_lt_card hB'C'; omega
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ by rw [h] at hlt; omega⟩
      exact hI.2.2.2 C hCT ⟨hAC, hCB⟩
    have hscore_dual : intervalScore (Fintype.card W) B' A' = edgeRank G.dual w₀ u₀ := by
      rw [edgeRank_dual hb (by omega) u₀ w₀, ← hscore]
      have hUW := hb.1
      rcases hI.2.1 with rfl | hAT
      · simp only [A', ite_true, intervalScore, hB'ne, hBneU, ite_false]
        omega
      · have hAne : A ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by have := hAT.1; omega))
        have hA'eq : A' = (nbrs (deleteEdge G u₀ w₀) A)ᶜ := by simp [A', hAne]
        have hA'T : TightU G.dual w₀ u₀ A' := hA'eq ▸ (tightU_dual_compl hb hAT).1
        have hA'neU : A' ≠ Finset.univ := fun h ↦ by
          have := hA'T.2.1; rw [h, Finset.card_univ] at this; omega
        have hAsum : A'.card + A.card + 1 = Fintype.card U := hA'eq ▸ (tightU_dual_compl hb hAT).2.1
        simp only [intervalScore, hAne, hBneU, hB'ne, hA'neU, ite_false]
        omega
    exact no_max_rank_large_left_shore (isBrace_dual hb) hW5 hadj hmax_dual
      ⟨B', A', hI_dual, hscore_dual, hB'ne, hB'2⟩

/-- **Complete McCuaigMinimalThinEdgeDichotomy for all 5 ≤ |U|:**
Every brace-minimal bipartite brace G with 5 ≤ |U| is either a McCuaig primitive brace
or has a thin edge. -/
theorem mcCuaigMinimalThinEdgeDichotomy : McCuaigMinimalThinEdgeDichotomy :=
  fun _ h5 hmin ↦ Or.inr (exists_thinEdge_of_isBrace hmin.1 h5)

/-- **Complete McCuaigThinEdgeDichotomy for all 5 ≤ |U|:**
Every bipartite brace G (minimal or not) with 5 ≤ |U| is either a McCuaig primitive brace
or has a thin edge. -/
theorem mcCuaigThinEdgeDichotomy : McCuaigThinEdgeDichotomy :=
  mcCuaigThinEdgeDichotomy_of_minimal mcCuaigMinimalThinEdgeDichotomy

/-- **Unconditional Brace Retraction Generation Theorem (all 3 ≤ |U|):**
Every bipartite brace G with 3 ≤ |U| retracts via HasBraceRetract to a McCuaig primitive brace. -/
theorem exists_primitive_hasBraceRetract :
    ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W),
      3 ≤ Fintype.card U →
      G.IsBrace →
      ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
        (P : BipGraph U' W'),
        IsMcCuaigPrimitiveBrace P ∧ HasBraceRetract G P :=
  exists_primitive_hasBraceRetract_of_minimal_dichotomy mcCuaigMinimalThinEdgeDichotomy


/-- **Unconditional Pfaffian Brace Retraction Theorem (all 3 ≤ |U|):**
Every Pfaffian bipartite brace G with 3 ≤ |U| retracts via HasBraceRetract to either
a bipartite prism (2 ≤ k) or a biwheel (3 ≤ k). -/
theorem exists_prism_or_biwheel_hasBraceRetract_of_pfaffian_unconditional
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (hcard : 3 ≤ Fintype.card U) (hb : G.IsBrace)
    (hpf : HasBipartitePfaffianSigning G) :
    ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
      (P : BipGraph U' W'),
      ((∃ (k : ℕ) (hk : 2 ≤ k), Nonempty (BipGraph.Iso (bipartitePrism k hk) P)) ∨
       (∃ (k : ℕ) (hk : 3 ≤ k), Nonempty (BipGraph.Iso (biwheel k hk) P))) ∧
      HasBraceRetract G P :=
  exists_prism_or_biwheel_hasBraceRetract_of_pfaffian mcCuaigThinEdgeDichotomy G hcard hb hpf

/-! ### 12. McCuaig's Brace Generation Theorem via D1 matching minors (with bicontractions) -/

/-- Every brace retraction step from a brace with 5 ≤ |U| to a brace H yields a
McCuaigBraceReductionStep (with 3 ≤ |U'|). -/
theorem mcCuaigBraceReductionStep_of_retractAt {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {u₀ : U} {w₀ : W} {H : BipGraph U' W'}
    (h5 : 5 ≤ Fintype.card U) (hr : BraceRetractStepAt G u₀ w₀ H) (hHb : H.IsBrace) :
    McCuaigBraceReductionStep G :=
  mcCuaigBraceReductionStep_of_retractAt_hasMatchingMinor hr hHb
    (three_le_card_of_retractAt hr h5) (hasMatchingMinor_of_retractAt hr)

/-- **McCuaig's Brace Generation Theorem (2001), matching-minor form:**
Every bipartite brace G with 4 ≤ |U| is either one of McCuaig's three primitive families
(bipartite prism, Möbius ladder, or biwheel) or admits a strictly smaller brace H with
3 ≤ |U'| that is a matching minor of G. -/
theorem mcCuaigBraceGenerationTheorem : McCuaigBraceGenerationTheorem := by
  intro U W _ _ _ _ G h4 hb
  by_cases h4eq : Fintype.card U = 4
  · exact mcCuaigBraceGeneration_of_card_eq_four G h4eq hb
  · have h5 : 5 ≤ Fintype.card U := by omega
    rcases mcCuaigThinEdgeDichotomy G h5 hb with hprim | ⟨u₀, w₀, _, U', W', _, _, _, _, H, hr, hHb⟩
    · exact Or.inl hprim
    · exact Or.inr (mcCuaigBraceReductionStep_of_retractAt h5 hr hHb)

/-- Every McCuaig primitive brace has 3 ≤ |U|. -/
theorem three_le_card_of_isMcCuaigPrimitiveBrace {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hp : IsMcCuaigPrimitiveBrace G) : 3 ≤ Fintype.card U := by
  rcases hp with ⟨k, hk, ⟨e⟩⟩ | ⟨k, hk, _, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · rw [← Fintype.card_congr e.eU, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · rw [← Fintype.card_congr e.eU, Fintype.card_fin]
    omega
  · rw [← Fintype.card_congr e.eU, Fintype.card_option, Fintype.card_fin]
    omega

/-- **Primitive matching-minor corollary:** every bipartite brace G with 3 ≤ |U| has a
McCuaig primitive brace P with 3 ≤ |U'| as a D1 matching minor. -/
theorem exists_primitive_hasMatchingMinor :
    ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W),
      3 ≤ Fintype.card U →
      G.IsBrace →
      ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
        (P : BipGraph U' W'),
        3 ≤ Fintype.card U' ∧ IsMcCuaigPrimitiveBrace P ∧ HasMatchingMinor P G := by
  intro U W _ _ _ _ G h3 hb
  rcases exists_primitive_hasBraceRetract G h3 hb with
    ⟨U', W', _, _, _, _, P, hprim, hret⟩
  exact ⟨U', W', inferInstance, inferInstance, inferInstance, inferInstance, P,
    three_le_card_of_isMcCuaigPrimitiveBrace hprim, hprim,
    hasMatchingMinor_of_hasBraceRetract hret⟩

end MathLean.Erdos151.D3
