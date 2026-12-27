module

public import MathLean.Erdos151.C4a_LeafContradiction

/-!
# Fase C, Bloque C4b: Cubic bipartite graphs, Pfaffian signings, and tight 3-cut contractions

Formalizes:
- CubicBip U W: finite 3-regular bipartite graphs, duality CubicBip.dual, isomorphism
  CubicBip.Iso, and the incidence graph cubicBipOfHypergraph of a 3-uniform 3-regular
  hypergraph.
- HasPfaffianSigning: boolean edge signings of a digraph making every simple directed cycle of
  length k ≥ 2 have sign-sum ≡ k + 1 (mod 2), and the immediate implication
  ¬ HasEvenDirectedCycle D → HasPfaffianSigning D.
- Symmetric nontrivial tight 3-cuts (IsLeftTightCut, IsRightTightCut) and IsCubicBrace.
- leftContraction: contracting a minimal left tight 3-cut produces a smaller simple 3-regular
  bipartite graph that preserves IsC4FreeMinusOneW, strong connectivity, and
  HasPfaffianSigning.
-/

@[expose] public section

namespace MathLean.Erdos151.C4

open Finset MathLean.Erdos151.C1 MathLean.Erdos151.C3

/-! ### Cubic bipartite graphs -/

/-- A finite 3-regular bipartite graph on parts U and W. -/
structure CubicBip (U W : Type*) [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] where
  adj : U → W → Prop
  decAdj : DecidableRel adj
  degU : ∀ u : U, (Finset.univ.filter (fun w ↦ adj u w)).card = 3
  degW : ∀ w : W, (Finset.univ.filter (fun u ↦ adj u w)).card = 3

attribute [instance] CubicBip.decAdj

namespace CubicBip

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Double counting edges shows |U| = |W|. -/
lemma card_eq (B : CubicBip U W) : Fintype.card U = Fintype.card W := by
  have h1 : ∑ u : U, (Finset.univ.filter (fun w ↦ B.adj u w)).card =
      ∑ w : W, (Finset.univ.filter (fun u ↦ B.adj u w)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  simp_rw [B.degU, B.degW, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  omega

/-- Swap the two bipartition classes. -/
def dual (B : CubicBip U W) : CubicBip W U where
  adj w u := B.adj u w
  decAdj w u := B.decAdj u w
  degU := B.degW
  degW := B.degU

/-- Isomorphism of cubic bipartite graphs (preserving the ordered bipartition). -/
structure Iso {U₁ W₁ U₂ W₂ : Type*} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    (B₁ : CubicBip U₁ W₁) (B₂ : CubicBip U₂ W₂) where
  eU : U₁ ≃ U₂
  eW : W₁ ≃ W₂
  map_adj : ∀ u w, B₂.adj (eU u) (eW w) ↔ B₁.adj u w

/-- The contracted digraph D(B, M) on U for a perfect matching M : U ≃ W. -/
def digraph (B : CubicBip U W) (M : U ≃ W) (u v : U) : Prop :=
  u ≠ v ∧ B.adj v (M u)

instance (B : CubicBip U W) (M : U ≃ W) : DecidableRel (B.digraph M) := fun u v ↦ by
  unfold digraph; infer_instance

/-- B is C₄-free: any two distinct W-vertices share at most one U-neighbor. -/
def IsC4Free (B : CubicBip U W) : Prop :=
  ∀ w₁ w₂ : W, w₁ ≠ w₂ → (Finset.univ.filter (fun u ↦ B.adj u w₁ ∧ B.adj u w₂)).card ≤ 1

lemma isC4Free_dual {B : CubicBip U W} (h : B.IsC4Free) : B.dual.IsC4Free := by
  intro u₁ u₂ hne
  by_contra hgt
  push Not at hgt
  rcases Finset.one_lt_card.mp hgt with ⟨w₁, hw₁, w₂, hw₂, hwne⟩
  have hw₁' := (Finset.mem_filter.mp hw₁).2
  have hw₂' := (Finset.mem_filter.mp hw₂).2
  have hc := h w₁ w₂ hwne
  have h2 : ({u₁, u₂} : Finset U) ⊆ Finset.univ.filter (fun u ↦ B.adj u w₁ ∧ B.adj u w₂) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁'.1, hw₂'.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁'.2, hw₂'.2⟩
  have hcard2 := Finset.card_le_card h2
  rw [Finset.card_pair hne] at hcard2
  omega

/-- B is C₄-free after deleting one W-vertex. -/
def IsC4FreeMinusOneW (B : CubicBip U W) : Prop :=
  ∃ w₀ : W, ∀ w₁ w₂ : W, w₁ ≠ w₀ → w₂ ≠ w₀ → w₁ ≠ w₂ →
    (Finset.univ.filter (fun u ↦ B.adj u w₁ ∧ B.adj u w₂)).card ≤ 1

/-- B is C₄-free after deleting at most one vertex (from either side). -/
def IsC4FreeMinusOneVertex (B : CubicBip U W) : Prop :=
  B.IsC4FreeMinusOneW ∨ B.dual.IsC4FreeMinusOneW

lemma isC4FreeMinusOneVertex_of_isC4Free {B : CubicBip U W} [Nonempty W] (h : B.IsC4Free) :
    B.IsC4FreeMinusOneVertex := by
  refine Or.inl ⟨Classical.arbitrary W, fun w₁ w₂ _ _ hne ↦ h w₁ w₂ hne⟩

lemma isC4FreeMinusOneVertex_dual {B : CubicBip U W} (h : B.IsC4FreeMinusOneVertex) :
    B.dual.IsC4FreeMinusOneVertex := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

end CubicBip

/-- The cubic bipartite incidence graph of a 3-uniform, 3-regular hypergraph. -/
noncomputable def cubicBipOfHypergraph {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (h3 : ∀ e ∈ H, e.card = 3)
    (hreg : ∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = 3) :
    CubicBip (hypergraphSupport H) H where
  adj u e := (u : α) ∈ (e : Finset α)
  decAdj := fun _ _ ↦ inferInstance
  degU u := by
    rw [← hreg u u.property]
    refine Finset.card_bij (fun e _ ↦ (e : Finset α)) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨e.property, (Finset.mem_filter.mp he).2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      have he' := Finset.mem_filter.mp he
      exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
  degW e := by
    rw [← h3 e e.property]
    refine Finset.card_bij (fun u _ ↦ (u : α)) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro x hx
      have hxU : x ∈ hypergraphSupport H := edge_subset_support e.property hx
      exact ⟨⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

lemma isC4Free_cubicBipOfHypergraph {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (h3 : ∀ e ∈ H, e.card = 3)
    (hreg : ∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = 3)
    (hc4 : HypergraphC4Free H) :
    (cubicBipOfHypergraph h3 hreg).IsC4Free := by
  intro w₁ w₂ hne
  have hne' : (w₁ : Finset α) ≠ (w₂ : Finset α) := fun h ↦ hne (Subtype.ext h)
  have hle := hc4 w₁ w₁.property w₂ w₂.property hne'
  have hcard : (Finset.univ.filter (fun u : hypergraphSupport H ↦
      (cubicBipOfHypergraph h3 hreg).adj u w₁ ∧ (cubicBipOfHypergraph h3 hreg).adj u w₂)).card ≤
      ((w₁ : Finset α) ∩ (w₂ : Finset α)).card := by
    refine Finset.card_le_card_of_injOn (fun u : hypergraphSupport H ↦ (u : α)) ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr hu')
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
  exact hcard.trans hle

/-! ### Pfaffian signings of a digraph -/

/-- Sign sum (count of true-signed arcs) around a closed walk f : Fin k → β. -/
def cycleSignSum {β : Type*} (s : β → β → Bool) {k : ℕ} (hk : 1 ≤ k) (f : Fin k → β) : ℕ :=
  ∑ i : Fin k, if s (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) then 1 else 0

/-- A signing s of D is Pfaffian if every simple directed cycle of length k ≥ 2 has
sign sum ≡ k + 1 (mod 2). -/
def IsPfaffianSigning {β : Type*} (D : β → β → Prop) (s : β → β → Bool) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (f : Fin k ↪ β),
    (∀ i : Fin k, D (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
    cycleSignSum s (by omega) f % 2 = (k + 1) % 2

/-- D admits a Pfaffian signing. -/
def HasPfaffianSigning {β : Type*} (D : β → β → Prop) : Prop :=
  ∃ s : β → β → Bool, IsPfaffianSigning D s

/-- No even directed cycle immediately implies the constant-false signing is Pfaffian. -/
theorem hasPfaffianSigning_of_no_even_dicycle {β : Type*} {D : β → β → Prop}
    (hno : ¬ HasEvenDirectedCycle D) : HasPfaffianSigning D := by
  refine ⟨fun _ _ ↦ false, fun k hk f hf ↦ ?_⟩
  have hsum : cycleSignSum (fun _ _ ↦ false) (by omega) f = 0 := by
    simp [cycleSignSum]
  rw [hsum]
  by_contra hne
  have heven : k % 2 = 0 := by omega
  let m := k / 2
  have hm : 1 ≤ m := by omega
  have hkm : 2 * m = k := by omega
  apply hno
  refine ⟨m, hm, (Fin.castOrderIso hkm).toEquiv.toEmbedding.trans f, fun i ↦ ?_⟩
  have hi := hf ⟨i.val, by omega⟩
  have hcast : ∀ j : Fin (2 * m), (Fin.castOrderIso hkm).toEquiv j = ⟨j.val, by omega⟩ := fun _ ↦ rfl
  change D (f ((Fin.castOrderIso hkm).toEquiv i))
    (f ((Fin.castOrderIso hkm).toEquiv ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))
  rw [hcast, hcast]
  convert hi using 2; ext; simp [hkm]

/-- Reversing all arcs preserves strong connectivity. -/
lemma digraphStronglyConnected_reverse {β : Type*} {D : β → β → Prop}
    (h : DigraphStronglyConnected D) : DigraphStronglyConnected (fun u v ↦ D v u) := by
  intro u v
  have huv := h v u
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hab _ ih => exact ih.tail hab

/-- Reversing all arcs preserves HasPfaffianSigning. -/
lemma hasPfaffianSigning_reverse {β : Type*} {D : β → β → Prop}
    (h : HasPfaffianSigning D) : HasPfaffianSigning (fun u v ↦ D v u) := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun u v ↦ s v u, fun k hk f hf ↦ ?_⟩
  let rev : Fin k ≃ Fin k :=
    { toFun := fun i ↦ ⟨k - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨k - 1 - i.val, by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  let g : Fin k ↪ β := rev.toEmbedding.trans f
  have hstep : ∀ i : Fin k,
      (⟨((rev i).val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        rev ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro i; ext; dsimp [rev]
    by_cases hi : i.val = 0
    · rw [hi, Nat.sub_zero, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
      have hkk : k - 1 + 1 = k := by omega
      rw [hkk, Nat.mod_self]; omega
    · have h1 : k - 1 - i.val + 1 < k := by omega
      have h2 : i.val + k - 1 = (i.val - 1) + k := by omega
      rw [Nat.mod_eq_of_lt h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)]
      omega
  have hg : ∀ i : Fin k, D (g i) (g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hprev : (⟨((rev j).val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = rev i := by
      rw [hstep j]
      congr 1; ext; dsimp [j]
      by_cases hi : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi]
        have : i.val + 1 + k - 1 = i.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · have hi' : i.val + 1 = k := by omega
        rw [hi', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
        omega
    have hj := hf (rev j)
    rw [hprev] at hj
    exact hj
  have hgs := hs k hk g hg
  have hsum_eq : cycleSignSum (fun u v ↦ s v u) (by omega) f =
      cycleSignSum s (by omega) g := by
    unfold cycleSignSum
    refine Finset.sum_bij (fun i _ ↦ rev ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ heq
      have h1 : (⟨(i₁.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(i₂.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := rev.injective heq
      have hval := congrArg Fin.val h1
      dsimp at hval
      ext
      by_cases h1lt : i₁.val + 1 < k <;> by_cases h2lt : i₂.val + 1 < k
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hval; omega
      · have : i₂.val + 1 = k := by omega
        rw [Nat.mod_eq_of_lt h1lt, this, Nat.mod_self] at hval; omega
      · have : i₁.val + 1 = k := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hval; omega
      · omega
    · intro j _
      refine ⟨⟨((rev j).val + k - 1) % k, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
      have hval : (((rev j).val + k - 1) % k + 1) % k = (rev j).val := by
        by_cases hj : (rev j).val = 0
        · rw [hj, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          have : k - 1 + 1 = k := by omega
          rw [this, Nat.mod_self]
        · have h1 : (rev j).val + k - 1 = ((rev j).val - 1) + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (rev j).val - 1 < k)]
          have h2 : (rev j).val - 1 + 1 = (rev j).val := by omega
          rw [h2, Nat.mod_eq_of_lt (rev j).isLt]
      have hfin : (⟨(((rev j).val + k - 1) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = rev j := by
        ext; exact hval
      rw [hfin]; ext; dsimp [rev]; omega
    · intro i _
      dsimp [g]
      have h1 : rev (rev ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
          ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := rev.symm_apply_apply _
      have h2 : rev ⟨((rev ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val + 1) % k,
          Nat.mod_lt _ (by omega)⟩ = i := by
        rw [hstep]
        have : rev (rev ⟨((⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).val + k - 1) % k,
            Nat.mod_lt _ (by omega)⟩) =
            ⟨((⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).val + k - 1) % k,
              Nat.mod_lt _ (by omega)⟩ := rev.symm_apply_apply _
        rw [this]
        ext; dsimp
        by_cases hi : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hi]
          have : i.val + 1 + k - 1 = i.val + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi' : i.val + 1 = k := by omega
          rw [hi', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          omega
      simp only [h1, h2]
  rw [hsum_eq]
  exact hgs

/-- Reversing the matching via M.symm gives a digraph isomorphic to the reverse of B.digraph M. -/
lemma dual_digraph_iff {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W) (M : U ≃ W) (w₁ w₂ : W) :
    B.dual.digraph M.symm w₁ w₂ ↔ B.digraph M (M.symm w₂) (M.symm w₁) := by
  unfold CubicBip.digraph CubicBip.dual
  dsimp
  rw [Equiv.apply_symm_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (M.symm.injective h.symm), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg M.symm h.symm), h2⟩⟩

lemma dual_digraph_stronglyConnected {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (M : U ≃ W)
    (hsc : DigraphStronglyConnected (B.digraph M)) :
    DigraphStronglyConnected (B.dual.digraph M.symm) := by
  have hrev := digraphStronglyConnected_reverse hsc
  intro w₁ w₂
  have h := hrev (M.symm w₁) (M.symm w₂)
  have hmap : ∀ u v : U, DigraphReach (fun x y ↦ B.digraph M y x) u v →
      DigraphReach (B.dual.digraph M.symm) (M u) (M v) := by
    intro u v huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hab _ ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rw [dual_digraph_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hab
  simpa using hmap _ _ h

lemma dual_digraph_hasPfaffianSigning {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (M : U ≃ W)
    (hpf : HasPfaffianSigning (B.digraph M)) :
    HasPfaffianSigning (B.dual.digraph M.symm) := by
  rcases hasPfaffianSigning_reverse hpf with ⟨s, hs⟩
  refine ⟨fun w₁ w₂ ↦ s (M.symm w₁) (M.symm w₂), fun k hk f hf ↦ ?_⟩
  let g : Fin k ↪ U := f.trans M.symm.toEmbedding
  have hg : ∀ i : Fin k, B.digraph M (g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (g i) := by
    intro i
    exact (dual_digraph_iff B M _ _).mp (hf i)
  exact hs k hk g hg

/-! ### Symmetric tight 3-cuts and cubic braces -/

/-- A nontrivial left tight 3-cut: |A| = |X| + 1, X ≠ ∅, U \ A ≠ ∅, and no edges
between U \ A and X. -/
def IsLeftTightCut {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W) (A : Finset U) (X : Finset W) : Prop :=
  A.card = X.card + 1 ∧ X.Nonempty ∧ (Finset.univ \ A).Nonempty ∧
    ∀ u ∉ A, ∀ w ∈ X, ¬ B.adj u w

/-- A nontrivial right tight 3-cut is a left tight 3-cut of B.dual. -/
def IsRightTightCut {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W) (A : Finset U) (X : Finset W) : Prop :=
  IsLeftTightCut B.dual X A

/-- A cubic bipartite graph is a cubic brace if it has no nontrivial tight 3-cut on either
side. -/
def IsCubicBrace {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W) : Prop :=
  (∀ A X, ¬ IsLeftTightCut B A X) ∧ (∀ A X, ¬ IsRightTightCut B A X)

lemma isCubicBrace_dual {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (h : IsCubicBrace B) : IsCubicBrace B.dual :=
  ⟨fun X A ↦ h.2 A X, fun X A ↦ h.1 A X⟩

section LeftTightCut

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- In a left tight 3-cut, |A| ≥ 3 and |X| ≥ 2. -/
lemma leftTightCut_card_ge {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X) : 3 ≤ A.card ∧ 2 ≤ X.card := by
  rcases hcut with ⟨hcard, ⟨w, hw⟩, _, hno⟩
  have hsub : Finset.univ.filter (fun u ↦ B.adj u w) ⊆ A := by
    intro u hu
    by_contra huA
    exact hno u huA w hw (Finset.mem_filter.mp hu).2
  have h3 := Finset.card_le_card hsub
  rw [B.degW w] at h3
  omega

/-- Counting edges across a left tight 3-cut: exactly 3 edges go from A to W \ X. -/
lemma leftTightCut_sum_crossing_eq_three {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X) :
    ∑ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card = 3 := by
  rcases hcut with ⟨hcard, _, _, hno⟩
  have hsplit : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ B.adj a w)).card =
      (Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj a w)).card +
      (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card := by
    intro a _
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hw : w ∈ X <;> simp [hw]
    · rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hAX : ∑ a ∈ A, (Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj a w)).card = 3 * X.card := by
    calc ∑ a ∈ A, (Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj a w)).card
        = ∑ a ∈ A, ∑ w ∈ X, if B.adj a w then 1 else 0 := by
          refine Finset.sum_congr rfl (fun a _ ↦ ?_)
          rw [Finset.card_filter]
          symm
          calc ∑ w ∈ X, (if B.adj a w then 1 else 0)
              = ∑ w ∈ X, (if w ∈ X ∧ B.adj a w then 1 else 0) :=
                Finset.sum_congr rfl (fun w hw ↦ by simp [hw])
            _ = ∑ w ∈ Finset.univ, (if w ∈ X ∧ B.adj a w then 1 else 0) :=
                Finset.sum_subset (Finset.subset_univ X) (fun w _ hwX ↦ by simp [hwX])
      _ = ∑ w ∈ X, ∑ a ∈ A, if B.adj a w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ X, (Finset.univ.filter (fun u ↦ B.adj u w)).card := by
          refine Finset.sum_congr rfl (fun w hw ↦ ?_)
          rw [Finset.card_filter]
          refine Finset.sum_subset (Finset.subset_univ A) (fun u _ huA ↦ ?_)
          simp [hno u huA w hw]
      _ = 3 * X.card := by
          simp_rw [B.degW, Finset.sum_const, smul_eq_mul, mul_comm]
  have htot : ∑ a ∈ A, (Finset.univ.filter (fun w ↦ B.adj a w)).card = 3 * A.card := by
    simp_rw [B.degU, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum := Finset.sum_congr rfl hsplit
  rw [Finset.sum_add_distrib, htot, hAX] at hsum
  omega

/-- Every perfect matching M of B matches exactly one vertex a₁ ∈ A outside X. -/
lemma leftTightCut_unique_matched_crossing {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X) (M : U ≃ W) (hM : ∀ u, B.adj u (M u)) :
    ∃! a₁ ∈ A, M a₁ ∉ X := by
  rcases hcut with ⟨hcard, _, _, hno⟩
  have hpre : ∀ w ∈ X, M.symm w ∈ A := by
    intro w hw
    by_contra hnot
    exact hno (M.symm w) hnot w hw (by simpa using hM (M.symm w))
  have hsub : X.image M.symm ⊆ A := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    exact hpre w hw
  have himg_card : (X.image M.symm).card = X.card := Finset.card_image_of_injective _ M.symm.injective
  have hdiff_card : (A \ X.image M.symm).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, himg_card, hcard]
    omega
  rcases Finset.card_eq_one.mp hdiff_card with ⟨a₁, ha₁_eq⟩
  have ha₁_mem : a₁ ∈ A \ X.image M.symm := by rw [ha₁_eq]; exact Finset.mem_singleton_self a₁
  have ha₁A : a₁ ∈ A := (Finset.mem_sdiff.mp ha₁_mem).1
  have ha₁X : M a₁ ∉ X := by
    intro h
    have : a₁ ∈ X.image M.symm := Finset.mem_image.mpr ⟨M a₁, h, Equiv.symm_apply_apply M a₁⟩
    exact (Finset.mem_sdiff.mp ha₁_mem).2 this
  refine ⟨a₁, ⟨ha₁A, ha₁X⟩, fun a ⟨haA, haX⟩ ↦ ?_⟩
  have : a ∈ A \ X.image M.symm := by
    refine Finset.mem_sdiff.mpr ⟨haA, ?_⟩
    intro h
    rcases Finset.mem_image.mp h with ⟨w, hw, rfl⟩
    exact haX (by simpa using hw)
  rw [ha₁_eq] at this
  exact Finset.mem_singleton.mp this

/-- In a minimal left tight 3-cut (minimizing |A| + |X| among all left tight 3-cuts) of a
strongly connected cubic bipartite graph, every a ∈ A has at most 1 neighbor outside X. -/
lemma leftTightCut_crossing_deg_le_one_of_min {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    (hsc : DigraphStronglyConnected (B.digraph M))
    (hcut : IsLeftTightCut B A X)
    (hmin : ∀ A' X', IsLeftTightCut B A' X' → A.card + X.card ≤ A'.card + X'.card) :
    ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1 := by
  intro a haA
  by_contra hgt
  push Not at hgt
  have hdeg3 := B.degU a
  have hsplit : (Finset.univ.filter (fun w ↦ B.adj a w)).card =
      (Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj a w)).card +
      (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hw : w ∈ X <;> simp [hw]
    · rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hdegX_le1 : (Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj a w)).card ≤ 1 := by omega
  by_cases h0 : (Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj a w)).card = 0
  · have hsum3 := leftTightCut_sum_crossing_eq_three hcut
    have hdeg_out3 : (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card = 3 := by omega
    have hrest0 : ∀ u ∈ A.erase a, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj u w)).card = 0 := by
      have hsplit_sum := Finset.add_sum_erase A
        (fun u ↦ (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj u w)).card) haA
      rw [hsum3, hdeg_out3] at hsplit_sum
      have hzero : ∑ u ∈ A.erase a, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj u w)).card = 0 := by
        omega
      intro u hu
      exact Finset.sum_eq_zero_iff.mp hzero u hu
    have hcardA := (leftTightCut_card_ge hcut).1
    have hne : (A.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haA]; omega)
    rcases hne with ⟨u₀, hu₀⟩
    have hclosed : ∀ x ∈ A.erase a, ∀ y, B.digraph M x y → y ∈ A.erase a := by
      intro x hx y hxy
      have hMx : M x ∈ X := by
        by_contra hnot
        have : M x ∈ Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj x w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hM x⟩
        have hpos : 0 < (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj x w)).card :=
          Finset.card_pos.mpr ⟨M x, this⟩
        have := hrest0 x hx; omega
      have hyA : y ∈ A := by
        by_contra hnot
        exact hcut.2.2.2 y hnot (M x) hMx hxy.2
      refine Finset.mem_erase.mpr ⟨?_, hyA⟩
      intro hya
      subst hya
      have : M x ∈ Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj y w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMx, hxy.2⟩
      have hpos : 0 < (Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj y w)).card :=
        Finset.card_pos.mpr ⟨M x, this⟩
      omega
    have hreach : DigraphReach (B.digraph M) u₀ a := hsc u₀ a
    have ha_in : a ∈ A.erase a := by
      induction hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact hu₀
      | head hab _ ih => exact ih (hclosed _ hu₀ _ hab)
    exact (Finset.mem_erase.mp ha_in).1 rfl
  · have h1 : (Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj a w)).card = 1 := by omega
    rcases Finset.card_eq_one.mp h1 with ⟨w₀, hw₀_eq⟩
    have hw₀_mem : w₀ ∈ Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj a w) := by
      rw [hw₀_eq]; exact Finset.mem_singleton_self w₀
    have hw₀X : w₀ ∈ X := (Finset.mem_filter.mp hw₀_mem).2.1
    have hcut' : IsLeftTightCut B (A.erase a) (X.erase w₀) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem haA, Finset.card_erase_of_mem hw₀X]
        have := (leftTightCut_card_ge hcut).2
        have := hcut.1; omega
      · have := (leftTightCut_card_ge hcut).2
        exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw₀X]; omega)
      · rcases hcut.2.2.1 with ⟨u, hu⟩
        refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_of_mem_erase h)⟩⟩
      · intro u hu w hw hadj
        have hwX : w ∈ X := Finset.mem_of_mem_erase hw
        have hwne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
        by_cases huA : u ∈ A
        · have hua : u = a := by
            by_contra hne
            exact hu (Finset.mem_erase.mpr ⟨hne, huA⟩)
          subst hua
          have : w ∈ Finset.univ.filter (fun w ↦ w ∈ X ∧ B.adj u w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX, hadj⟩
          rw [hw₀_eq] at this
          exact hwne (Finset.mem_singleton.mp this)
        · exact hcut.2.2.2 u huA w hwX hadj
    have hle := hmin (A.erase a) (X.erase w₀) hcut'
    rw [Finset.card_erase_of_mem haA, Finset.card_erase_of_mem hw₀X] at hle
    have hA3 := (leftTightCut_card_ge hcut).1
    have hX2 := (leftTightCut_card_ge hcut).2
    omega

/-- Left tight 3-cut contraction B₁ on A and Option X (none = contracted W \ X). -/
def leftContraction (B : CubicBip U W) (A : Finset U) (X : Finset W)
    (hcut : IsLeftTightCut B A X)
    (hdeg1 : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1) :
    CubicBip A (Option X) where
  adj a w := match w with
    | some x => B.adj a x
    | none => ∃ w' ∉ X, B.adj a w'
  decAdj a w := match w with
    | some x => B.decAdj a x
    | none => inferInstance
  degU a := by
    have hsplit : (Finset.univ.filter (fun w : W ↦ B.adj a w)).card =
        (Finset.univ.filter (fun w : W ↦ w ∈ X ∧ B.adj a w)).card +
        (Finset.univ.filter (fun w : W ↦ w ∉ X ∧ B.adj a w)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hw : w ∈ X <;> simp [hw]
      · rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hdeg3 := B.degU a
    have h1 := hdeg1 a a.property
    have hsome : (Finset.univ.filter (fun x : X ↦ B.adj a x)).card =
        (Finset.univ.filter (fun w : W ↦ w ∈ X ∧ B.adj a w)).card := by
      refine Finset.card_bij (fun x _ ↦ (x : W)) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w, hw'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.2⟩, rfl⟩
    rw [Finset.card_filter, Fintype.sum_option]
    dsimp
    have hattach : (∑ i ∈ X.attach, if B.adj a i then 1 else 0) =
        (Finset.univ.filter (fun x : X ↦ B.adj a x)).card := (Finset.card_filter _ _).symm
    rw [add_comm, hattach, hsome]
    by_cases hex : ∃ w' ∉ X, B.adj a w'
    · have hpos : 0 < (Finset.univ.filter (fun w : W ↦ w ∉ X ∧ B.adj a w)).card := by
        rcases hex with ⟨w', hw', hadj⟩
        exact Finset.card_pos.mpr ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', hadj⟩⟩
      simp only [hex, ↓reduceIte]
      omega
    · have h0 : (Finset.univ.filter (fun w : W ↦ w ∉ X ∧ B.adj a w)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ ⟨hw, hadj⟩
        exact hex ⟨w, hw, hadj⟩
      simp only [hex, ↓reduceIte]
      omega
  degW w := by
    cases w with
    | some x =>
      dsimp
      rw [← B.degW x]
      refine Finset.card_bij (fun a _ ↦ (a : U)) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro u hu
        have hadj := (Finset.mem_filter.mp hu).2
        have huA : u ∈ A := by
          by_contra hnot
          exact hcut.2.2.2 u hnot x x.property hadj
        exact ⟨⟨u, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    | none =>
      dsimp
      have hsum3 := leftTightCut_sum_crossing_eq_three hcut
      rw [← hsum3]
      have hterm : ∀ a ∈ A, (Finset.univ.filter (fun w' : W ↦ w' ∉ X ∧ B.adj a w')).card =
          if (∃ w' ∉ X, B.adj a w') then 1 else 0 := by
        intro a ha
        have h1 := hdeg1 a ha
        by_cases hex : ∃ w' ∉ X, B.adj a w'
        · have hpos : 0 < (Finset.univ.filter (fun w' : W ↦ w' ∉ X ∧ B.adj a w')).card := by
            rcases hex with ⟨w', hw', hadj⟩
            exact Finset.card_pos.mpr ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', hadj⟩⟩
          simp only [hex, ↓reduceIte]; omega
        · have h0 : (Finset.univ.filter (fun w' : W ↦ w' ∉ X ∧ B.adj a w')).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w' _ ⟨hw', hadj⟩; exact hex ⟨w', hw', hadj⟩
          simp only [hex, ↓reduceIte]; exact h0
      rw [Finset.sum_congr rfl hterm, Finset.card_filter]
      symm
      refine Finset.sum_bij (fun a ha ↦ (⟨a, ha⟩ : A)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun a _ ↦ ⟨a.val, a.property, Subtype.eta a a.property⟩) (fun _ _ ↦ rfl)

/-- leftContraction preserves IsC4FreeMinusOneW (deleting none). -/
lemma leftContraction_isC4FreeMinusOneW {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X)
    (hdeg1 : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1)
    (hc4 : B.IsC4Free) :
    (leftContraction B A X hcut hdeg1).IsC4FreeMinusOneW := by
  refine ⟨none, fun w₁ w₂ h1 h2 hne ↦ ?_⟩
  cases w₁ with
  | none => exact absurd rfl h1
  | some x₁ =>
    cases w₂ with
    | none => exact absurd rfl h2
    | some x₂ =>
      have hxne : (x₁ : W) ≠ (x₂ : W) := fun h ↦ hne (congrArg some (Subtype.ext h))
      have hle := hc4 x₁ x₂ hxne
      have hcard : (Finset.univ.filter (fun a : A ↦
          (leftContraction B A X hcut hdeg1).adj a (some x₁) ∧
          (leftContraction B A X hcut hdeg1).adj a (some x₂))).card ≤
          (Finset.univ.filter (fun u : U ↦ B.adj u x₁ ∧ B.adj u x₂)).card := by
        refine Finset.card_le_card_of_injOn (fun a : A ↦ (a : U)) ?_ ?_
        · intro a ha
          have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩)
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
      exact hcard.trans hle

/-- Induced perfect matching M₁ : A ≃ Option X on leftContraction. -/
noncomputable def leftContractionMatching {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X)
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u)) : A ≃ Option X := by
  classical
  have huniq := leftTightCut_unique_matched_crossing hcut M hM
  let a₁ : U := Classical.choose huniq
  have ha₁_spec := Classical.choose_spec huniq
  have ha₁A : a₁ ∈ A := ha₁_spec.1.1
  have ha₁X : M a₁ ∉ X := ha₁_spec.1.2
  have ha₁_uniq : ∀ a ∈ A, M a ∉ X → a = a₁ := fun a ha hX ↦ ha₁_spec.2 a ⟨ha, hX⟩
  have hpre : ∀ w ∈ X, M.symm w ∈ A := by
    intro w hw
    by_contra hnot
    exact hcut.2.2.2 (M.symm w) hnot w hw (by simpa using hM (M.symm w))
  exact
    { toFun := fun a ↦ if h : M a ∈ X then some ⟨M a, h⟩ else none
      invFun := fun w ↦ match w with
        | some x => ⟨M.symm x, hpre x x.property⟩
        | none => ⟨a₁, ha₁A⟩
      left_inv := fun a ↦ by
        by_cases h : M a ∈ X
        · simp only [h, ↓reduceDIte]; ext; simp
        · simp only [h, ↓reduceDIte]; ext; exact (ha₁_uniq a a.property h).symm
      right_inv := fun w ↦ by
        cases w with
        | some x =>
          dsimp
          have hx : M (M.symm x) ∈ X := by simp
          simp only [hx, ↓reduceDIte]
          congr 1; ext; simp
        | none =>
          dsimp
          simp only [ha₁X, ↓reduceDIte] }

lemma leftContractionMatching_adj {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X)
    (hdeg1 : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1)
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u)) (a : A) :
    (leftContraction B A X hcut hdeg1).adj a (leftContractionMatching hcut M hM a) := by
  unfold leftContractionMatching leftContraction
  dsimp
  split_ifs with h
  · exact hM a
  · exact ⟨M a, h, hM a⟩

/-- In B.digraph M, any arc leaving A must start at the unique a₁ matched to none. -/
lemma leftContraction_arc_leave_A {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X) (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    {a : A} {y : U} (hy : y ∉ A) (harc : B.digraph M a y) :
    leftContractionMatching hcut M hM a = none := by
  unfold leftContractionMatching
  dsimp
  split_ifs with h
  · exfalso
    exact hcut.2.2.2 y hy (M a) h harc.2
  · rfl

/-- In B.digraph M, any arc entering A from U \ A lands at a vertex adjacent to none
in leftContraction. -/
lemma leftContraction_arc_enter_A {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X)
    (hdeg1 : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1)
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    {x : U} (hx : x ∉ A) {a : A} (harc : B.digraph M x a) :
    (leftContraction B A X hcut hdeg1).adj a none := by
  refine ⟨M x, ?_, harc.2⟩
  intro hMx
  exact hcut.2.2.2 x hx (M x) hMx (hM x)

/-- If a : A is NOT matched to none, its outgoing arcs in leftContraction are the exact
same as in B.digraph M. -/
lemma leftContraction_digraph_of_ne_none {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X)
    (hdeg1 : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1)
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    {a b : A} (hne : leftContractionMatching hcut M hM a ≠ none) :
    (leftContraction B A X hcut hdeg1).digraph (leftContractionMatching hcut M hM) a b ↔
      B.digraph M a b := by
  unfold leftContractionMatching at hne ⊢
  unfold CubicBip.digraph leftContraction
  dsimp at hne ⊢
  split_ifs at hne ⊢ with h
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h1 (Subtype.ext heq), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h1 (congrArg Subtype.val heq), h2⟩⟩
  · exfalso; exact hne rfl

/-- leftContraction preserves strong connectivity. -/
theorem leftContraction_stronglyConnected {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X)
    (hdeg1 : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1)
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    (hsc : DigraphStronglyConnected (B.digraph M)) :
    DigraphStronglyConnected
      ((leftContraction B A X hcut hdeg1).digraph (leftContractionMatching hcut M hM)) := by
  let B₁ := leftContraction B A X hcut hdeg1
  let M₁ := leftContractionMatching hcut M hM
  let a₁ : A := M₁.symm none
  have ha₁_M : M₁ a₁ = none := M₁.apply_symm_apply none
  have hwalk : ∀ u v : U, DigraphReach (B.digraph M) u v →
      ∀ (hv : v ∈ A),
        (∀ hu : u ∈ A, DigraphReach (B₁.digraph M₁) ⟨u, hu⟩ ⟨v, hv⟩) ∧
        (u ∉ A → DigraphReach (B₁.digraph M₁) a₁ ⟨v, hv⟩) := by
    intro u v huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hv
      exact ⟨fun _ ↦ Relation.ReflTransGen.refl, fun hnot ↦ absurd hv hnot⟩
    | @head x y hxy _ ih =>
      intro hv
      rcases ih hv with ⟨ih_in, ih_out⟩
      constructor
      · intro hxA
        by_cases hyA : y ∈ A
        · by_cases hx1 : (⟨x, hxA⟩ : A) = a₁
          · rw [hx1]
            by_cases hya₁ : (⟨y, hyA⟩ : A) = a₁
            · rw [← hya₁]; exact ih_in hyA
            · have hMa₁ : M a₁ ∉ X := by
                intro hmem
                have hnone : M₁ a₁ = none := ha₁_M
                have hsome : M₁ a₁ = some ⟨M a₁, hmem⟩ := by
                  unfold M₁ leftContractionMatching; dsimp; simp [hmem]
                rw [hsome] at hnone
                exact Option.some_ne_none _ hnone
              have hadj : B₁.adj ⟨y, hyA⟩ none := ⟨M a₁, hMa₁, by
                have : (a₁ : U) = x := congrArg Subtype.val hx1.symm
                rw [this]; exact hxy.2⟩
              have harc : B₁.digraph M₁ a₁ ⟨y, hyA⟩ :=
                ⟨fun h ↦ hya₁ h.symm, by rw [ha₁_M]; exact hadj⟩
              exact Relation.ReflTransGen.head harc (ih_in hyA)
          · have hne : M₁ ⟨x, hxA⟩ ≠ none := fun h ↦ hx1 (M₁.injective (h.trans ha₁_M.symm))
            have harc : B₁.digraph M₁ ⟨x, hxA⟩ ⟨y, hyA⟩ :=
              (leftContraction_digraph_of_ne_none hcut hdeg1 M hM hne).mpr hxy
            exact Relation.ReflTransGen.head harc (ih_in hyA)
        · have hnone := leftContraction_arc_leave_A hcut M hM (a := ⟨x, hxA⟩) hyA hxy
          have hx1 : (⟨x, hxA⟩ : A) = a₁ := M₁.injective (hnone.trans ha₁_M.symm)
          rw [hx1]
          exact ih_out hyA
      · intro hxnot
        by_cases hyA : y ∈ A
        · by_cases hya₁ : (⟨y, hyA⟩ : A) = a₁
          · rw [← hya₁]; exact ih_in hyA
          · have hadj := leftContraction_arc_enter_A hcut hdeg1 M hM hxnot (a := ⟨y, hyA⟩) hxy
            have harc : B₁.digraph M₁ a₁ ⟨y, hyA⟩ :=
              ⟨fun h ↦ hya₁ h.symm, by rw [ha₁_M]; exact hadj⟩
            exact Relation.ReflTransGen.head harc (ih_in hyA)
        · exact ih_out hyA
  intro a b
  exact (hwalk a b (hsc a b) b.property).1 a.property

/-- Any reachable pair in a finite digraph is connected by a simple directed path (List.Nodup). -/
lemma exists_simple_path_of_reach {β : Type*} {D : β → β → Prop} {u v : β}
    (h : DigraphReach D u v) :
    ∃ p : List β, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ i : Fin (p.length - 1), D (p[i.val]'(by omega)) (p[i.val + 1]'(by omega)) := by
  classical
  have hex : ∃ p : List β, p.head? = some u ∧ p.getLast? = some v ∧
      ∀ i : Fin (p.length - 1), D (p[i.val]'(by omega)) (p[i.val + 1]'(by omega)) := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨[v], rfl, rfl, fun i ↦ by exfalso; exact Nat.not_lt_zero i.val i.isLt⟩
    | @head a b hab _ ih =>
      rcases ih with ⟨p, hhead, hlast, harcs⟩
      cases p with
      | nil => simp at hhead
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨a :: x :: xs, rfl, ?_, fun i ↦ ?_⟩
        · simpa using hlast
        · rcases i with ⟨i, hi_lt⟩
          cases i with
          | zero => exact hab
          | succ m => exact harcs ⟨m, by simp only [List.length_cons] at hi_lt ⊢; omega⟩
  let P (n : ℕ) : Prop := ∃ p : List β, p.length = n ∧ p.head? = some u ∧ p.getLast? = some v ∧
    ∀ i : Fin (p.length - 1), D (p[i.val]'(by omega)) (p[i.val + 1]'(by omega))
  have hexN : ∃ n, P n := by rcases hex with ⟨p, h1, h2, h3⟩; exact ⟨p.length, p, rfl, h1, h2, h3⟩
  let n₀ := Nat.find hexN
  rcases Nat.find_spec hexN with ⟨p, hlen, hhead, hlast, harcs⟩
  refine ⟨p, ?_, hhead, hlast, harcs⟩
  rw [List.nodup_iff_injective_get]
  intro i j hij
  by_contra hne
  suffices hlt : ∀ a b : Fin p.length, a.val < b.val → p.get a = p.get b → False by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
    · exact hlt i j h hij
    · exact hlt j i h hij.symm
  intro a b hab heq
  let q := p.take a.val ++ p.drop b.val
  have hq_len_eq : q.length = a.val + (p.length - b.val) := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]
  have hqlen : q.length < n₀ := by omega
  have hq_head : q.head? = some u := by
    by_cases ha0 : a.val = 0
    · have hdrop : q = p.drop b.val := by simp [q, ha0]
      rw [hdrop, List.head?_drop]
      have : p[b.val]? = some (p.get b) := List.getElem?_eq_getElem b.isLt
      rw [this, ← heq]
      have h0 : p[0]? = some u := by rw [← List.head?_eq_getElem?]; exact hhead
      have ha_eq : p.get a = p[0]'(by omega) := by simp [ha0]
      rw [ha_eq]
      have : p[0]? = some (p[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [h0] at this; exact this.symm
    · have hne_take : p.take a.val ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_take_of_le (by omega)] at this; simp at this; omega
      rw [List.head?_append_of_ne_nil _ hne_take, List.head?_take]
      simp [ha0, hhead]
  have hq_last : q.getLast? = some v := by
    have hne_drop : p.drop b.val ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
    rw [List.getLast?_append_of_ne_nil _ hne_drop, List.getLast?_drop]
    simp [hne_drop, hlast]
  have hq_arcs : ∀ k : Fin (q.length - 1), D (q[k.val]'(by omega)) (q[k.val + 1]'(by omega)) := by
    intro k
    have htake : (p.take a.val).length = a.val := List.length_take_of_le (by omega)
    by_cases hk : k.val + 1 < a.val
    · have h1 : q[k.val]'(by omega) = p[k.val]'(by omega) := by
        simp [q, List.getElem_append_left, htake, (by omega : k.val < a.val)]
      have h2 : q[k.val + 1]'(by omega) = p[k.val + 1]'(by omega) := by
        simp [q, List.getElem_append_left, htake, hk]
      simp only [h1, h2]; exact harcs ⟨k.val, by omega⟩
    · by_cases hkeq : k.val + 1 = a.val
      · have h1 : q[k.val]'(by omega) = p[k.val]'(by omega) := by
          simp [q, List.getElem_append_left, htake, (by omega : k.val < a.val)]
        have h2 : q[k.val + 1]'(by omega) = p[b.val]'(by omega) := by
          simp [q, List.getElem_append_right, htake, hkeq]
        simp only [h1, h2]
        have hpb : p[b.val]'b.isLt = p[a.val]'a.isLt := heq.symm
        rw [hpb]
        have hklt : k.val < p.length - 1 := by omega
        have hstep := harcs ⟨k.val, hklt⟩
        have hka : k.val + 1 = a.val := hkeq
        simpa [hka] using hstep
      · have hge : a.val ≤ k.val := by omega
        have hk_lt : k.val < q.length - 1 := k.isLt
        have h1 : q[k.val]'(by omega) = p[b.val + (k.val - a.val)]'(by omega) := by
          simp [q, List.getElem_append_right, htake, hge]
        have h2 : q[k.val + 1]'(by omega) = p[b.val + (k.val - a.val) + 1]'(by omega) := by
          have : k.val + 1 - a.val = k.val - a.val + 1 := by omega
          simp [q, List.getElem_append_right, htake, (by omega : a.val ≤ k.val + 1), this, add_assoc]
        simp only [h1, h2]
        exact harcs ⟨b.val + (k.val - a.val), by omega⟩
  exact Nat.find_min hexN hqlen ⟨q, rfl, hq_head, hq_last, hq_arcs⟩

/-- leftContraction preserves HasPfaffianSigning. -/
theorem leftContraction_hasPfaffianSigning {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X)
    (hdeg1 : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1)
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    (hsc : DigraphStronglyConnected (B.digraph M))
    (hpf : HasPfaffianSigning (B.digraph M)) :
    HasPfaffianSigning
      ((leftContraction B A X hcut hdeg1).digraph (leftContractionMatching hcut M hM)) := by
  classical
  let B₁ := leftContraction B A X hcut hdeg1
  let M₁ := leftContractionMatching hcut M hM
  let a₁ : A := M₁.symm none
  have ha₁_M : M₁ a₁ = none := M₁.apply_symm_apply none
  rcases hpf with ⟨s, hs⟩
  have hex_path : ∀ b : A, B₁.digraph M₁ a₁ b →
      ∃ p : List U, 2 ≤ p.length ∧ p.Nodup ∧ p.head? = some (a₁ : U) ∧ p.getLast? = some (b : U) ∧
        (∀ i : Fin (p.length - 1), B.digraph M (p[i.val]'(by omega)) (p[i.val + 1]'(by omega))) ∧
        (∀ i : Fin p.length, 0 < i.val → i.val + 1 < p.length → p[i.val] ∉ A) := by
    intro b hb
    have hne_ab : (a₁ : U) ≠ (b : U) := fun h ↦ hb.1 (Subtype.ext h)
    have hadj_b : B₁.adj b none := by rw [← ha₁_M]; exact hb.2
    rcases hadj_b with ⟨wb, hwbX, hadj_bwb⟩
    let ub : U := M.symm wb
    by_cases hub : ub = a₁
    · have harc : B.digraph M a₁ b := ⟨hne_ab, by
        have : M a₁ = wb := by rw [← hub]; exact M.apply_symm_apply wb
        rw [this]; exact hadj_bwb⟩
      refine ⟨[(a₁ : U), (b : U)], by simp, by simp [hne_ab], rfl, rfl, ?_, ?_⟩
      · rintro ⟨i, hi_lt⟩
        simp only [List.length_cons, List.length_nil] at hi_lt
        have hi : i = 0 := by omega
        subst hi; exact harc
      · intro i h1 h2; simp at h2; omega
    · have hubA : ub ∉ A := by
        intro hmem
        have hnone : M₁ ⟨ub, hmem⟩ = none := by
          unfold M₁ leftContractionMatching; dsimp
          have : M ub ∉ X := by simpa [ub] using hwbX
          simp [this]
        have heq : (⟨ub, hmem⟩ : A) = a₁ := M₁.injective (hnone.trans ha₁_M.symm)
        exact hub (congrArg Subtype.val heq)
      rcases exists_simple_path_of_reach (hsc a₁ ub) with ⟨q, hq_nodup, hq_head, hq_last, hq_arcs⟩
      have hq_len : 2 ≤ q.length := by
        cases q with
        | nil => simp at hq_head
        | cons x xs =>
          cases xs with
          | nil =>
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hq_head hq_last
            exact absurd (hq_last.symm.trans hq_head) hub
          | cons y ys => simp
      have hq_out : ∀ i : Fin q.length, 0 < i.val → q[i.val] ∉ A := by
        intro i hi hmemA
        have hlast_out : q[q.length - 1]'(by omega) ∉ A := by
          have : q[q.length - 1]? = some ub := by rw [← List.getLast?_eq_getElem?]; exact hq_last
          have hget : q[q.length - 1]? = some (q[q.length - 1]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          rw [this] at hget
          have heq : q[q.length - 1]'(by omega) = ub := Option.some.inj hget.symm
          rw [heq]; exact hubA
        have hexm : ∃ m, i.val < m ∧ m < q.length ∧ (∃ hm : m < q.length, q[m]'hm ∉ A) :=
          ⟨q.length - 1, by
            by_contra hge
            have heq : i.val = q.length - 1 := by omega
            have hmem' : q[q.length - 1]'(by omega) ∈ A := by
              convert hmemA using 2; exact heq.symm
            exact hlast_out hmem', by omega, by omega, hlast_out⟩
        let m := Nat.find hexm
        have hm := Nat.find_spec hexm
        have hm1_in : q[m - 1]'(by omega) ∈ A := by
          by_cases heq : m - 1 = i.val
          · simp only [heq]; exact hmemA
          · by_contra hnot
            exact Nat.find_min hexm (by omega : m - 1 < m) ⟨by omega, by omega, by omega, hnot⟩
        have harc_leave : B.digraph M (q[m - 1]'(by omega)) (q[m]'hm.2.1) := by
          have hstep := hq_arcs ⟨m - 1, by omega⟩
          have hm1 : m - 1 + 1 = m := by omega
          simpa [hm1] using hstep
        have hnone := leftContraction_arc_leave_A hcut M hM hm.2.2.2 (a := ⟨q[m - 1]'(by omega), hm1_in⟩) harc_leave
        have heq_a1 : (⟨q[m - 1]'(by omega), hm1_in⟩ : A) = a₁ := M₁.injective (hnone.trans ha₁_M.symm)
        have hq0 : q[0]'(by omega) = (a₁ : U) := by
          have : q[0]? = some (a₁ : U) := by rw [← List.head?_eq_getElem?]; exact hq_head
          have hget : q[0]? = some (q[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
          rw [this] at hget; exact Option.some.inj hget.symm
        have hdup : q.get ⟨0, by omega⟩ = q.get ⟨m - 1, by omega⟩ := by
          simp only [List.get_eq_getElem, hq0]
          exact (congrArg Subtype.val heq_a1).symm
        have hinj := (List.nodup_iff_injective_get.mp hq_nodup) hdup
        have : (0 : ℕ) = m - 1 := congrArg Fin.val hinj
        omega
      have hb_not_q : (b : U) ∉ q := by
        intro hmem
        rcases List.get_of_mem hmem with ⟨i, hi⟩
        by_cases hi0 : i.val = 0
        · have hq0 : q[0]'(by omega) = (a₁ : U) := by
            have : q[0]? = some (a₁ : U) := by rw [← List.head?_eq_getElem?]; exact hq_head
            have hget : q[0]? = some (q[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
            rw [this] at hget; exact Option.some.inj hget.symm
          have : (b : U) = (a₁ : U) := by rw [← hi]; simp [hi0, hq0]
          exact hne_ab this.symm
        · have hbi : q[i.val]'i.isLt = (b : U) := hi
          exact hq_out i (by omega) (by rw [hbi]; exact b.property)
      have harc_ub : B.digraph M ub b := by
        refine ⟨fun h ↦ hubA (h ▸ b.property), ?_⟩
        simpa [ub] using hadj_bwb
      refine ⟨q ++ [(b : U)], by simp; omega, List.nodup_append.mpr ⟨hq_nodup, List.nodup_singleton _,
        fun x hx y hy hxy ↦ hb_not_q (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩,
        ?_, by simp, ?_, ?_⟩
      · have hqne : q ≠ [] := by intro h; rw [h] at hq_len; simp at hq_len
        rw [List.head?_append_of_ne_nil _ hqne]; exact hq_head
      · intro i
        by_cases hi : i.val + 1 < q.length
        · simp only [List.getElem_append_left (by omega : i.val < q.length),
            List.getElem_append_left hi]
          exact hq_arcs ⟨i.val, by omega⟩
        · have hieq : i.val = q.length - 1 := by
            have hilt := i.isLt
            simp only [List.length_append, List.length_singleton] at hilt
            omega
          have h1 : (q ++ [(b : U)])[i.val]'(by omega) = ub := by
            rw [List.getElem_append_left (by omega : i.val < q.length)]
            have : q[q.length - 1]? = some ub := by rw [← List.getLast?_eq_getElem?]; exact hq_last
            have hget : q[q.length - 1]? = some (q[q.length - 1]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            rw [this] at hget
            have heq := Option.some.inj hget.symm
            simpa [hieq] using heq
          have h2 : (q ++ [(b : U)])[i.val + 1]'(by omega) = (b : U) := by
            have : i.val + 1 = q.length := by omega
            simp [this]
          simp only [h1, h2]; exact harc_ub
      · intro i h1 h2
        simp only [List.length_append, List.length_singleton] at h2
        rw [List.getElem_append_left (by omega : i.val < q.length)]
        exact hq_out ⟨i.val, by omega⟩ h1
  let pathSign (p : List U) : ℕ :=
    ∑ i : Fin (p.length - 1), if s (p[i.val]'(by omega)) (p[i.val + 1]'(by omega)) then 1 else 0
  let s₁ : A → A → Bool := fun x y ↦
    if h : x = a₁ ∧ B₁.digraph M₁ a₁ y then
      let p := Classical.choose (hex_path y h.2)
      decide ((pathSign p + p.length) % 2 = 1)
    else s x y
  refine ⟨s₁, fun k hk f hf ↦ ?_⟩
  by_cases ha₁_mem : ∃ i₀ : Fin k, f i₀ = a₁
  · rcases ha₁_mem with ⟨i₀, hi₀⟩
    let i₁ : Fin k := ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let b : A := f i₁
    have harc_ab : B₁.digraph M₁ a₁ b := hi₀ ▸ hf i₀
    set p : List U := Classical.choose (hex_path b harc_ab) with hp_def
    have hp := Classical.choose_spec (hex_path b harc_ab)
    rw [← hp_def] at hp
    rcases hp with ⟨hp_len, hp_nodup, hp_head, hp_last, hp_arcs, hp_out⟩
    set m := p.length - 1 with hm_def
    have hm1 : 1 ≤ m := by omega
    set L := m + (k - 1) with hL_def
    have hL2 : 2 ≤ L := by omega
    let gFun : Fin L → U := fun j ↦
      if hj : j.val < m then p[j.val]'(by omega)
      else (f ⟨(i₀.val + 1 + (j.val - m)) % k, Nat.mod_lt _ (by omega)⟩ : U)
    have hp0 : p[0]'(by omega) = (a₁ : U) := by
      have : p[0]? = some (a₁ : U) := by rw [← List.head?_eq_getElem?]; exact hp_head
      have hget : p[0]? = some (p[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [this] at hget; exact Option.some.inj hget.symm
    have hpm : p[m]'(by omega) = (b : U) := by
      have : p[m]? = some (b : U) := by rw [← List.getLast?_eq_getElem?]; exact hp_last
      have hget : p[m]? = some (p[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [this] at hget; exact Option.some.inj hget.symm
    have hg_inj : Function.Injective gFun := by
      intro j₁ j₂ heq
      dsimp [gFun] at heq
      split_ifs at heq with h1 h2 h2
      · have hdup : (⟨j₁.val, by omega⟩ : Fin p.length) = ⟨j₂.val, by omega⟩ :=
          (List.nodup_iff_injective_get.mp hp_nodup) (by simpa [List.get_eq_getElem] using heq)
        exact Fin.ext (congrArg (Fin.val : Fin p.length → ℕ) hdup)
      · by_cases hj1 : j₁.val = 0
        · simp only [hj1, hp0, ← hi₀] at heq
          have hfin := f.injective (Subtype.ext heq.symm)
          have hval := congrArg Fin.val hfin
          dsimp at hval
          have hdiff : 1 ≤ 1 + (j₂.val - m) ∧ 1 + (j₂.val - m) < k := by omega
          have hmod : (i₀.val + (1 + (j₂.val - m))) % k ≠ i₀.val := by
            intro h
            have h1lt := i₀.isLt
            by_cases hsum : i₀.val + (1 + (j₂.val - m)) < k
            · rw [Nat.mod_eq_of_lt hsum] at h; omega
            · have hsub : i₀.val + (1 + (j₂.val - m)) = (i₀.val + (1 + (j₂.val - m)) - k) + k := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
          exact absurd (by simpa [add_assoc] using hval) hmod
        · exact absurd (heq ▸ (f _).property) (hp_out ⟨j₁.val, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      · by_cases hj2 : j₂.val = 0
        · simp only [hj2, hp0, ← hi₀] at heq
          have hfin := f.injective (Subtype.ext heq)
          have hval := congrArg Fin.val hfin
          dsimp at hval
          have hdiff : 1 ≤ 1 + (j₁.val - m) ∧ 1 + (j₁.val - m) < k := by omega
          have hmod : (i₀.val + (1 + (j₁.val - m))) % k ≠ i₀.val := by
            intro h
            have h1lt := i₀.isLt
            by_cases hsum : i₀.val + (1 + (j₁.val - m)) < k
            · rw [Nat.mod_eq_of_lt hsum] at h; omega
            · have hsub : i₀.val + (1 + (j₁.val - m)) = (i₀.val + (1 + (j₁.val - m)) - k) + k := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
          exact absurd (by simpa [add_assoc] using hval) hmod
        · exact absurd (heq.symm ▸ (f _).property) (hp_out ⟨j₂.val, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      · have hfin := f.injective (Subtype.ext heq)
        have hval := congrArg Fin.val hfin
        dsimp at hval
        ext
        have hd1 : j₁.val - m < k - 1 := by omega
        have hd2 : j₂.val - m < k - 1 := by omega
        have hmod_inj : ∀ x y, x < k → y < k → (i₀.val + x) % k = (i₀.val + y) % k → x = y := by
          intro x y hx hy h
          by_cases h1 : i₀.val + x < k <;> by_cases h2 : i₀.val + y < k
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
          · have hsub : i₀.val + y = (i₀.val + y - k) + k := by omega
            rw [Nat.mod_eq_of_lt h1, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
          · have hsub : i₀.val + x = (i₀.val + x - k) + k := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
          · have hs1 : i₀.val + x = (i₀.val + x - k) + k := by omega
            have hs2 : i₀.val + y = (i₀.val + y - k) + k := by omega
            rw [hs1, hs2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
        have := hmod_inj (1 + (j₁.val - m)) (1 + (j₂.val - m)) (by omega) (by omega)
          (by simpa [add_assoc] using hval)
        omega
    let g : Fin L ↪ U := ⟨gFun, hg_inj⟩
    have hg_arcs : ∀ j : Fin L, B.digraph M (g j) (g ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro j
      by_cases hj : j.val + 1 < m
      · have hj1 : j.val < m := by omega
        have hmod : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [g, Function.Embedding.coeFn_mk, gFun, hmod, hj1, hj, ↓reduceDIte]
        exact hp_arcs ⟨j.val, hj1⟩
      · by_cases hjeq : j.val + 1 = m
        · have hj1 : j.val < m := by omega
          have hmod : (j.val + 1) % L = m := by rw [hjeq, Nat.mod_eq_of_lt (by omega)]
          have hnot : ¬ m < m := Nat.lt_irrefl m
          simp only [g, Function.Embedding.coeFn_mk, gFun, hmod, hj1, hnot, ↓reduceDIte,
            Nat.sub_self, add_zero]
          have hstep := hp_arcs ⟨j.val, hj1⟩
          have : p[j.val + 1]'(by omega) = (b : U) := by rw [← hpm]; congr 1
          rw [this] at hstep
          exact hstep
        · have hge : ¬ j.val < m := by omega
          let idx : Fin k := ⟨(i₀.val + 1 + (j.val - m)) % k, Nat.mod_lt _ (by omega)⟩
          have hne_idx : idx ≠ i₀ := by
            intro h
            have hval := congrArg Fin.val h; dsimp [idx] at hval
            have h1lt := i₀.isLt
            by_cases hsum : i₀.val + (1 + (j.val - m)) < k
            · rw [add_assoc, Nat.mod_eq_of_lt hsum] at hval; omega
            · have hsub : i₀.val + (1 + (j.val - m)) = (i₀.val + (1 + (j.val - m)) - k) + k := by omega
              rw [add_assoc, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
          have hne_none : M₁ (f idx) ≠ none := fun h ↦ hne_idx (f.injective (M₁.injective (h.trans ha₁_M.symm) |>.trans hi₀.symm))
          have harc_orig : B.digraph M (f idx) (f ⟨(idx.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :=
            (leftContraction_digraph_of_ne_none hcut hdeg1 M hM hne_none).mp (hf idx)
          by_cases hlast : j.val + 1 = L
          · have hmod : (j.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
            have h0lt : 0 < m := by omega
            simp only [g, Function.Embedding.coeFn_mk, gFun, hmod, hge, h0lt, ↓reduceDIte, hp0]
            have hnext_eq : (⟨(idx.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ := by
              ext; dsimp [idx]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : i₀.val + 1 + (j.val - m) + 1 = i₀.val + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
            rw [hnext_eq, hi₀] at harc_orig
            exact harc_orig
          · have hmod : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hge2 : ¬ j.val + 1 < m := by omega
            simp only [g, Function.Embedding.coeFn_mk, gFun, hmod, hge, hge2, ↓reduceDIte]
            have hnext_eq : (⟨(idx.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(i₀.val + 1 + (j.val + 1 - m)) % k, Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp [idx]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            rw [hnext_eq] at harc_orig
            exact harc_orig
    have hgs := hs L hL2 g hg_arcs
    have hsum_g : cycleSignSum s (by omega) g =
        pathSign p + ∑ i ∈ Finset.univ.erase i₀,
          if s (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) then 1 else 0 := by
      unfold cycleSignSum pathSign
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L ↦ j.val < m)]
      congr 1
      · refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
          (fun j hj ↦ ?_)
        have hjlt : j.val < m := (Finset.mem_filter.mp hj).2
        have hmod : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hj1 : j.val + 1 < m
        · simp only [g, Function.Embedding.coeFn_mk, gFun, hmod, hjlt, hj1, ↓reduceDIte]
        · have hjeq : j.val + 1 = m := by omega
          have hmL : m % L = m := Nat.mod_eq_of_lt (by omega)
          simp only [g, Function.Embedding.coeFn_mk, gFun, hjeq, hmL, hjlt, Nat.lt_irrefl,
            ↓reduceDIte, Nat.sub_self, add_zero]
          rw [hpm]
      · refine Finset.sum_bij
          (fun j _ ↦ (⟨(i₀.val + 1 + (j.val - m)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k))
          (fun j hj ↦ ?_) ?_ ?_ ?_
        · have hge : ¬ j.val < m := (Finset.mem_filter.mp hj).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro h
          have hval := congrArg Fin.val h; dsimp at hval
          have h1lt := i₀.isLt
          by_cases hsum : i₀.val + (1 + (j.val - m)) < k
          · rw [add_assoc, Nat.mod_eq_of_lt hsum] at hval; omega
          · have hsub : i₀.val + (1 + (j.val - m)) = (i₀.val + (1 + (j.val - m)) - k) + k := by omega
            rw [add_assoc, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : ¬ j₁.val < m := (Finset.mem_filter.mp hj₁).2
          have h2 : ¬ j₂.val < m := (Finset.mem_filter.mp hj₂).2
          have hval := congrArg Fin.val heq; dsimp at hval
          have hmod_inj : ∀ x y, x < k → y < k → (i₀.val + x) % k = (i₀.val + y) % k → x = y := by
            intro x y hx hy h
            by_cases ha : i₀.val + x < k <;> by_cases hb : i₀.val + y < k
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega
            · have hsub : i₀.val + y = (i₀.val + y - k) + k := by omega
              rw [Nat.mod_eq_of_lt ha, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
            · have hsub : i₀.val + x = (i₀.val + x - k) + k := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h; omega
            · have hs1 : i₀.val + x = (i₀.val + x - k) + k := by omega
              have hs2 : i₀.val + y = (i₀.val + y - k) + k := by omega
              rw [hs1, hs2, Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
          have := hmod_inj (1 + (j₁.val - m)) (1 + (j₂.val - m)) (by omega) (by omega)
            (by simpa [add_assoc] using hval)
          exact Fin.ext (by omega)
        · intro i hi
          have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          let d := (i.val + k - i₀.val - 1) % k
          have hd_lt : d < k - 1 := by
            have h1 : i.val ≠ i₀.val := fun h ↦ hine (Fin.ext h)
            by_cases hlt : i₀.val < i.val
            · have : i.val + k - i₀.val - 1 = (i.val - i₀.val - 1) + k := by omega
              dsimp [d]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · have hlt2 : i.val < i₀.val := by omega
              dsimp [d]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          refine ⟨⟨m + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          ext
          dsimp only
          rw [Nat.add_sub_cancel_left]
          have h1 : i.val ≠ i₀.val := fun h ↦ hine (Fin.ext h)
          by_cases hlt : i₀.val < i.val
          · have hd_eq : d = i.val - i₀.val - 1 := by
              dsimp only [d]
              have h2 : i.val + k - i₀.val - 1 = (i.val - i₀.val - 1) + k := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hd_eq]
            have h3 : i₀.val + 1 + (i.val - i₀.val - 1) = i.val := by omega
            rw [h3, Nat.mod_eq_of_lt i.isLt]
          · have hd_eq : d = i.val + k - i₀.val - 1 := by
              dsimp only [d]; rw [Nat.mod_eq_of_lt (by omega)]
            rw [hd_eq]
            have h3 : i₀.val + 1 + (i.val + k - i₀.val - 1) = i.val + k := by omega
            rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · intro j hj
          have hge : ¬ j.val < m := (Finset.mem_filter.mp hj).2
          by_cases hlast : j.val + 1 = L
          · have hmod : (j.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
            have h0lt : 0 < m := by omega
            simp only [g, Function.Embedding.coeFn_mk, gFun, hmod, hge, h0lt, ↓reduceDIte, hp0]
            have hnext_eq : (⟨((i₀.val + 1 + (j.val - m)) % k + 1) % k,
                Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ := by
              ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : i₀.val + 1 + (j.val - m) + 1 = i₀.val + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
            rw [hnext_eq, hi₀]
          · have hmod : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hge2 : ¬ j.val + 1 < m := by omega
            simp only [g, Function.Embedding.coeFn_mk, gFun, hmod, hge, hge2, ↓reduceDIte]
            have hnext_eq : (⟨((i₀.val + 1 + (j.val - m)) % k + 1) % k,
                Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(i₀.val + 1 + (j.val + 1 - m)) % k, Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            rw [hnext_eq]
    have hsum_f : cycleSignSum s₁ (by omega) f =
        (if decide ((pathSign p + p.length) % 2 = 1) then 1 else 0) +
        ∑ i ∈ Finset.univ.erase i₀,
          if s (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) then 1 else 0 := by
      unfold cycleSignSum
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · have hcond : f i₀ = a₁ ∧ B₁.digraph M₁ a₁ b := ⟨hi₀, harc_ab⟩
        change (if s₁ (f i₀) b then 1 else 0) = _
        simp only [s₁, hcond, and_self, ↓reduceDIte, ← hp_def]
      · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
        have hine : f i ≠ a₁ := fun h ↦ (Finset.mem_erase.mp hi).1 (f.injective (h.trans hi₀.symm))
        simp only [s₁, hine, false_and, ↓reduceDIte]
    rw [hsum_g] at hgs
    rw [hsum_f]
    by_cases hpar : (pathSign p + p.length) % 2 = 1 <;> simp only [hpar, decide_true, decide_false,
      ↓reduceIte, Bool.false_eq_true] <;> omega
  · push Not at ha₁_mem
    let g : Fin k ↪ U := f.trans ⟨Subtype.val, Subtype.val_injective⟩
    have hg : ∀ i : Fin k, B.digraph M (g i) (g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      have hne : M₁ (f i) ≠ none := fun h ↦ ha₁_mem i (M₁.injective (h.trans ha₁_M.symm))
      exact (leftContraction_digraph_of_ne_none hcut hdeg1 M hM hne).mp (hf i)
    have hgs := hs k hk g hg
    have hsum_eq : cycleSignSum s₁ (by omega) f = cycleSignSum s (by omega) g := by
      unfold cycleSignSum
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [s₁, ha₁_mem i, false_and, ↓reduceDIte, g, Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk]
    rw [hsum_eq]
    exact hgs

end LeftTightCut

end MathLean.Erdos151.C4
