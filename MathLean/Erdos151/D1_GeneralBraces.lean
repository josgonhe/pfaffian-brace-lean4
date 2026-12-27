module

public import MathLean.Erdos151.C4e4_RSTReduction
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
import Mathlib.GroupTheory.Perm.Support.Finset.Card

/-!
# Fase D, Bloque D1: General bipartite braces, matching-independence of Pfaffian signings,
# matching minors, and Little's K₃,₃ obstruction

Formalizes:
1. General finite bipartite graphs (BipGraph U W), embeddings from CubicBip, duality, isomorphism,
   perfect matchings, matching-coveredness, and braces (IsBrace).
2. Exact equivalence between IsCubicBrace (with a strongly connected matching) and IsBrace
   (isBrace_of_isCubicBrace_of_stronglyConnected and isCubicBrace_of_isBrace).
3. Bipartite Pfaffian signings (IsBipartitePfaffianSigning / HasBipartitePfaffianSigning) and the
   Kasteleyn–Vazirani–Yannakakis equivalence:
     hasBipartitePfaffianSigning_iff_hasPfaffianSigning
   together with matching-independence:
     hasPfaffianSigning_of_matching_change.
4. Conformal subgraphs, atomic edge bisubdivisions, and the matching-minor relation
   (HasMatchingMinor), Pfaffian monotonicity (hasBipartitePfaffianSigning_of_matchingMinor),
   and Little's K₃,₃ obstruction (not_pfaffian_of_k33_minor and
   not_cubicBip_pfaffian_of_k33_minor).
-/

@[expose] public section

namespace MathLean.Erdos151.D1

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4

/-! ### 1. General finite bipartite graphs and braces -/

/-- A finite simple bipartite graph on vertex parts U and W. -/
structure BipGraph (U W : Type*) [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] where
  adj : U → W → Prop
  decAdj : DecidableRel adj

attribute [instance] BipGraph.decAdj

namespace BipGraph

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Dual bipartite graph obtained by swapping the two parts U and W. -/
def dual (G : BipGraph U W) : BipGraph W U where
  adj w u := G.adj u w
  decAdj w u := G.decAdj u w

/-- Isomorphism of bipartite graphs preserving the bipartition. -/
structure Iso {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    (G₁ : BipGraph U₁ W₁) (G₂ : BipGraph U₂ W₂) where
  eU : U₁ ≃ U₂
  eW : W₁ ≃ W₂
  map_adj : ∀ u w, G₂.adj (eU u) (eW w) ↔ G₁.adj u w

/-- Contracted digraph of G along a bijection M : U ≃ W. -/
def digraph (G : BipGraph U W) (M : U ≃ W) (u v : U) : Prop :=
  u ≠ v ∧ G.adj v (M u)

/-- G admits a perfect matching. -/
def HasPerfectMatching (G : BipGraph U W) : Prop :=
  ∃ M : U ≃ W, ∀ u, G.adj u (M u)

/-- G is matching-covered: every edge belongs to some perfect matching. -/
def IsMatchingCovered (G : BipGraph U W) : Prop :=
  ∀ u w, G.adj u w → ∃ M : U ≃ W, (∀ x, G.adj x (M x)) ∧ M u = w

/-- Lovász–Plummer expansion characterization of a bipartite brace:
|U| = |W| and every nonempty S ⊆ U with |S| ≤ |U| - 2 has |N(S)| ≥ |S| + 2. -/
def IsBrace (G : BipGraph U W) : Prop :=
  Fintype.card U = Fintype.card W ∧
  ∀ S : Finset U, S.Nonempty → S.card + 2 ≤ Fintype.card U →
    S.card + 2 ≤ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w)).card

end BipGraph

/-- Canonical coercion from CubicBip to BipGraph. -/
def _root_.MathLean.Erdos151.C4.CubicBip.toBipGraph {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W) : BipGraph U W where
  adj := B.adj
  decAdj := B.decAdj

@[simp]
lemma toBipGraph_digraph {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) (M : U ≃ W) :
    B.toBipGraph.digraph M = B.digraph M := rfl

/-! ### Bridge between IsCubicBrace and BipGraph.IsBrace -/

/-- Every cubic bipartite graph satisfying BipGraph.IsBrace is a cubic brace (IsCubicBrace). -/
theorem isCubicBrace_of_isBrace {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {B : CubicBip U W}
    (hbr : B.toBipGraph.IsBrace) : IsCubicBrace B := by
  have hno_right : ∀ A X, ¬ IsRightTightCut B A X := by
    intro A X hcut
    have hXlt : X.card < Fintype.card W := by
      rcases hcut.2.2.1 with ⟨w, hw⟩
      have hss : X ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ X, fun h ↦
          (Finset.mem_sdiff.mp hw).2 (h.symm ▸ Finset.mem_univ w)⟩
      exact (Finset.card_lt_card hss).trans_eq Finset.card_univ
    have hAle : A.card + 2 ≤ Fintype.card U := by
      have := hcut.1; have := B.card_eq; omega
    have hN_sub : Finset.univ.filter (fun w : W ↦ ∃ u ∈ A, B.adj u w) ⊆ X := by
      intro w hw
      by_contra hwX
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, huA, hadj⟩
      exact hcut.2.2.2 w hwX u huA hadj
    have hle := Finset.card_le_card hN_sub
    have hge2 : A.card + 2 ≤ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ A, B.adj u w)).card := hbr.2 A hcut.2.1 hAle
    have := hcut.1
    omega
  refine ⟨fun A X hcut ↦ hno_right _ _ (isRightTightCut_compl_of_isLeftTightCut hcut), hno_right⟩

/-- Conversely, every IsCubicBrace admitting a strongly connected perfect matching satisfies
BipGraph.IsBrace. -/
theorem isBrace_of_isCubicBrace_of_stronglyConnected {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {B : CubicBip U W}
    (hcb : IsCubicBrace B) (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    (hsc : DigraphStronglyConnected (B.digraph M)) :
    B.toBipGraph.IsBrace := by
  refine ⟨B.card_eq, fun S hSne hSle ↦ ?_⟩
  let N : Finset W := Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, B.adj u w)
  have hMS_sub : S.image M ⊆ N := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, huS, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, hM u⟩
  have hS_le_N : S.card ≤ N.card := by
    have := Finset.card_le_card hMS_sub
    rwa [Finset.card_image_of_injective S M.injective] at this
  have hS_ne_N : S.card ≠ N.card := by
    intro heq
    have hMS_eq : S.image M = N := Finset.eq_of_subset_of_card_le hMS_sub
      (by rw [Finset.card_image_of_injective S M.injective, heq])
    rcases hSne with ⟨u₁, hu₁⟩
    have hSc_ne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega)
    rcases hSc_ne with ⟨u₂, hu₂⟩
    have hu₂nS : u₂ ∉ S := (Finset.mem_sdiff.mp hu₂).2
    have hclosed : ∀ x y : U, DigraphReach (B.digraph M) x y → y ∈ S → x ∈ S := by
      intro x y hreach
      induction hreach with
      | refl => exact id
      | tail _ hab ih =>
        intro hyS
        have hMaN : M _ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hyS, hab.2⟩
        rw [← hMS_eq] at hMaN
        rcases Finset.mem_image.mp hMaN with ⟨z, hzS, hMz⟩
        exact ih (M.injective hMz ▸ hzS)
    exact hu₂nS (hclosed u₂ u₁ (hsc u₂ u₁) hu₁)
  have hS1_ne_N : N.card ≠ S.card + 1 := by
    intro hN1
    have hNc_ne : (Finset.univ \ N).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ, ← B.card_eq]
      omega)
    have hcut : IsRightTightCut B S N := by
      refine ⟨hN1, hSne, hNc_ne, fun w hwN u huS hadj ↦ ?_⟩
      exact hwN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, hadj⟩)
    exact hcb.2 S N hcut
  change S.card + 2 ≤ N.card
  omega

/-! ### 2. Bipartite Pfaffian signings and matching-independence -/

/-- A simple cycle of length 2k in G : BipGraph U W is conformal if G - V(C) has a perfect matching. -/
def IsConformalCycle {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) {k : ℕ} (fU : Fin k ↪ U) (fW : Fin k ↪ W) : Prop :=
  (∀ i : Fin k, G.adj (fU i) (fW i)) ∧
  (∀ i : Fin k, G.adj (fU ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro h; subst h; exact Fin.elim0 i))⟩) (fW i)) ∧
  Nonempty { M_rest : {u : U // u ∉ Set.range fU} ≃ {w : W // w ∉ Set.range fW} //
    ∀ u, G.adj u.val (M_rest u).val }

/-- Sum of true-signed edges around a simple 2k-cycle (fU, fW) in G under signing σ. -/
def bipCycleSignSum {U W : Type*} (σ : U → W → Bool) {k : ℕ} (hk : 1 ≤ k)
    (fU : Fin k → U) (fW : Fin k → W) : ℕ :=
  ∑ i : Fin k,
    ((if σ (fU i) (fW i) then 1 else 0) +
     (if σ (fU ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (fW i) then 1 else 0))

/-- σ : U → W → Bool is a bipartite Pfaffian signing of G if every conformal 2k-cycle (k ≥ 2)
has sign sum ≡ k + 1 (mod 2). -/
def IsBipartitePfaffianSigning {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (σ : U → W → Bool) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (fU : Fin k ↪ U) (fW : Fin k ↪ W),
    IsConformalCycle G fU fW →
    bipCycleSignSum σ (by omega) fU fW % 2 = (k + 1) % 2

/-- G admits a bipartite Pfaffian signing. -/
def HasBipartitePfaffianSigning {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) : Prop :=
  ∃ σ : U → W → Bool, IsBipartitePfaffianSigning G σ

/-- Forward direction: a bipartite Pfaffian signing of G induces a digraph Pfaffian signing on
G.digraph M for EVERY perfect matching M of G. -/
theorem hasPfaffianSigning_of_hasBipartitePfaffianSigning {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hpf : HasBipartitePfaffianSigning G)
    (M : U ≃ W) (hM : ∀ u, G.adj u (M u)) :
    HasPfaffianSigning (G.digraph M) := by
  rcases hpf with ⟨σ, hσ⟩
  let s : U → U → Bool := fun u v ↦ xor (σ u (M u)) (σ v (M u))
  refine ⟨s, fun k hk f hf ↦ ?_⟩
  let fW : Fin k ↪ W := f.trans M.toEmbedding
  let M_rest : {u : U // u ∉ Set.range f} ≃ {w : W // w ∉ Set.range fW} :=
    { toFun := fun u ↦ ⟨M u.val, fun ⟨i, hi⟩ ↦ u.property ⟨i, M.injective hi⟩⟩
      invFun := fun w ↦ ⟨M.symm w.val, fun ⟨i, hi⟩ ↦ w.property ⟨i, by simpa [fW] using congrArg M hi⟩⟩
      left_inv := fun u ↦ Subtype.ext (M.symm_apply_apply u.val)
      right_inv := fun w ↦ Subtype.ext (M.apply_symm_apply w.val) }
  have hconf : IsConformalCycle G f fW :=
    ⟨fun i ↦ hM (f i), fun i ↦ (hf i).2, ⟨⟨M_rest, fun u ↦ hM u.val⟩⟩⟩
  have hcyc := hσ k hk f fW hconf
  have hmod : ∀ (n : ℕ) (g₁ g₂ : Fin n → ℕ),
      (∀ i, g₁ i % 2 = g₂ i % 2) → (∑ i, g₁ i) % 2 = (∑ i, g₂ i) % 2 := by
    intro n g₁ g₂ hg
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h1 := ih (fun i ↦ g₁ i.castSucc) (fun i ↦ g₂ i.castSucc) (fun i ↦ hg i.castSucc)
      have h2 := hg (Fin.last m)
      omega
  have heq : cycleSignSum s (by omega : 1 ≤ k) f % 2 =
      bipCycleSignSum σ (by omega : 1 ≤ k) f fW % 2 := by
    refine hmod k _ _ (fun i ↦ ?_)
    change (if xor (σ (f i) (M (f i))) (σ (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (M (f i))) then 1 else 0) % 2 =
      ((if σ (f i) (M (f i)) then 1 else 0) +
       (if σ (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (M (f i)) then 1 else 0)) % 2
    cases σ (f i) (M (f i)) <;>
      cases σ (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (M (f i)) <;> rfl
  rw [heq, hcyc]

/-! ### Converse direction (Kasteleyn–Vazirani–Yannakakis permutation-sign lemma) -/

private def unitsSignParity (e : ℤˣ) : ℕ := if e = 1 then 0 else 1

private lemma unitsSignParity_mul (a b : ℤˣ) :
    unitsSignParity (a * b) % 2 = (unitsSignParity a + unitsSignParity b) % 2 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> decide

private lemma exists_cycle_of_ne {U : Type*} [Fintype U] [DecidableEq U]
    (π : Equiv.Perm U) (u₀ : U) (hu₀ : π u₀ ≠ u₀) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (f : Fin k ↪ U),
      f ⟨0, by omega⟩ = u₀ ∧
      ∀ i : Fin k, π (f i) = f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  have hex : ∃ m : ℕ, 0 < m ∧ (π ^ m) u₀ = u₀ := by
    rcases Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (π ^ n) u₀) with ⟨a, b, hne, hab⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨b - a, by omega, ?_⟩
      have hcancel : (π ^ a) ((π ^ (b - a)) u₀) = (π ^ a) u₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), ← hab]
      exact (π ^ a).injective hcancel
    · refine ⟨a - b, by omega, ?_⟩
      have hcancel : (π ^ b) ((π ^ (a - b)) u₀) = (π ^ b) u₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), hab]
      exact (π ^ b).injective hcancel
  classical
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ (π ^ k) u₀ = u₀ := Nat.find_spec hex
  have hk_min : ∀ m : ℕ, 0 < m → m < k → (π ^ m) u₀ ≠ u₀ := fun m hpos hlt h ↦
    Nat.find_min hex hlt ⟨hpos, h⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at hk_spec
    exact hu₀ hk_spec.2
  let f : Fin k ↪ U :=
    ⟨fun i ↦ (π ^ i.val) u₀, by
      intro i j hij
      dsimp only at hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hcancel : (π ^ i.val) ((π ^ (j.val - i.val)) u₀) = (π ^ i.val) u₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), ← hij]
        exact hk_min (j.val - i.val) (by omega) (by omega) ((π ^ i.val).injective hcancel)
      · have hcancel : (π ^ j.val) ((π ^ (i.val - j.val)) u₀) = (π ^ j.val) u₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), hij]
        exact hk_min (i.val - j.val) (by omega) (by omega) ((π ^ j.val).injective hcancel)⟩
  have hf : ∀ i : Fin k, f i = (π ^ i.val) u₀ := fun _ ↦ rfl
  refine ⟨k, hk2, f, by rw [hf]; simp, fun i ↦ ?_⟩
  rw [hf, hf]
  by_cases hlast : i.val + 1 = k
  · have hmod0 : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
    simp only [hmod0, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hlast, hk_spec.2]
  · have hlt : i.val + 1 < k := by omega
    simp only [Nat.mod_eq_of_lt hlt]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']

private def cyclePerm {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 1 ≤ k) (f : Fin k ↪ U) : Equiv.Perm U :=
  let e : Equiv.Perm {u // u ∈ Set.range f} :=
    { toFun := fun x ↦ ⟨f ⟨(((Finset.univ.filter (fun i : Fin k ↦ f i = x.val)).min' (by
          rcases x.property with ⟨i, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)).val + 1) % k,
          Nat.mod_lt _ (by omega)⟩, ⟨_, rfl⟩⟩
      invFun := fun x ↦ ⟨f ⟨(((Finset.univ.filter (fun i : Fin k ↦ f i = x.val)).min' (by
          rcases x.property with ⟨i, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)).val + (k - 1)) % k,
          Nat.mod_lt _ (by omega)⟩, ⟨_, rfl⟩⟩
      left_inv := fun x ↦ by
        rcases x with ⟨u, i, rfl⟩
        apply Subtype.ext
        have hidx : ∀ (j : Fin k) (hne : (Finset.univ.filter (fun t : Fin k ↦ f t = f j)).Nonempty),
            (Finset.univ.filter (fun t : Fin k ↦ f t = f j)).min' hne = j := by
          intro j hne
          have hsing : Finset.univ.filter (fun t : Fin k ↦ f t = f j) = {j} := by
            ext t; simp [f.injective.eq_iff]
          simp only [hsing, Finset.min'_singleton]
        dsimp only
        rw [hidx i, hidx]
        congr 1; ext; dsimp only
        have : ((i.val + 1) % k + (k - 1)) % k = (i.val + k) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun x ↦ by
        rcases x with ⟨u, i, rfl⟩
        apply Subtype.ext
        have hidx : ∀ (j : Fin k) (hne : (Finset.univ.filter (fun t : Fin k ↦ f t = f j)).Nonempty),
            (Finset.univ.filter (fun t : Fin k ↦ f t = f j)).min' hne = j := by
          intro j hne
          have hsing : Finset.univ.filter (fun t : Fin k ↦ f t = f j) = {j} := by
            ext t; simp [f.injective.eq_iff]
          simp only [hsing, Finset.min'_singleton]
        dsimp only
        rw [hidx i, hidx]
        congr 1; ext; dsimp only
        have : ((i.val + (k - 1)) % k + 1) % k = (i.val + k) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  Equiv.Perm.ofSubtype e

private lemma cyclePerm_apply_f {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 1 ≤ k) (f : Fin k ↪ U) (i : Fin k) :
    cyclePerm hk f (f i) = f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  classical
  unfold cyclePerm
  dsimp only
  rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun u ↦ u ∈ Set.range f) _ (⟨i, rfl⟩ : f i ∈ Set.range f)]
  have hsing : Finset.univ.filter (fun t : Fin k ↦ f t = f i) = {i} := by
    ext t; simp [f.injective.eq_iff]
  change f ⟨(((Finset.univ.filter (fun t : Fin k ↦ f t = f i)).min' _).val + 1) % k, _⟩ = _
  simp only [hsing, Finset.min'_singleton]

private lemma cyclePerm_apply_not_mem {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 1 ≤ k) (f : Fin k ↪ U) {u : U} (hu : u ∉ Set.range f) :
    cyclePerm hk f u = u := by
  classical
  dsimp only [cyclePerm]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hu

private lemma cyclePerm_sign_parity {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 2 ≤ k) (f : Fin k ↪ U) :
    unitsSignParity (Equiv.Perm.sign (cyclePerm (by omega) f)) % 2 = (k + 1) % 2 := by
  classical
  have hcyc : Equiv.Perm.IsCycle (cyclePerm (by omega : 1 ≤ k) f) := by
    refine ⟨f ⟨0, by omega⟩, ?_, fun y hy ↦ ?_⟩
    · rw [cyclePerm_apply_f]
      intro heq
      have h01 := congrArg Fin.val (f.injective heq)
      simp only [Nat.mod_eq_of_lt (by omega : 1 < k)] at h01
      omega
    · have hymem : y ∈ Set.range f := by
        by_contra h; exact hy (cyclePerm_apply_not_mem _ f h)
      rcases hymem with ⟨j, rfl⟩
      have hpow : ∀ n : ℕ, (cyclePerm (by omega : 1 ≤ k) f ^ n) (f ⟨0, by omega⟩) =
          f ⟨n % k, Nat.mod_lt _ (by omega)⟩ := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclePerm_apply_f]
          congr 1; ext; dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      refine ⟨(j.val : ℤ), ?_⟩
      rw [zpow_natCast, hpow]
      congr 1; ext
      exact Nat.mod_eq_of_lt j.isLt
  have hsupp : Equiv.Perm.supportFinset (cyclePerm (by omega : 1 ≤ k) f) = Finset.univ.image f := by
    ext u
    rw [Equiv.Perm.mem_supportFinset_iff, Finset.mem_image]
    constructor
    · intro hne
      by_contra hnot
      push_neg at hnot
      exact hne (cyclePerm_apply_not_mem _ f (fun ⟨i, hi⟩ ↦ hnot i (Finset.mem_univ i) hi))
    · rintro ⟨i, _, rfl⟩
      rw [cyclePerm_apply_f]
      intro heq
      have hv := congrArg Fin.val (f.injective heq)
      dsimp only at hv
      by_cases hlast : i.val + 1 = k
      · rw [hlast, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k)] at hv; omega
  have hsign := Equiv.Perm.IsCycle.sign hcyc
  rw [hsupp, Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin] at hsign
  rw [hsign]
  have hpow : ∀ n : ℕ, unitsSignParity (-((-1 : ℤˣ) ^ n)) % 2 = (n + 1) % 2 := by
    intro n
    have hneg : -((-1 : ℤˣ) ^ n) = (-1 : ℤˣ) * (-1 : ℤˣ) ^ n := by simp
    rw [hneg, unitsSignParity_mul]
    have h1 : unitsSignParity (-1 : ℤˣ) = 1 := by decide
    have hp : ∀ m : ℕ, unitsSignParity ((-1 : ℤˣ) ^ m) % 2 = m % 2 := by
      intro m; induction m with
      | zero => decide
      | succ t ih => rw [pow_succ, unitsSignParity_mul]; omega
    have := hp n
    omega
  exact hpow k

private lemma perm_sign_parity_of_pfaffian {U : Type*} [Fintype U] [DecidableEq U]
    {D : U → U → Prop} {s : U → U → Bool} (hs : IsPfaffianSigning D s)
    (π : Equiv.Perm U) (hπ : ∀ u, π u ≠ u → D u (π u)) :
    (∑ u ∈ Equiv.Perm.supportFinset π, if s u (π u) then 1 else 0) % 2 =
      unitsSignParity (Equiv.Perm.sign π) % 2 := by
  suffices ∀ n : ℕ, ∀ π : Equiv.Perm U, (Equiv.Perm.supportFinset π).card = n →
      (∀ u, π u ≠ u → D u (π u)) →
      (∑ u ∈ Equiv.Perm.supportFinset π, if s u (π u) then 1 else 0) % 2 =
        unitsSignParity (Equiv.Perm.sign π) % 2 from this _ π rfl hπ
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro π hcard hπ
    by_cases hempty : Equiv.Perm.supportFinset π = ∅
    · have h1 : π = 1 := Equiv.Perm.supportFinset_eq_empty_iff.mp hempty
      rw [hempty, h1, Equiv.Perm.sign_one]; simp [unitsSignParity]
    · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨u₀, hu₀⟩
      have hu₀ne : π u₀ ≠ u₀ := Equiv.Perm.mem_supportFinset_iff.mp hu₀
      rcases exists_cycle_of_ne π u₀ hu₀ne with ⟨k, hk, f, _, hf⟩
      let c := cyclePerm (by omega : 1 ≤ k) f
      let π' := c⁻¹ * π
      have hcf : ∀ i : Fin k, c (f i) = π (f i) := by
        intro i; rw [cyclePerm_apply_f, hf i]
      have hπ'_on : ∀ i : Fin k, π' (f i) = f i := by
        intro i
        change c⁻¹ (π (f i)) = f i
        rw [← hcf i]; exact c.symm_apply_apply (f i)
      have hπ'_off : ∀ u, u ∉ Set.range f → π' u = π u := by
        intro u hu
        change c⁻¹ (π u) = π u
        have hπu_not : π u ∉ Set.range f := by
          rintro ⟨i, hi⟩
          have hprev : f ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = u := by
            apply π.injective
            rw [hf, ← hi]
            congr 1; ext
            have h1 : ((i.val + (k - 1)) % k + 1) % k = (i.val + k) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            change ((i.val + (k - 1)) % k + 1) % k = i.val
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          exact hu ⟨_, hprev⟩
        have hc_fix : c (π u) = π u := cyclePerm_apply_not_mem _ f hπu_not
        exact Equiv.Perm.inv_eq_iff_eq.mpr hc_fix.symm
      have hsupp_split : Equiv.Perm.supportFinset π = (Finset.univ.image f) ∪ Equiv.Perm.supportFinset π' := by
        ext u
        simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · intro hne
          by_cases h : ∃ i, f i = u
          · exact Or.inl h
          · exact Or.inr (by rwa [hπ'_off u h])
        · rintro (⟨i, rfl⟩ | hne)
          · rw [hf i]
            intro heq
            have hv := congrArg Fin.val (f.injective heq)
            dsimp only at hv
            by_cases hlast : i.val + 1 = k
            · rw [hlast, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k)] at hv; omega
          · by_cases h : ∃ i, f i = u
            · rcases h with ⟨i, rfl⟩; exact (hne (hπ'_on i)).elim
            · rwa [hπ'_off u h] at hne
      have hdisj : Disjoint (Finset.univ.image f) (Equiv.Perm.supportFinset π') := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu1 with ⟨i, _, rfl⟩
        exact (Equiv.Perm.mem_supportFinset_iff.mp hu2) (hπ'_on i)
      have hlt : (Equiv.Perm.supportFinset π').card < n := by
        have hc := congrArg Finset.card hsupp_split
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ f.injective,
          Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hπ'_D : ∀ u, π' u ≠ u → D u (π' u) := by
        intro u hne
        have hnot : u ∉ Set.range f := fun ⟨i, hi⟩ ↦ hne (hi ▸ hπ'_on i)
        have hEq := hπ'_off u hnot
        rw [hEq] at hne ⊢
        exact hπ u hne
      have hih := ih (Equiv.Perm.supportFinset π').card hlt π' rfl hπ'_D
      have hDf : ∀ i : Fin k, D (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
        intro i
        rw [← hf i]
        refine hπ (f i) ?_
        rw [hf i]
        intro heq
        have hv := congrArg Fin.val (f.injective heq)
        dsimp only at hv
        by_cases hlast : i.val + 1 = k
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k)] at hv; omega
      have hcyc_mod := hs k hk f hDf
      have hsum_f : (∑ u ∈ Finset.univ.image f, if s u (π u) then 1 else 0) =
          cycleSignSum s (by omega) f := by
        rw [Finset.sum_image (fun a _ b _ h ↦ f.injective h)]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [hf i]
      have hsum_π' : (∑ u ∈ Equiv.Perm.supportFinset π', if s u (π u) then 1 else 0) =
          ∑ u ∈ Equiv.Perm.supportFinset π', if s u (π' u) then 1 else 0 := by
        refine Finset.sum_congr rfl (fun u hu ↦ ?_)
        have hnot : u ∉ Set.range f := fun ⟨i, hi⟩ ↦ (Equiv.Perm.mem_supportFinset_iff.mp hu) (hi ▸ hπ'_on i)
        rw [hπ'_off u hnot]
      rw [hsupp_split, Finset.sum_union hdisj, hsum_f, hsum_π']
      have hπ_eq : π = c * π' := by simp [π']
      have hsign_eq : Equiv.Perm.sign π = Equiv.Perm.sign c * Equiv.Perm.sign π' := by
        rw [hπ_eq, Equiv.Perm.sign_mul]
      have hpc : unitsSignParity (Equiv.Perm.sign c) % 2 = (k + 1) % 2 := cyclePerm_sign_parity hk f
      rw [hsign_eq, unitsSignParity_mul]
      omega

/-- Helper: any conformal cycle in G yields a perfect matching of G. -/
private lemma hasPerfectMatching_of_conformalCycle {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {k : ℕ} {fU : Fin k ↪ U} {fW : Fin k ↪ W}
    (hconf : IsConformalCycle G fU fW) : G.HasPerfectMatching := by
  rcases hconf with ⟨hadj1, _, ⟨⟨M_rest, hM_rest⟩⟩⟩
  classical
  have hidxU : ∀ u : U, u ∈ Set.range fU → ∃! i : Fin k, fU i = u := fun u ⟨i, hi⟩ ↦
    ⟨i, hi, fun j hj ↦ fU.injective (hj.trans hi.symm)⟩
  have hidxW : ∀ w : W, w ∈ Set.range fW → ∃! i : Fin k, fW i = w := fun w ⟨i, hi⟩ ↦
    ⟨i, hi, fun j hj ↦ fW.injective (hj.trans hi.symm)⟩
  let idxU : {u : U // u ∈ Set.range fU} → Fin k := fun u ↦ Classical.choose (hidxU u.val u.prop)
  have hidxU_spec : ∀ u, fU (idxU u) = u.val := fun u ↦ (Classical.choose_spec (hidxU u.val u.prop)).1
  let idxW : {w : W // w ∈ Set.range fW} → Fin k := fun w ↦ Classical.choose (hidxW w.val w.prop)
  have hidxW_spec : ∀ w, fW (idxW w) = w.val := fun w ↦ (Classical.choose_spec (hidxW w.val w.prop)).1
  refine ⟨
    { toFun := fun u ↦ if hu : u ∈ Set.range fU then fW (idxU ⟨u, hu⟩) else (M_rest ⟨u, hu⟩).val
      invFun := fun w ↦ if hw : w ∈ Set.range fW then fU (idxW ⟨w, hw⟩) else (M_rest.symm ⟨w, hw⟩).val
      left_inv := fun u ↦ by
        dsimp only
        by_cases hu : u ∈ Set.range fU
        · simp only [dif_pos hu]
          have hw : fW (idxU ⟨u, hu⟩) ∈ Set.range fW := ⟨idxU ⟨u, hu⟩, rfl⟩
          simp only [dif_pos hw]
          have h1 : idxW ⟨fW (idxU ⟨u, hu⟩), hw⟩ = idxU ⟨u, hu⟩ :=
            fW.injective (hidxW_spec _)
          rw [h1, hidxU_spec]
        · rw [dif_neg hu, dif_neg (M_rest ⟨u, hu⟩).prop]
          exact congrArg Subtype.val (M_rest.symm_apply_apply ⟨u, hu⟩)
      right_inv := fun w ↦ by
        dsimp only
        by_cases hw : w ∈ Set.range fW
        · simp only [dif_pos hw]
          have hu : fU (idxW ⟨w, hw⟩) ∈ Set.range fU := ⟨idxW ⟨w, hw⟩, rfl⟩
          simp only [dif_pos hu]
          have h1 : idxU ⟨fU (idxW ⟨w, hw⟩), hu⟩ = idxW ⟨w, hw⟩ :=
            fU.injective (hidxU_spec _)
          rw [h1, hidxW_spec]
        · rw [dif_neg hw, dif_neg (M_rest.symm ⟨w, hw⟩).prop]
          exact congrArg Subtype.val (M_rest.apply_symm_apply ⟨w, hw⟩) },
    fun u ↦ by
      by_cases hu : u ∈ Set.range fU
      · simp only [Equiv.coe_fn_mk, dif_pos hu]
        have := hadj1 (idxU ⟨u, hu⟩)
        rwa [hidxU_spec] at this
      · simp only [Equiv.coe_fn_mk, dif_neg hu]
        exact hM_rest ⟨u, hu⟩⟩

/-- **Kasteleyn–Vazirani–Yannakakis equivalence:**
for any bipartite graph G with a perfect matching M, G admits a bipartite Pfaffian signing
iff the contracted digraph G.digraph M admits a digraph Pfaffian signing. -/
theorem hasBipartitePfaffianSigning_iff_hasPfaffianSigning {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (M : U ≃ W) (hM : ∀ u, G.adj u (M u)) :
    HasBipartitePfaffianSigning G ↔ HasPfaffianSigning (G.digraph M) := by
  constructor
  · exact fun h ↦ hasPfaffianSigning_of_hasBipartitePfaffianSigning h M hM
  · rintro ⟨s, hs⟩
    let σ : U → W → Bool := fun v w ↦ if v = M.symm w then false else s (M.symm w) v
    refine ⟨σ, fun k hk fU fW hconf ↦ ?_⟩
    rcases hconf with ⟨hadj1, hadj2, ⟨⟨M_rest, hM_rest⟩⟩⟩
    classical
    have hidxU : ∀ u : U, u ∈ Set.range fU → ∃! i : Fin k, fU i = u := fun u ⟨i, hi⟩ ↦
      ⟨i, hi, fun j hj ↦ fU.injective (hj.trans hi.symm)⟩
    have hidxW : ∀ w : W, w ∈ Set.range fW → ∃! i : Fin k, fW i = w := fun w ⟨i, hi⟩ ↦
      ⟨i, hi, fun j hj ↦ fW.injective (hj.trans hi.symm)⟩
    let idxU : {u : U // u ∈ Set.range fU} → Fin k := fun u ↦ Classical.choose (hidxU u.val u.prop)
    have hidxU_spec : ∀ u, fU (idxU u) = u.val := fun u ↦ (Classical.choose_spec (hidxU u.val u.prop)).1
    let idxW : {w : W // w ∈ Set.range fW} → Fin k := fun w ↦ Classical.choose (hidxW w.val w.prop)
    have hidxW_spec : ∀ w, fW (idxW w) = w.val := fun w ↦ (Classical.choose_spec (hidxW w.val w.prop)).1
    let M₁ : U ≃ W :=
      { toFun := fun u ↦ if hu : u ∈ Set.range fU then fW (idxU ⟨u, hu⟩) else (M_rest ⟨u, hu⟩).val
        invFun := fun w ↦ if hw : w ∈ Set.range fW then fU (idxW ⟨w, hw⟩) else (M_rest.symm ⟨w, hw⟩).val
        left_inv := fun u ↦ by
          dsimp only
          by_cases hu : u ∈ Set.range fU
          · simp only [dif_pos hu]
            have hw : fW (idxU ⟨u, hu⟩) ∈ Set.range fW := ⟨idxU ⟨u, hu⟩, rfl⟩
            simp only [dif_pos hw]
            have h1 : idxW ⟨fW (idxU ⟨u, hu⟩), hw⟩ = idxU ⟨u, hu⟩ :=
              fW.injective (hidxW_spec _)
            rw [h1, hidxU_spec]
          · rw [dif_neg hu, dif_neg (M_rest ⟨u, hu⟩).prop]
            exact congrArg Subtype.val (M_rest.symm_apply_apply ⟨u, hu⟩)
        right_inv := fun w ↦ by
          dsimp only
          by_cases hw : w ∈ Set.range fW
          · simp only [dif_pos hw]
            have hu : fU (idxW ⟨w, hw⟩) ∈ Set.range fU := ⟨idxW ⟨w, hw⟩, rfl⟩
            simp only [dif_pos hu]
            have h1 : idxU ⟨fU (idxW ⟨w, hw⟩), hu⟩ = idxW ⟨w, hw⟩ :=
              fU.injective (hidxU_spec _)
            rw [h1, hidxW_spec]
          · rw [dif_neg hw, dif_neg (M_rest.symm ⟨w, hw⟩).prop]
            exact congrArg Subtype.val (M_rest.apply_symm_apply ⟨w, hw⟩) }
    have hM₁_adj : ∀ u, G.adj u (M₁ u) := by
      intro u
      dsimp only [M₁, Equiv.coe_fn_mk]
      by_cases hu : u ∈ Set.range fU
      · simp only [dif_pos hu]
        have := hadj1 (idxU ⟨u, hu⟩)
        rwa [hidxU_spec] at this
      · simp only [dif_neg hu]
        exact hM_rest ⟨u, hu⟩
    let c := cyclePerm (by omega : 1 ≤ k) fU
    let M₂ : U ≃ W := c.symm.trans M₁
    have hM₁_fU : ∀ i : Fin k, M₁ (fU i) = fW i := by
      intro i
      have hi : fU i ∈ Set.range fU := ⟨i, rfl⟩
      dsimp only [M₁, Equiv.coe_fn_mk]
      simp only [dif_pos hi]
      have : idxU ⟨fU i, hi⟩ = i := fU.injective (hidxU_spec _)
      rw [this]
    have hM₂_adj : ∀ u, G.adj u (M₂ u) := by
      intro u
      by_cases hu : u ∈ Set.range fU
      · rcases hu with ⟨j, rfl⟩
        let i : Fin k := ⟨(j.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
        have hj : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
          ext; dsimp [i]
          have : ((j.val + (k - 1)) % k + 1) % k = (j.val + k) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hc_inv : c.symm (fU j) = fU i := by
          apply c.injective
          rw [Equiv.apply_symm_apply, cyclePerm_apply_f, hj]
        change G.adj (fU j) (M₁ (c.symm (fU j)))
        rw [hc_inv, hM₁_fU i, ← hj]
        exact hadj2 i
      · change G.adj u (M₁ (c.symm u))
        have hfix : c.symm u = u := Equiv.Perm.inv_eq_iff_eq.mpr (cyclePerm_apply_not_mem _ fU hu).symm
        rw [hfix]
        exact hM₁_adj u
    have hmatch_parity : ∀ (M' : U ≃ W), (∀ u, G.adj u (M' u)) →
        (∑ u : U, if σ u (M' u) then 1 else 0) % 2 =
          unitsSignParity (Equiv.Perm.sign (M.trans M'.symm)) % 2 := by
      intro M' hM'
      let π : Equiv.Perm U := M.trans M'.symm
      have hπ_D : ∀ u, π u ≠ u → G.digraph M u (π u) := by
        intro u hne
        refine ⟨hne.symm, ?_⟩
        have h := hM' (π u)
        simpa [π, Equiv.trans_apply] using h
      have hperm := perm_sign_parity_of_pfaffian hs π hπ_D
      have hsum_eq : (∑ u : U, if σ u (M' u) then 1 else 0) =
          ∑ u ∈ Equiv.Perm.supportFinset π, if s u (π u) then 1 else 0 := by
        have hre : (∑ u : U, if σ u (M' u) then 1 else 0) =
            ∑ u : U, if σ (π u) (M' (π u)) then 1 else 0 :=
          (Equiv.sum_comp π (fun u ↦ if σ u (M' u) then 1 else 0)).symm
        rw [hre]
        have hterm : ∀ u : U, (if σ (π u) (M' (π u)) then 1 else 0) =
            if u ∈ Equiv.Perm.supportFinset π then (if s u (π u) then 1 else 0) else 0 := by
          intro u
          have hM'π : M' (π u) = M u := by simp [π]
          rw [hM'π]
          by_cases hmem : u ∈ Equiv.Perm.supportFinset π
          · have hne : π u ≠ u := Equiv.Perm.mem_supportFinset_iff.mp hmem
            simp [σ, hmem, hne]
          · have heq : π u = u := by
              by_contra hne; exact hmem (Equiv.Perm.mem_supportFinset_iff.mpr hne)
            simp [σ, hmem, heq]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum_eq, hperm]
    have hp1 := hmatch_parity M₁ hM₁_adj
    have hp2 := hmatch_parity M₂ hM₂_adj
    have hperm_rel : M.trans M₂.symm = c * (M.trans M₁.symm) := by
      ext u; simp [M₂, Equiv.Perm.mul_apply]
    rw [hperm_rel, Equiv.Perm.sign_mul, unitsSignParity_mul] at hp2
    have hpc : unitsSignParity (Equiv.Perm.sign c) % 2 = (k + 1) % 2 := cyclePerm_sign_parity hk fU
    have hsum_add : ((∑ u : U, if σ u (M₁ u) then 1 else 0) +
        (∑ u : U, if σ u (M₂ u) then 1 else 0)) % 2 =
        bipCycleSignSum σ (by omega) fU fW % 2 := by
      let S : Finset U := Finset.univ.image fU
      have hsplit1 : ∑ u : U, (if σ u (M₁ u) then 1 else 0) =
          (∑ u ∈ S, if σ u (M₁ u) then 1 else 0) +
          (∑ u ∈ Finset.univ \ S, if σ u (M₁ u) then 1 else 0) :=
        (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
      have hsplit2 : ∑ u : U, (if σ u (M₂ u) then 1 else 0) =
          (∑ u ∈ S, if σ u (M₂ u) then 1 else 0) +
          (∑ u ∈ Finset.univ \ S, if σ u (M₂ u) then 1 else 0) :=
        (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
      have hcompl : (∑ u ∈ Finset.univ \ S, if σ u (M₂ u) then 1 else 0) =
          ∑ u ∈ Finset.univ \ S, if σ u (M₁ u) then 1 else 0 := by
        refine Finset.sum_congr rfl (fun u hu ↦ ?_)
        have hnot : u ∉ Set.range fU := fun ⟨i, hi⟩ ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        have hfix : c.symm u = u := Equiv.Perm.inv_eq_iff_eq.mpr (cyclePerm_apply_not_mem _ fU hnot).symm
        change (if σ u (M₁ (c.symm u)) then 1 else 0) = _
        rw [hfix]
      have hS1 : (∑ u ∈ S, if σ u (M₁ u) then 1 else 0) =
          ∑ i : Fin k, if σ (fU i) (fW i) then 1 else 0 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ fU.injective h)]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [hM₁_fU i]
      have hS2 : (∑ u ∈ S, if σ u (M₂ u) then 1 else 0) =
          ∑ i : Fin k, if σ (fU ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (fW i) then 1 else 0 := by
        let g : Fin k → U := fun i ↦ fU ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hg_inj : Function.Injective g := by
          intro a b hab
          have h1 : c (fU a) = c (fU b) := by
            rw [cyclePerm_apply_f, cyclePerm_apply_f]; exact hab
          exact fU.injective (c.injective h1)
        have hSg : S = Finset.univ.image g := by
          ext u
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩
            refine ⟨⟨(j.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
            dsimp [g]; congr 1; ext; dsimp only
            have : ((j.val + (k - 1)) % k + 1) % k = (j.val + k) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
        rw [hSg, Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        have hM2g : M₂ (g i) = fW i := by
          change M₁ (c.symm (g i)) = fW i
          have hc : c (fU i) = g i := cyclePerm_apply_f _ fU i
          rw [← hc, Equiv.symm_apply_apply, hM₁_fU i]
        rw [hM2g]
      rw [hsplit1, hsplit2, hcompl, hS1, hS2]
      have hbip : bipCycleSignSum σ (by omega) fU fW =
          (∑ i : Fin k, if σ (fU i) (fW i) then 1 else 0) +
          (∑ i : Fin k, if σ (fU ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (fW i) then 1 else 0) :=
        Finset.sum_add_distrib
      rw [hbip]
      omega
    omega

/-- **Matching-independence of digraph Pfaffian signings:**
for any bipartite graph G and any two perfect matchings M₁, M₂ of G,
G.digraph M₁ has a Pfaffian signing iff G.digraph M₂ has a Pfaffian signing. -/
theorem hasPfaffianSigning_of_matching_change {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (M₁ M₂ : U ≃ W)
    (hM₁ : ∀ u, G.adj u (M₁ u)) (hM₂ : ∀ u, G.adj u (M₂ u)) :
    HasPfaffianSigning (G.digraph M₁) ↔ HasPfaffianSigning (G.digraph M₂) :=
  (hasBipartitePfaffianSigning_iff_hasPfaffianSigning G M₁ hM₁).symm.trans
    (hasBipartitePfaffianSigning_iff_hasPfaffianSigning G M₂ hM₂)

/-! ### 3. Conformal subgraphs, bisubdivisions, matching minors, and Little's obstruction -/

/-- H is a conformal subgraph of G: H embeds into G and G - V(H) has a perfect matching. -/
structure ConformalSubgraph {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    (H : BipGraph U₁ W₁) (G : BipGraph U₂ W₂) where
  ιU : U₁ ↪ U₂
  ιW : W₁ ↪ W₂
  map_adj : ∀ u w, H.adj u w → G.adj (ιU u) (ιW w)
  M_rest : {u : U₂ // u ∉ Set.range ιU} ≃ {w : W₂ // w ∉ Set.range ιW}
  M_rest_adj : ∀ u, G.adj u.val (M_rest u).val

/-- Pfaffian signings are inherited by conformal subgraphs. -/
theorem hasBipartitePfaffianSigning_of_conformalSubgraph {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph H G) (hpf : HasBipartitePfaffianSigning G) :
    HasBipartitePfaffianSigning H := by
  rcases hpf with ⟨σ, hσ⟩
  refine ⟨fun u w ↦ σ (cs.ιU u) (cs.ιW w), fun k hk fU fW hconf ↦ ?_⟩
  rcases hconf with ⟨h1, h2, ⟨⟨M_H, hM_H⟩⟩⟩
  let gU : Fin k ↪ U₂ := fU.trans cs.ιU
  let gW : Fin k ↪ W₂ := fW.trans cs.ιW
  classical
  have hpreU : ∀ u : U₂, u ∈ Set.range cs.ιU → ∃! x : U₁, cs.ιU x = u := fun u ⟨x, hx⟩ ↦
    ⟨x, hx, fun y hy ↦ cs.ιU.injective (hy.trans hx.symm)⟩
  have hpreW : ∀ w : W₂, w ∈ Set.range cs.ιW → ∃! y : W₁, cs.ιW y = w := fun w ⟨y, hy⟩ ↦
    ⟨y, hy, fun z hz ↦ cs.ιW.injective (hz.trans hy.symm)⟩
  let M_G : {u : U₂ // u ∉ Set.range gU} ≃ {w : W₂ // w ∉ Set.range gW} :=
    { toFun := fun u ↦
        if hu : u.val ∈ Set.range cs.ιU then
          let x := Classical.choose (hpreU u.val hu)
          have hx : cs.ιU x = u.val := (Classical.choose_spec (hpreU u.val hu)).1
          have hxf : x ∉ Set.range fU := fun ⟨i, hi⟩ ↦ u.prop ⟨i, by simpa [gU, hi] using hx⟩
          ⟨cs.ιW (M_H ⟨x, hxf⟩).val, fun ⟨i, hi⟩ ↦ (M_H ⟨x, hxf⟩).prop ⟨i, cs.ιW.injective hi⟩⟩
        else
          ⟨(cs.M_rest ⟨u.val, hu⟩).val, fun ⟨i, hi⟩ ↦ (cs.M_rest ⟨u.val, hu⟩).prop ⟨fW i, hi⟩⟩
      invFun := fun w ↦
        if hw : w.val ∈ Set.range cs.ιW then
          let y := Classical.choose (hpreW w.val hw)
          have hy : cs.ιW y = w.val := (Classical.choose_spec (hpreW w.val hw)).1
          have hyf : y ∉ Set.range fW := fun ⟨i, hi⟩ ↦ w.prop ⟨i, by simpa [gW, hi] using hy⟩
          ⟨cs.ιU (M_H.symm ⟨y, hyf⟩).val, fun ⟨i, hi⟩ ↦ (M_H.symm ⟨y, hyf⟩).prop ⟨i, cs.ιU.injective hi⟩⟩
        else
          ⟨(cs.M_rest.symm ⟨w.val, hw⟩).val, fun ⟨i, hi⟩ ↦ (cs.M_rest.symm ⟨w.val, hw⟩).prop ⟨fU i, hi⟩⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        dsimp only
        split_ifs with hu hw hw'
        · set x := Classical.choose (hpreU u.val hu)
          have hx : cs.ιU x = u.val := (Classical.choose_spec (hpreU u.val hu)).1
          have hxf : x ∉ Set.range fU := fun ⟨i, hi⟩ ↦ u.prop ⟨i, by simpa [gU, hi] using hx⟩
          have hchoose : Classical.choose (hpreW (cs.ιW (M_H ⟨x, hxf⟩).val) hw) = (M_H ⟨x, hxf⟩).val :=
            cs.ιW.injective (Classical.choose_spec (hpreW _ hw)).1
          have hprop : Classical.choose (hpreW (cs.ιW (M_H ⟨x, hxf⟩).val) hw) ∉ Set.range fW :=
            hchoose.symm ▸ (M_H ⟨x, hxf⟩).prop
          have hsub : (⟨Classical.choose (hpreW (cs.ιW (M_H ⟨x, hxf⟩).val) hw), hprop⟩ :
              {w : W₁ // w ∉ Set.range fW}) = M_H ⟨x, hxf⟩ := Subtype.ext hchoose
          change cs.ιU (M_H.symm ⟨Classical.choose (hpreW (cs.ιW (M_H ⟨x, hxf⟩).val) hw), hprop⟩).val = u.val
          rw [hsub, M_H.symm_apply_apply, hx]
        · exact (hw ⟨_, rfl⟩).elim
        · exact ((cs.M_rest ⟨u.val, hu⟩).prop hw').elim
        · simpa using congrArg Subtype.val (cs.M_rest.symm_apply_apply ⟨u.val, hu⟩)
      right_inv := fun w ↦ by
        apply Subtype.ext
        dsimp only
        split_ifs with hw hu hu'
        · set y := Classical.choose (hpreW w.val hw)
          have hy : cs.ιW y = w.val := (Classical.choose_spec (hpreW w.val hw)).1
          have hyf : y ∉ Set.range fW := fun ⟨i, hi⟩ ↦ w.prop ⟨i, by simpa [gW, hi] using hy⟩
          have hchoose : Classical.choose (hpreU (cs.ιU (M_H.symm ⟨y, hyf⟩).val) hu) =
              (M_H.symm ⟨y, hyf⟩).val := cs.ιU.injective (Classical.choose_spec (hpreU _ hu)).1
          have hprop : Classical.choose (hpreU (cs.ιU (M_H.symm ⟨y, hyf⟩).val) hu) ∉ Set.range fU :=
            hchoose.symm ▸ (M_H.symm ⟨y, hyf⟩).prop
          have hsub : (⟨Classical.choose (hpreU (cs.ιU (M_H.symm ⟨y, hyf⟩).val) hu), hprop⟩ :
              {u : U₁ // u ∉ Set.range fU}) = M_H.symm ⟨y, hyf⟩ := Subtype.ext hchoose
          change cs.ιW (M_H ⟨Classical.choose (hpreU (cs.ιU (M_H.symm ⟨y, hyf⟩).val) hu), hprop⟩).val = w.val
          rw [hsub, M_H.apply_symm_apply, hy]
        · exact (hu ⟨_, rfl⟩).elim
        · exact ((cs.M_rest.symm ⟨w.val, hw⟩).prop hu').elim
        · simpa using congrArg Subtype.val (cs.M_rest.apply_symm_apply ⟨w.val, hw⟩) }
  have hM_G_adj : ∀ u, G.adj u.val (M_G u).val := by
    intro u
    dsimp only [M_G, Equiv.coe_fn_mk]
    by_cases hu : u.val ∈ Set.range cs.ιU
    · simp only [dif_pos hu]
      set x := Classical.choose (hpreU u.val hu)
      have hx : cs.ιU x = u.val := (Classical.choose_spec (hpreU u.val hu)).1
      have hxf : x ∉ Set.range fU := fun ⟨i, hi⟩ ↦ u.prop ⟨i, by simpa [gU, hi] using hx⟩
      have hadj := cs.map_adj x (M_H ⟨x, hxf⟩).val (hM_H ⟨x, hxf⟩)
      rw [hx] at hadj
      exact hadj
    · simp only [dif_neg hu]
      exact cs.M_rest_adj ⟨u.val, hu⟩
  have hconfG : IsConformalCycle G gU gW :=
    ⟨fun i ↦ cs.map_adj _ _ (h1 i), fun i ↦ cs.map_adj _ _ (h2 i), ⟨⟨M_G, hM_G_adj⟩⟩⟩
  simpa [bipCycleSignSum, gU, gW] using hσ k hk gU gW hconfG

/-- Atomic edge bisubdivision of an edge (u₀, w₀) of H: replaces the edge (u₀, w₀) with a
path of length 3: some u₀ — none — none — some w₀. -/
def edgeBisubdivide {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (u₀ : U) (w₀ : W) : BipGraph (Option U) (Option W) where
  adj u w :=
    match u, w with
    | some x, some y => H.adj x y ∧ ¬ (x = u₀ ∧ y = w₀)
    | some x, none => x = u₀
    | none, none => True
    | none, some y => y = w₀
  decAdj u w := by
    cases u <;> cases w <;> dsimp only <;> infer_instance

/-- Digraph helper: if D_G on Option U is obtained from D_H on U by subdividing a single
distinguished arc-set { (u, v) | P u v } through none (every cycle in D_H uses at most one
arc satisfying P), then HasPfaffianSigning D_G → HasPfaffianSigning D_H. -/
private lemma hasPfaffianSigning_of_option_subdivide {U : Type*} [DecidableEq U]
    {D_H : U → U → Prop} {D_G : Option U → Option U → Prop}
    (P : U → U → Prop) [DecidableRel P]
    (hsub : ∀ u v, D_H u v → P u v → D_G (some u) none ∧ D_G none (some v))
    (hkeep : ∀ u v, D_H u v → ¬ P u v → D_G (some u) (some v))
    (huniq : ∀ {k : ℕ} (hk : 2 ≤ k) (f : Fin k ↪ U) (i j : Fin k),
      P (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) →
      P (f j) (f ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) → i = j)
    (hpf : HasPfaffianSigning D_G) : HasPfaffianSigning D_H := by
  rcases hpf with ⟨s, hs⟩
  let sH : U → U → Bool := fun u v ↦
    if P u v then !(xor (s (some u) none) (s none (some v))) else s (some u) (some v)
  refine ⟨sH, fun k hk f hf ↦ ?_⟩
  by_cases hex : ∃ i : Fin k, P (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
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
    -- Insert none at index 1 in Fin (k + 1):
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
            have h1ne0 : j.val + 1 ≠ 0 := by omega
            have h1ne1 : j.val + 1 ≠ 1 := by omega
            have hmv0 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 0 := by dsimp only; omega
            have hmv1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)).val ≠ 1 := by dsimp only; omega
            simp only [hg_app, dif_neg hmv0, dif_neg hmv1]
            congr 2; ext; dsimp only; omega
        rw [hgj, hgnext]
    have hsH0 : (if sH (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) then 1 else 0) % 2 =
        ((if s (some (r ⟨0, by omega⟩)) none then 1 else 0) +
         (if s none (some (r ⟨1, by omega⟩)) then 1 else 0) + 1) % 2 := by
      simp only [sH, if_pos hrP0]
      cases s (some (r ⟨0, by omega⟩)) none <;> cases s none (some (r ⟨1, by omega⟩)) <;> rfl
    rw [hsum_r]
    rw [hsum_g] at hGcyc
    omega
  · push_neg at hex
    let g : Fin k ↪ Option U := f.trans ⟨Option.some, Option.some_injective U⟩
    have hgD : ∀ i : Fin k, D_G (g i) (g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :=
      fun i ↦ hkeep _ _ (hf i) (hex i)
    have hGcyc := hs k hk g hgD
    have hsum_eq : cycleSignSum sH (by omega) f = cycleSignSum s (by omega) g := by
      dsimp only [cycleSignSum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp [sH, g, hex i]
    rw [hsum_eq, hGcyc]

/-- Pfaffian signings are inherited under reversing an atomic edge bisubdivision. -/
theorem hasBipartitePfaffianSigning_of_edgeBisubdivide {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (u₀ : U) (w₀ : W) (_hadj0 : H.adj u₀ w₀)
    (hpf : HasBipartitePfaffianSigning (edgeBisubdivide H u₀ w₀)) :
    HasBipartitePfaffianSigning H := by
  by_cases hM : H.HasPerfectMatching
  · rcases hM with ⟨M_H, hM_H⟩
    rw [hasBipartitePfaffianSigning_iff_hasPfaffianSigning H M_H hM_H]
    let G := edgeBisubdivide H u₀ w₀
    by_cases hmatch : M_H u₀ = w₀
    · let M_G : Option U ≃ Option W :=
        { toFun := fun u ↦
            match u with
            | none => some w₀
            | some x => if x = u₀ then none else some (M_H x)
          invFun := fun w ↦
            match w with
            | none => some u₀
            | some y => if y = w₀ then none else some (M_H.symm y)
          left_inv := fun u ↦ by
            cases u with
            | none => simp
            | some x =>
              dsimp only
              by_cases hx : x = u₀
              · subst hx; simp
              · have hne : M_H x ≠ w₀ := fun h ↦ hx (M_H.injective (h.trans hmatch.symm))
                simp [hx, hne]
          right_inv := fun w ↦ by
            cases w with
            | none => simp
            | some y =>
              dsimp only
              by_cases hy : y = w₀
              · subst hy; simp
              · have hne : M_H.symm y ≠ u₀ := fun h ↦ hy (by rw [← hmatch, ← h, M_H.apply_symm_apply])
                simp [hy, hne] }
      have hM_G : ∀ u, G.adj u (M_G u) := by
        intro u
        cases u with
        | none => simp [G, edgeBisubdivide, M_G]
        | some x =>
          dsimp only [M_G]
          by_cases hx : x = u₀
          · rw [hx]; simp [G, edgeBisubdivide]
          · dsimp only [M_G, Equiv.coe_fn_mk]
            rw [if_neg hx]
            exact ⟨hM_H x, fun ⟨h, _⟩ ↦ hx h⟩
      have hpfG := hasPfaffianSigning_of_hasBipartitePfaffianSigning hpf M_G hM_G
      refine hasPfaffianSigning_of_option_subdivide (fun u _ ↦ u = u₀) ?_ ?_ ?_ hpfG
      · intro u v hD hP
        subst u
        refine ⟨⟨Option.some_ne_none u₀, ?_⟩, ⟨(Option.some_ne_none v).symm, ?_⟩⟩
        · change G.adj none (M_G (some u₀)); simp [M_G, G, edgeBisubdivide]
        · change G.adj (some v) (M_G none)
          simp only [M_G, Equiv.coe_fn_mk, G, edgeBisubdivide]
          exact ⟨hmatch ▸ hD.2, fun ⟨hv, _⟩ ↦ hD.1 hv.symm⟩
      · intro u v hD hP
        refine ⟨fun h ↦ hD.1 (Option.some.inj h), ?_⟩
        change G.adj (some v) (M_G (some u))
        simp only [M_G, Equiv.coe_fn_mk, if_neg hP, G, edgeBisubdivide]
        exact ⟨hD.2, fun ⟨_, hw⟩ ↦ hP (M_H.injective (hw.trans hmatch.symm))⟩
      · intro k hk f i j hi hj
        exact f.injective (hi.trans hj.symm)
    · let M_G : Option U ≃ Option W := Equiv.optionCongr M_H
      have hM_G : ∀ u, G.adj u (M_G u) := by
        intro u
        cases u with
        | none => simp [G, edgeBisubdivide, M_G]
        | some x =>
          refine ⟨hM_H x, ?_⟩
          rintro ⟨rfl, hw⟩
          exact hmatch hw
      have hpfG := hasPfaffianSigning_of_hasBipartitePfaffianSigning hpf M_G hM_G
      refine hasPfaffianSigning_of_option_subdivide (fun u v ↦ u = M_H.symm w₀ ∧ v = u₀) ?_ ?_ ?_ hpfG
      · rintro u v hD ⟨rfl, hv⟩
        subst v
        refine ⟨⟨Option.some_ne_none _, ?_⟩, ⟨(Option.some_ne_none _).symm, ?_⟩⟩
        · change G.adj none (some (M_H (M_H.symm w₀))); simp [G, edgeBisubdivide]
        · change G.adj (some u₀) none; simp [G, edgeBisubdivide]
      · intro u v hD hP
        refine ⟨fun h ↦ hD.1 (Option.some.inj h), ?_⟩
        change G.adj (some v) (some (M_H u))
        refine ⟨hD.2, fun ⟨hv, hw⟩ ↦ hP ⟨M_H.injective (by simpa using hw), hv⟩⟩
      · intro k hk f i j hi hj
        exact f.injective (hi.1.trans hj.1.symm)
  · exact ⟨fun _ _ ↦ false, fun k hk fU fW hconf ↦ (hM (hasPerfectMatching_of_conformalCycle hconf)).elim⟩


/-! ### 3b. Bicontraction of a degree-2 vertex (moved verbatim from D3 so that D1's
matching-minor relation can include bicontractions) -/

/-- w₀ ∈ W has degree 2 in G with distinct neighbors u₁ ≠ u₂ in U. -/
def HasDegTwoW {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (w₀ : W) (u₁ u₂ : U) : Prop :=
  u₁ ≠ u₂ ∧ ∀ u : U, G.adj u w₀ ↔ u = u₁ ∨ u = u₂

/-- u₀ ∈ U has degree 2 in G with distinct neighbors w₁ ≠ w₂ in W. -/
def HasDegTwoU {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₁ w₂ : W) : Prop :=
  w₁ ≠ w₂ ∧ ∀ w : W, G.adj u₀ w ↔ w = w₁ ∨ w = w₂

/-- Bicontraction at a vertex w₀ ∈ W with neighbors u₁, u₂ ∈ U:
deletes w₀ and identifies u₁ and u₂ into the single vertex u₁ on {u // u ≠ u₂} × {w // w ≠ w₀}. -/
def bicontractW {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (w₀ : W) (u₁ u₂ : U) :
    BipGraph {u : U // u ≠ u₂} {w : W // w ≠ w₀} where
  adj u w := if u.val = u₁ then G.adj u₁ w.val ∨ G.adj u₂ w.val else G.adj u.val w.val
  decAdj u w := by letI := G.decAdj; infer_instance

/-- Dual bicontraction at a vertex u₀ ∈ U with neighbors w₁, w₂ ∈ W:
deletes u₀ and identifies w₁ and w₂ into w₁ on {u // u ≠ u₀} × {w // w ≠ w₂}. -/
def bicontractU {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₁ w₂ : W) :
    BipGraph {u : U // u ≠ u₀} {w : W // w ≠ w₂} :=
  (bicontractW G.dual u₀ w₁ w₂).dual


/-- **Pfaffian inheritance under bicontraction at w₀ ∈ W:**
If G has a bipartite Pfaffian signing and w₀ is adjacent to distinct u₁ ≠ u₂, then
bicontractW G w₀ u₁ u₂ also admits a bipartite Pfaffian signing. -/
private theorem hasBipartitePfaffianSigning_of_bicontractW {U W : Type*} [Fintype U] [Fintype W]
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
      refine hasPfaffianSigning_of_option_subdivide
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
      (hM (hasPerfectMatching_of_conformalCycle hconf)).elim⟩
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
          left_inv := fun i ↦ by
            ext; dsimp only
            have h : ((i.val + 1) % k + (k - 1)) % k = (i.val + k) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun i ↦ by
            ext; dsimp only
            have h : ((i.val + (k - 1)) % k + 1) % k = (i.val + k) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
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

/-- Duality preserves HasBipartitePfaffianSigning (private D1 copy of D3's
hasBipartitePfaffianSigning_dual). -/
private theorem hasBipartitePfaffianSigning_dual_d1 {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} :
    HasBipartitePfaffianSigning G ↔ HasBipartitePfaffianSigning G.dual :=
  ⟨hasBipartitePfaffianSigning_dual_mp, hasBipartitePfaffianSigning_dual_mp⟩

/-- Dual Pfaffian inheritance under bicontraction at u₀ ∈ U. -/
private theorem hasBipartitePfaffianSigning_of_bicontractU_d1 {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {u₀ : U} {w₁ w₂ : W}
    (hne : w₁ ≠ w₂) (h1 : G.adj u₀ w₁) (h2 : G.adj u₀ w₂)
    (hpf : HasBipartitePfaffianSigning G) :
    HasBipartitePfaffianSigning (bicontractU G u₀ w₁ w₂) := by
  rw [bicontractU, ← hasBipartitePfaffianSigning_dual_d1]
  exact hasBipartitePfaffianSigning_of_bicontractW hne h1 h2
    (hasBipartitePfaffianSigning_dual_d1.mp hpf)

/-- Matching-minor relation on bipartite graphs (in Type): generated by isomorphism,
conformal subgraphs, atomic edge bisubdivisions, bicontractions of degree-2 vertices, and transitivity. -/
inductive HasMatchingMinor :
    ∀ {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂],
      BipGraph U₁ W₁ → BipGraph U₂ W₂ → Prop
  | iso {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂} :
      BipGraph.Iso H G → HasMatchingMinor H G
  | conformal {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂} :
      ConformalSubgraph H G → HasMatchingMinor H G
  | bisubdivide {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (H : BipGraph U W) (u₀ : U) (w₀ : W) (hadj : H.adj u₀ w₀) :
      HasMatchingMinor H (edgeBisubdivide H u₀ w₀)
  | bicontractW {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W) (w₀ : W) (u₁ u₂ : U) (hdeg : HasDegTwoW G w₀ u₁ u₂) :
      HasMatchingMinor (_root_.MathLean.Erdos151.D1.bicontractW G w₀ u₁ u₂) G
  | bicontractU {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W) (u₀ : U) (w₁ w₂ : W) (hdeg : HasDegTwoU G u₀ w₁ w₂) :
      HasMatchingMinor (_root_.MathLean.Erdos151.D1.bicontractU G u₀ w₁ w₂) G
  | trans {U₁ W₁ U₂ W₂ U₃ W₃ : Type}
      [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
      {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂} {G : BipGraph U₃ W₃} :
      HasMatchingMinor H K → HasMatchingMinor K G → HasMatchingMinor H G

/-- **Pfaffian monotonicity under matching minors:**
if H is a matching minor of G and G admits a bipartite Pfaffian signing, then so does H. -/
theorem hasBipartitePfaffianSigning_of_matchingMinor
    {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hm : HasMatchingMinor H G) (hpf : HasBipartitePfaffianSigning G) :
    HasBipartitePfaffianSigning H := by
  induction hm with
  | iso e =>
    exact hasBipartitePfaffianSigning_of_conformalSubgraph
      { ιU := e.eU.toEmbedding
        ιW := e.eW.toEmbedding
        map_adj := fun u w h ↦ (e.map_adj u w).mpr h
        M_rest :=
          { toFun := fun u ↦ (u.prop ⟨e.eU.symm u.val, by simp⟩).elim
            invFun := fun w ↦ (w.prop ⟨e.eW.symm w.val, by simp⟩).elim
            left_inv := fun u ↦ (u.prop ⟨e.eU.symm u.val, by simp⟩).elim
            right_inv := fun w ↦ (w.prop ⟨e.eW.symm w.val, by simp⟩).elim }
        M_rest_adj := fun u ↦ (u.prop ⟨e.eU.symm u.val, by simp⟩).elim } hpf
  | conformal cs =>
    exact hasBipartitePfaffianSigning_of_conformalSubgraph cs hpf
  | bisubdivide H u₀ w₀ hadj =>
    exact hasBipartitePfaffianSigning_of_edgeBisubdivide H u₀ w₀ hadj hpf
  | bicontractW G w₀ u₁ u₂ hdeg =>
    exact hasBipartitePfaffianSigning_of_bicontractW hdeg.1
      ((hdeg.2 u₁).mpr (Or.inl rfl)) ((hdeg.2 u₂).mpr (Or.inr rfl)) hpf
  | bicontractU G u₀ w₁ w₂ hdeg =>
    exact hasBipartitePfaffianSigning_of_bicontractU_d1 hdeg.1
      ((hdeg.2 w₁).mpr (Or.inl rfl)) ((hdeg.2 w₂).mpr (Or.inr rfl)) hpf
  | trans _ _ ih₁ ih₂ =>
    exact ih₁ (ih₂ hpf)

/-- **Little's K₃,₃ obstruction for general bipartite graphs:**
no bipartite graph containing K₃,₃ as a matching minor admits a bipartite Pfaffian signing. -/
theorem not_pfaffian_of_k33_minor {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hm : HasMatchingMinor K33.toBipGraph G) :
    ¬ HasBipartitePfaffianSigning G := by
  intro hpf
  have hK33 := hasBipartitePfaffianSigning_of_matchingMinor hm hpf
  have hdig := hasPfaffianSigning_of_hasBipartitePfaffianSigning hK33 (Equiv.refl (Fin 3))
    (fun _ ↦ trivial)
  exact not_hasPfaffianSigning_K33 (Equiv.refl (Fin 3)) hdig

/-- **Little's K₃,₃ obstruction for cubic bipartite graphs:**
no CubicBip B with a Pfaffian contracted digraph contains K₃,₃ as a matching minor. -/
theorem not_cubicBip_pfaffian_of_k33_minor {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {B : CubicBip U W}
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    (hm : HasMatchingMinor K33.toBipGraph B.toBipGraph) :
    ¬ HasPfaffianSigning (B.digraph M) := by
  intro hpf
  have hbip := (hasBipartitePfaffianSigning_iff_hasPfaffianSigning B.toBipGraph M hM).mpr hpf
  exact not_pfaffian_of_k33_minor hm hbip

end MathLean.Erdos151.D1
