module

public import MathLean.Erdos151.C2_KruskalKatona
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Fase C, Bloque C3a: perfect matching and strong connectivity of the contracted digraph

For a 3-uniform, 3-regular hypergraph `H` with `|H| = |U|` (`U = hypergraphSupport H`), Hall's
theorem gives a bijection `M : U ≃ H` with `u ∈ M u`. The contracted digraph has an arc
`u → v` iff `v ≠ u` and `v ∈ M u`; it is 2-regular in both directions. If `H` is minimally
non-2-colorable, the contracted digraph is strongly connected.
-/

@[expose] public section

namespace MathLean.Erdos151.C3

open Finset MathLean.Erdos151.C1

variable {α : Type*} [DecidableEq α]

/-! ### Perfect matching via Hall -/

/-- **Hall.** A 3-uniform, 3-regular hypergraph with as many edges as vertices admits a bijection
between vertices and edges such that each vertex lies in its matched edge. -/
theorem exists_perfect_matching_of_three_regular {H : Finset (Finset α)}
    (h3 : ∀ e ∈ H, e.card = 3)
    (hreg : ∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = 3)
    (hcard : H.card = (hypergraphSupport H).card) :
    ∃ M : hypergraphSupport H ≃ H, ∀ u : hypergraphSupport H, (u : α) ∈ (M u : Finset α) := by
  classical
  let U := hypergraphSupport H
  let t : U → Finset H := fun u ↦ Finset.univ.filter (fun e ↦ (u : α) ∈ (e : Finset α))
  have ht_card : ∀ u : U, (t u).card = 3 := by
    intro u
    have h := hreg u u.2
    rw [← h]
    refine Finset.card_bij (fun e _ ↦ (e : Finset α)) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      exact ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2⟩, rfl⟩
  have hall : ∀ A : Finset U, A.card ≤ (A.biUnion t).card := by
    intro A
    -- double counting incidences (u, e) with u ∈ A, e ∈ t u
    have hlow : 3 * A.card ≤ ∑ e ∈ A.biUnion t, ((A.filter (fun u ↦ e ∈ t u)).card) := by
      have : ∑ u ∈ A, (t u).card = ∑ e ∈ A.biUnion t, (A.filter (fun u ↦ e ∈ t u)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u hu ↦ ?_)
        rw [← Finset.card_filter]
        congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨Finset.mem_biUnion.mpr ⟨u, hu, h⟩, h⟩, fun h ↦ h.2⟩
      rw [← this, Finset.sum_congr rfl (fun u _ ↦ ht_card u), Finset.sum_const, smul_eq_mul,
        mul_comm]
    have hhigh : ∑ e ∈ A.biUnion t, ((A.filter (fun u ↦ e ∈ t u)).card) ≤
        3 * (A.biUnion t).card := by
      calc ∑ e ∈ A.biUnion t, ((A.filter (fun u ↦ e ∈ t u)).card)
          ≤ ∑ _e ∈ A.biUnion t, 3 := by
            refine Finset.sum_le_sum (fun e _ ↦ ?_)
            -- u ↦ (u : α) injects the set into e, which has 3 elements
            have hinj : (A.filter (fun u ↦ e ∈ t u)).card ≤ (e : Finset α).card := by
              refine Finset.card_le_card_of_injOn (fun u : U ↦ (u : α)) ?_ ?_
              · intro u hu
                have hu' : e ∈ t u := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
                exact (Finset.mem_filter.mp hu').2
              · intro u _ v _ h; exact Subtype.ext h
            rw [h3 e e.2] at hinj
            exact hinj
        _ = 3 * (A.biUnion t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall with ⟨f, hf, hmem⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by
      rw [Fintype.card_coe, Fintype.card_coe, hcard]⟩
  refine ⟨Equiv.ofBijective f hbij, fun u ↦ ?_⟩
  exact (Finset.mem_filter.mp (hmem u)).2

/-! ### The contracted digraph -/

/-- Arc `u → v` of the contracted digraph: `v ≠ u` and `v` lies in the edge matched to `u`. -/
def contractedDigraph {H : Finset (Finset α)} (M : hypergraphSupport H ≃ H)
    (u v : hypergraphSupport H) : Prop := u ≠ v ∧ (v : α) ∈ (M u : Finset α)

instance {H : Finset (Finset α)} (M : hypergraphSupport H ≃ H) :
    DecidableRel (contractedDigraph M) := fun u v ↦ by
  unfold contractedDigraph; infer_instance

/-- Every matched edge consists of support vertices. -/
lemma matched_subset_support {H : Finset (Finset α)} (M : hypergraphSupport H ≃ H)
    (u : hypergraphSupport H) : (M u : Finset α) ⊆ hypergraphSupport H :=
  edge_subset_support (M u).2

lemma card_outNeighbors_eq_two {H : Finset (Finset α)}
    (h3 : ∀ e ∈ H, e.card = 3) (M : hypergraphSupport H ≃ H)
    (hM : ∀ u : hypergraphSupport H, (u : α) ∈ (M u : Finset α)) (u : hypergraphSupport H) :
    (Finset.univ.filter (fun v ↦ contractedDigraph M u v)).card = 2 := by
  classical
  -- out-neighbours ↔ elements of M u other than u
  have hbij : (Finset.univ.filter (fun v ↦ contractedDigraph M u v)).card =
      ((M u : Finset α).erase (u : α)).card := by
    refine Finset.card_bij (fun v _ ↦ (v : α)) ?_ ?_ ?_
    · intro v hv
      have := (Finset.mem_filter.mp hv).2
      exact Finset.mem_erase.mpr ⟨fun h ↦ this.1 (Subtype.ext h.symm), this.2⟩
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro x hx
      have hx' := Finset.mem_erase.mp hx
      have hxU : x ∈ hypergraphSupport H := matched_subset_support M u hx'.2
      refine ⟨⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hx'.2⟩, rfl⟩
      exact fun h ↦ hx'.1 (congrArg Subtype.val h).symm
  rw [hbij, Finset.card_erase_of_mem (hM u), h3 _ (M u).2]

lemma card_inNeighbors_eq_two {H : Finset (Finset α)}
    (hreg : ∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = 3)
    (M : hypergraphSupport H ≃ H)
    (hM : ∀ u : hypergraphSupport H, (u : α) ∈ (M u : Finset α)) (v : hypergraphSupport H) :
    (Finset.univ.filter (fun u ↦ contractedDigraph M u v)).card = 2 := by
  classical
  -- in-neighbours ↔ edges of H containing v, other than M v
  have hbij : (Finset.univ.filter (fun u ↦ contractedDigraph M u v)).card =
      ((H.filter (fun e ↦ (v : α) ∈ e)).erase (M v : Finset α)).card := by
    refine Finset.card_bij (fun u _ ↦ (M u : Finset α)) ?_ ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨(M u).2, hu'.2⟩⟩
      intro h
      exact hu'.1 (M.injective (Subtype.ext h))
    · intro u₁ _ u₂ _ h; exact M.injective (Subtype.ext h)
    · intro e he
      have he' := Finset.mem_erase.mp he
      have heH : e ∈ H := (Finset.mem_filter.mp he'.2).1
      refine ⟨M.symm ⟨e, heH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro h
        apply he'.1
        have := congrArg (fun w ↦ (M w : Finset α)) h
        simpa using this
      · simpa using (Finset.mem_filter.mp he'.2).2
      · simp
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨(M v).2, hM v⟩), hreg v v.2]

/-! ### Reachability and strong connectivity -/

def DigraphReach {β : Type*} (D : β → β → Prop) : β → β → Prop := Relation.ReflTransGen D

def DigraphStronglyConnected {β : Type*} (D : β → β → Prop) : Prop := ∀ u v, DigraphReach D u v

/-- Arc count: the arcs leaving a vertex set. -/
lemma sum_out_eq {H : Finset (Finset α)} (M : hypergraphSupport H ≃ H)
    (A : Finset (hypergraphSupport H)) :
    ∑ u ∈ A, (Finset.univ.filter (fun v ↦ contractedDigraph M u v)).card =
      ((A ×ˢ (Finset.univ : Finset (hypergraphSupport H))).filter
        (fun p ↦ contractedDigraph M p.1 p.2)).card := by
  classical
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun u _ ↦ ?_)
  rw [Finset.card_filter]

lemma sum_in_eq {H : Finset (Finset α)} (M : hypergraphSupport H ≃ H)
    (A : Finset (hypergraphSupport H)) :
    ∑ v ∈ A, (Finset.univ.filter (fun u ↦ contractedDigraph M u v)).card =
      (((Finset.univ : Finset (hypergraphSupport H)) ×ˢ A).filter
        (fun p ↦ contractedDigraph M p.1 p.2)).card := by
  classical
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  rw [Finset.card_filter]

/-- **Strong connectivity.** If `H` is minimally non-2-colorable, 3-uniform and 3-regular, the
contracted digraph of any perfect matching is strongly connected. -/
theorem strongly_connected_of_min_non_two_colorable {H : Finset (Finset α)}
    (hmin : HypergraphMinNonTwoColorable H)
    (h3 : ∀ e ∈ H, e.card = 3)
    (hreg : ∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = 3)
    (M : hypergraphSupport H ≃ H)
    (hM : ∀ u : hypergraphSupport H, (u : α) ∈ (M u : Finset α)) :
    DigraphStronglyConnected (contractedDigraph M) := by
  classical
  let U := hypergraphSupport H
  intro u₀ v₀
  let A : Finset U := Finset.univ.filter (fun v ↦ DigraphReach (contractedDigraph M) u₀ v)
  have hu₀A : u₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  -- no arc leaves A
  have hclosed : ∀ x ∈ A, ∀ y, contractedDigraph M x y → y ∈ A := by
    intro x hx y hxy
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.tail hxy⟩
  by_cases hA : A = Finset.univ
  · have : v₀ ∈ A := by rw [hA]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp this).2
  exfalso
  let Ac : Finset U := Finset.univ \ A
  have hAc_ne : Ac.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    apply hA
    exact Finset.eq_univ_iff_forall.mpr (fun x ↦ by
      by_contra hx
      have : x ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      rw [h] at this
      exact Finset.notMem_empty _ this)
  -- counting arcs
  let outA := ((A ×ˢ (Finset.univ : Finset U)).filter (fun p ↦ contractedDigraph M p.1 p.2))
  let inA := (((Finset.univ : Finset U) ×ˢ A).filter (fun p ↦ contractedDigraph M p.1 p.2))
  have hout_sub : outA ⊆ inA := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp', hd⟩
    rcases Finset.mem_product.mp hp' with ⟨h1, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hclosed _ h1 _ hd⟩, hd⟩
  have hsum_out : outA.card = 2 * A.card := by
    rw [← sum_out_eq M A, Finset.sum_congr rfl (fun u _ ↦ card_outNeighbors_eq_two h3 M hM u),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_in : inA.card = 2 * A.card := by
    rw [← sum_in_eq M A, Finset.sum_congr rfl (fun v _ ↦ card_inNeighbors_eq_two hreg M hM v),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have heq : outA = inA := Finset.eq_of_subset_of_card_le hout_sub (by omega)
  -- hence no arc enters A either
  have hclosed_in : ∀ y ∈ A, ∀ x, contractedDigraph M x y → x ∈ A := by
    intro y hy x hxy
    have : (x, y) ∈ inA := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩, hxy⟩
    rw [← heq] at this
    exact (Finset.mem_product.mp (Finset.mem_filter.mp this).1).1
  -- split H along A
  let H₁ : Finset (Finset α) := A.image (fun u ↦ (M u : Finset α))
  let H₂ : Finset (Finset α) := Ac.image (fun u ↦ (M u : Finset α))
  have himg_card : ∀ B : Finset U, (B.image (fun u ↦ (M u : Finset α))).card = B.card := by
    intro B
    exact Finset.card_image_of_injective _ (fun x y h ↦ M.injective (Subtype.ext h))
  have hdisj12 : Disjoint H₁ H₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨y, hy, hxy⟩
    have : x = y := M.injective (Subtype.ext hxy.symm)
    subst this
    exact (Finset.mem_sdiff.mp hy).2 hx
  have hunion : H₁ ∪ H₂ = H := by
    apply Finset.Subset.antisymm
    · intro e he
      rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨u, _, rfl⟩ <;>
        exact (M u).2
    · intro e he
      let u := M.symm ⟨e, he⟩
      have hu : (M u : Finset α) = e := by simp [u]
      by_cases huA : u ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huA, hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huA⟩, hu⟩)
  have hH₁_proper : H₁ ⊂ H := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩; exact (M u).2
    · intro heq
      rcases hAc_ne with ⟨y, hy⟩
      have hmem : (M y : Finset α) ∈ H₂ := Finset.mem_image.mpr ⟨y, hy, rfl⟩
      have hin : (M y : Finset α) ∈ H₁ := by rw [heq]; exact (M y).2
      exact Finset.disjoint_left.mp hdisj12 hin hmem
  have hH₂_proper : H₂ ⊂ H := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩; exact (M u).2
    · intro heq
      have hin : (M u₀ : Finset α) ∈ H₂ := by rw [heq]; exact (M u₀).2
      exact Finset.disjoint_left.mp hdisj12 (Finset.mem_image.mpr ⟨u₀, hu₀A, rfl⟩) hin
  -- supports are disjoint
  have hsupp₁ : hypergraphSupport H₁ ⊆ A.image (fun u : U ↦ (u : α)) := by
    intro x hx
    rcases mem_hypergraphSupport.mp hx with ⟨e, he, hxe⟩
    rcases Finset.mem_image.mp he with ⟨u, huA, rfl⟩
    have hxU : x ∈ U := matched_subset_support M u hxe
    by_cases hxu : (⟨x, hxU⟩ : U) = u
    · exact Finset.mem_image.mpr ⟨u, huA, (congrArg Subtype.val hxu).symm⟩
    · -- arc u → x, so x ∈ A
      have harc : contractedDigraph M u ⟨x, hxU⟩ := ⟨fun h ↦ hxu h.symm, hxe⟩
      exact Finset.mem_image.mpr ⟨⟨x, hxU⟩, hclosed u huA _ harc, rfl⟩
  have hsupp₂ : hypergraphSupport H₂ ⊆ Ac.image (fun u : U ↦ (u : α)) := by
    intro x hx
    rcases mem_hypergraphSupport.mp hx with ⟨e, he, hxe⟩
    rcases Finset.mem_image.mp he with ⟨u, huAc, rfl⟩
    have hxU : x ∈ U := matched_subset_support M u hxe
    by_cases hxu : (⟨x, hxU⟩ : U) = u
    · exact Finset.mem_image.mpr ⟨u, huAc, (congrArg Subtype.val hxu).symm⟩
    · have harc : contractedDigraph M u ⟨x, hxU⟩ := ⟨fun h ↦ hxu h.symm, hxe⟩
      -- x cannot be in A, else u ∈ A
      have hxA : (⟨x, hxU⟩ : U) ∉ A := by
        intro hxA
        exact (Finset.mem_sdiff.mp huAc).2 (hclosed_in _ hxA u harc)
      exact Finset.mem_image.mpr ⟨⟨x, hxU⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩, rfl⟩
  have hsupp_disj : Disjoint (hypergraphSupport H₁) (hypergraphSupport H₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp (hsupp₁ hx1) with ⟨a, haA, rfl⟩
    rcases Finset.mem_image.mp (hsupp₂ hx2) with ⟨b, hbAc, hab⟩
    have : a = b := Subtype.ext hab.symm
    subst this
    exact (Finset.mem_sdiff.mp hbAc).2 haA
  rcases hmin.proper_subset hH₁_proper with ⟨c₁, hc₁⟩
  rcases hmin.proper_subset hH₂_proper with ⟨c₂, hc₂⟩
  apply hmin.1
  refine ⟨fun x ↦ if x ∈ hypergraphSupport H₁ then c₁ x else c₂ x, ?_⟩
  intro e he
  rw [← hunion] at he
  rcases Finset.mem_union.mp he with he1 | he2
  · rcases hc₁ e he1 with ⟨⟨x, hx, hcx⟩, ⟨y, hy, hcy⟩⟩
    have hx1 : x ∈ hypergraphSupport H₁ := mem_hypergraphSupport.mpr ⟨e, he1, hx⟩
    have hy1 : y ∈ hypergraphSupport H₁ := mem_hypergraphSupport.mpr ⟨e, he1, hy⟩
    exact ⟨⟨x, hx, by simp [hx1, hcx]⟩, ⟨y, hy, by simp [hy1, hcy]⟩⟩
  · rcases hc₂ e he2 with ⟨⟨x, hx, hcx⟩, ⟨y, hy, hcy⟩⟩
    have hx2 : x ∈ hypergraphSupport H₂ := mem_hypergraphSupport.mpr ⟨e, he2, hx⟩
    have hy2 : y ∈ hypergraphSupport H₂ := mem_hypergraphSupport.mpr ⟨e, he2, hy⟩
    have hx1 : x ∉ hypergraphSupport H₁ := fun h ↦ Finset.disjoint_left.mp hsupp_disj h hx2
    have hy1 : y ∉ hypergraphSupport H₁ := fun h ↦ Finset.disjoint_left.mp hsupp_disj h hy2
    exact ⟨⟨x, hx, by simp [hx1, hcx]⟩, ⟨y, hy, by simp [hy1, hcy]⟩⟩

end MathLean.Erdos151.C3
