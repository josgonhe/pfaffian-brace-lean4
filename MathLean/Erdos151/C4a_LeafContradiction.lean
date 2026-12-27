module

public import MathLean.Erdos151.C3b_NoEvenCycle

/-!
# Fase C, Bloque C4a: Punctured Heawood / Fano leaf contradiction

Rules out both orientations of a punctured Heawood (punctured Fano) leaf inside
`triangleHypergraph G`:
1. **Orientation 1** (one triangle deleted): `|support H₀| ≤ 7` and `5 ≤ |H₀|`, ruled out
   immediately by C2 (`no_punctured_fano_subhypergraph_in_triangleHypergraph`).
2. **Orientation 2** (one graph edge deleted): `|H₀| = 4`, `|support H₀| ≤ 6`, plus a triangle
   `t ∈ T'` containing two distinct edges `e₁, e₂ ∈ support H₀` that share no triangle of `H₀`.
   We prove that 4 triangles on at most 6 edges must be the 4 triangles of a `K₄`, so any two
   edges of `support H₀` sharing no triangle of `H₀` are vertex-disjoint and span 4 vertices,
   hence cannot both lie in any triangle `t` of `G`.

This reduces `TriangleTwoColorableLe3` (and hence the `n = 40 ∨ n = 41` frontier dichotomy of
Erdős #151) purely to proving `HasPuncturedFanoLeaf` for 3-uniform 3-regular `C₄`-free
minimally non-2-colorable hypergraphs with strongly connected no-even-dicycle contracted digraph.
-/

@[expose] public section

namespace MathLean.Erdos151.C4

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C2 MathLean.Erdos151.C3

variable {α : Type*} [DecidableEq α]

/-- A hypergraph is `C₄`-free (linear) if any two distinct hyperedges share at most one vertex. -/
def HypergraphC4Free (H : Finset (Finset α)) : Prop :=
  ∀ t₁ ∈ H, ∀ t₂ ∈ H, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1

/-- Both orientations of a punctured Heawood (punctured Fano) leaf in a 3-uniform hypergraph:
- **Orientation 1**: a subhypergraph `H₀ ⊆ H` with support `≤ 7` and `≥ 5` hyperedges.
- **Orientation 2**: a 4-edge subhypergraph `H₀ ⊆ H` with support `≤ 6` together with a
  hyperedge `t ∈ H` containing two distinct vertices of `support H₀` that share no edge of `H₀`. -/
def HasPuncturedFanoLeaf (H : Finset (Finset α)) : Prop :=
  (∃ H₀ ⊆ H, (hypergraphSupport H₀).card ≤ 7 ∧ 5 ≤ H₀.card) ∨
  (∃ H₀ ⊆ H, H₀.card = 4 ∧ (hypergraphSupport H₀).card ≤ 6 ∧
    ∃ t ∈ H, ∃ e₁ ∈ hypergraphSupport H₀, ∃ e₂ ∈ hypergraphSupport H₀,
      e₁ ≠ e₂ ∧ e₁ ∈ t ∧ e₂ ∈ t ∧ ∀ s ∈ H₀, ¬ (e₁ ∈ s ∧ e₂ ∈ s))

section TriangleHypergraph

variable {n : ℕ}

/-- Two distinct 2-element sets have union of cardinality at least 3. -/
lemma three_le_card_union_of_ne_of_card_two {e₁ e₂ : Finset (Fin n)}
    (h₁ : e₁.card = 2) (h₂ : e₂.card = 2) (hne : e₁ ≠ e₂) : 3 ≤ (e₁ ∪ e₂).card := by
  have hlt : (e₁ ∩ e₂).card < 2 := by
    by_contra hge
    push Not at hge
    have hsub1 : e₁ ∩ e₂ ⊆ e₁ := Finset.inter_subset_left
    have hsub2 : e₁ ∩ e₂ ⊆ e₂ := Finset.inter_subset_right
    have heq1 : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : e₁ ∩ e₂ = e₂ := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hne (heq1.symm.trans heq2)
  have hu := Finset.card_union_add_card_inter e₁ e₂
  omega

/-- Every subhypergraph of `triangleHypergraph G` is `C₄`-free: two distinct triangles in a
simple graph share at most one edge. -/
theorem hypergraphC4Free_of_subset_triangleHypergraph {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G) :
    HypergraphC4Free T' := by
  intro t₁ ht₁ t₂ ht₂ hne
  by_contra hgt
  push Not at hgt
  rcases Finset.one_lt_card.mp hgt with ⟨e₁, he₁, e₂, he₂, hene⟩
  have he₁' := Finset.mem_inter.mp he₁
  have he₂' := Finset.mem_inter.mp he₂
  have hc₁ : e₁.card = 2 := (mem_triangle_iff_subset hsub ht₁ e₁).mp he₁'.1 |>.2
  have hc₂ : e₂.card = 2 := (mem_triangle_iff_subset hsub ht₁ e₂).mp he₂'.1 |>.2
  have h3 : 3 ≤ (e₁ ∪ e₂).card := three_le_card_union_of_ne_of_card_two hc₁ hc₂ hene
  have hsub1 : e₁ ∪ e₂ ⊆ triVerts t₁ :=
    Finset.union_subset (edge_subset_triVerts he₁'.1) (edge_subset_triVerts he₂'.1)
  have hsub2 : e₁ ∪ e₂ ⊆ triVerts t₂ :=
    Finset.union_subset (edge_subset_triVerts he₁'.2) (edge_subset_triVerts he₂'.2)
  have hv1 : triVerts t₁ = e₁ ∪ e₂ :=
    (Finset.eq_of_subset_of_card_le hsub1 (by rw [triVerts_card hsub ht₁]; exact h3)).symm
  have hv2 : triVerts t₂ = e₁ ∪ e₂ :=
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [triVerts_card hsub ht₂]; exact h3)).symm
  exact hne (triangle_eq_of_triVerts_eq hsub ht₁ ht₂ (hv1.trans hv2.symm))

/-- If an edge `e` lies in `k` triangles of `H₀ ⊆ triangleHypergraph G`, then
`1 + 2 * k ≤ (hypergraphSupport H₀).card`. -/
lemma one_add_two_mul_deg_le_support {G : SimpleGraph (Fin n)}
    {H₀ : Finset (Finset (Finset (Fin n)))} (hsub : H₀ ⊆ triangleHypergraph G)
    {e : Finset (Fin n)} (he : e ∈ hypergraphSupport H₀) :
    1 + 2 * (H₀.filter (fun T ↦ e ∈ T)).card ≤ (hypergraphSupport H₀).card := by
  classical
  let F := H₀.filter (fun T ↦ e ∈ T)
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset (Finset (Fin n)))) (fun T ↦ T.erase e) := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint (t₁.erase e) (t₂.erase e)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have ht₁' := Finset.mem_filter.mp ht₁
    have ht₂' := Finset.mem_filter.mp ht₂
    have hx₁' := Finset.mem_erase.mp hx₁
    have hx₂' := Finset.mem_erase.mp hx₂
    have hc4 := hypergraphC4Free_of_subset_triangleHypergraph hsub t₁ ht₁'.1 t₂ ht₂'.1 hne
    have h2 : ({e, x} : Finset (Finset (Fin n))) ⊆ t₁ ∩ t₂ := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨ht₁'.2, ht₂'.2⟩
      · exact Finset.mem_inter.mpr ⟨hx₁'.2, hx₂'.2⟩
    have hcard2 : ({e, x} : Finset (Finset (Fin n))).card = 2 :=
      Finset.card_pair hx₁'.1.symm
    have := Finset.card_le_card h2
    omega
  have hbi_sub : F.biUnion (fun T ↦ T.erase e) ⊆ (hypergraphSupport H₀).erase e := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨T, hT, hxT⟩
    have hxT' := Finset.mem_erase.mp hxT
    exact Finset.mem_erase.mpr ⟨hxT'.1,
      mem_hypergraphSupport.mpr ⟨T, (Finset.mem_filter.mp hT).1, hxT'.2⟩⟩
  have hbi_card : (F.biUnion (fun T ↦ T.erase e)).card = 2 * F.card := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ T ∈ F, (T.erase e).card = 2 := by
      intro T hT
      have hT' := Finset.mem_filter.mp hT
      rw [Finset.card_erase_of_mem hT'.2, triangleHypergraph_three_uniform G T (hsub hT'.1)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle := Finset.card_le_card hbi_sub
  rw [hbi_card, Finset.card_erase_of_mem he] at hle
  have hpos : 1 ≤ (hypergraphSupport H₀).card := Finset.one_le_card.mpr ⟨e, he⟩
  change 1 + 2 * F.card ≤ (hypergraphSupport H₀).card
  omega

/-- **Orientation 2 obstruction (K₄ rigidity):** if `H₀ ⊆ triangleHypergraph G` has 4 triangles
and support size `≤ 6`, then any two distinct edges of `support H₀` that share a graph vertex
already lie in a common triangle of `H₀`. Consequently, two distinct edges of `support H₀`
sharing no triangle of `H₀` are vertex-disjoint and cannot both lie in any triangle of `G`. -/
theorem not_orientation_two_in_triangleHypergraph {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G)
    {H₀ : Finset (Finset (Finset (Fin n)))} (hH₀ : H₀ ⊆ T')
    (hcard4 : H₀.card = 4) (hsupp6 : (hypergraphSupport H₀).card ≤ 6)
    {t : Finset (Finset (Fin n))} (ht : t ∈ T')
    {e₁ e₂ : Finset (Fin n)} (he₁ : e₁ ∈ hypergraphSupport H₀) (he₂ : e₂ ∈ hypergraphSupport H₀)
    (hene : e₁ ≠ e₂) (he₁t : e₁ ∈ t) (he₂t : e₂ ∈ t) :
    ∃ s ∈ H₀, e₁ ∈ s ∧ e₂ ∈ s := by
  classical
  have hH₀sub : H₀ ⊆ triangleHypergraph G := hH₀.trans hsub
  let E := hypergraphSupport H₀
  -- Every edge in E has degree ≤ 2 in H₀ (else 1 + 2*3 = 7 > 6)
  have hdeg_le2 : ∀ e ∈ E, (H₀.filter (fun T ↦ e ∈ T)).card ≤ 2 := by
    intro e he
    have := one_add_two_mul_deg_le_support hH₀sub he
    omega
  -- Double counting forces |E| = 6 and every edge in E has degree exactly 2 in H₀
  have hsum : ∑ e ∈ E, (H₀.filter (fun T ↦ e ∈ T)).card = 12 := by
    rw [sum_degree_eq_sum_card H₀ (fun s hs ↦ edge_subset_support hs)]
    have h3 : ∀ s ∈ H₀, s.card = 3 := fun s hs ↦ triangleHypergraph_three_uniform G s (hH₀sub hs)
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, hcard4]
  have hE6 : E.card = 6 := by
    have hle : ∑ e ∈ E, (H₀.filter (fun T ↦ e ∈ T)).card ≤ ∑ _e ∈ E, 2 :=
      Finset.sum_le_sum hdeg_le2
    rw [Finset.sum_const, smul_eq_mul] at hle
    have hE_le : E.card ≤ 6 := hsupp6
    omega
  have hdeg_eq2 : ∀ e ∈ E, (H₀.filter (fun T ↦ e ∈ T)).card = 2 := by
    intro e he
    by_contra hne2
    have hlt : (H₀.filter (fun T ↦ e ∈ T)).card < 2 := by
      have := hdeg_le2 e he; omega
    have hsum_lt : ∑ x ∈ E, (H₀.filter (fun T ↦ x ∈ T)).card < ∑ _x ∈ E, 2 :=
      Finset.sum_lt_sum hdeg_le2 ⟨e, he, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, hE6] at hsum_lt
    omega
  -- Pick a first triangle s₁ = {a, b, c} ∈ H₀ and a second triangle s₂ = {a, b, d} through {a, b}
  have hneH₀ : H₀.Nonempty := Finset.card_pos.mp (by omega)
  rcases hneH₀ with ⟨s₁, hs₁⟩
  rcases exists_triangle_of_mem hH₀sub hs₁ with ⟨a, b, c, hab, hac, hbc, hs₁_eq⟩
  have habE : ({a, b} : Finset (Fin n)) ∈ E :=
    mem_hypergraphSupport.mpr ⟨s₁, hs₁, by rw [hs₁_eq]; exact mem_triangleEdges_iff.mpr (Or.inl rfl)⟩
  have hdeg_ab := hdeg_eq2 {a, b} habE
  have hs₁_in : s₁ ∈ H₀.filter (fun T ↦ ({a, b} : Finset (Fin n)) ∈ T) :=
    Finset.mem_filter.mpr ⟨hs₁, by rw [hs₁_eq]; exact mem_triangleEdges_iff.mpr (Or.inl rfl)⟩
  rcases Finset.exists_mem_ne (by omega : 1 < (H₀.filter (fun T ↦ ({a, b} : Finset (Fin n)) ∈ T)).card)
    s₁ with ⟨s₂, hs₂_f, hs₂_ne⟩
  have hs₂ : s₂ ∈ H₀ := (Finset.mem_filter.mp hs₂_f).1
  have hab_s₂ : ({a, b} : Finset (Fin n)) ∈ s₂ := (Finset.mem_filter.mp hs₂_f).2
  -- Extract the third vertex d of s₂ (distinct from a, b, c)
  have hab_sub_s₂ : ({a, b} : Finset (Fin n)) ⊆ triVerts s₂ := edge_subset_triVerts hab_s₂
  have hdiff_card : (triVerts s₂ \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hab_sub_s₂, triVerts_card hH₀sub hs₂, pair_card_two hab.ne]
  rcases Finset.card_eq_one.mp hdiff_card with ⟨d, hd_eq⟩
  have hd_mem : d ∈ triVerts s₂ \ {a, b} := by rw [hd_eq]; exact Finset.mem_singleton_self d
  have hd_s₂ : d ∈ triVerts s₂ := (Finset.mem_sdiff.mp hd_mem).1
  have hd_not : d ∉ ({a, b} : Finset (Fin n)) := (Finset.mem_sdiff.mp hd_mem).2
  have hda : d ≠ a := fun h ↦ hd_not (by simp [h])
  have hdb : d ≠ b := fun h ↦ hd_not (by simp [h])
  have hs₂_verts : triVerts s₂ = {a, b, d} := by
    have hsub_v : ({a, b, d} : Finset (Fin n)) ⊆ triVerts s₂ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hab_sub_s₂ (by simp)
      · exact hab_sub_s₂ (by simp)
      · exact hd_s₂
    have hcard_abd : ({a, b, d} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, hda.symm]),
        Finset.card_insert_of_notMem (by simp [hdb.symm]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub_v (by rw [triVerts_card hH₀sub hs₂]; omega)).symm
  have hdc : d ≠ c := by
    intro h
    apply hs₂_ne
    apply triangle_eq_of_triVerts_eq hH₀sub hs₂ hs₁
    rw [hs₂_verts, hs₁_eq, triVerts_triangleEdges, h]
  -- Now s₁ and s₂ already give 5 distinct edges in E: {a,b}, {a,c}, {b,c}, {a,d}, {b,d}
  have hac_s₁ : ({a, c} : Finset (Fin n)) ∈ s₁ := by
    rw [hs₁_eq]; exact mem_triangleEdges_iff.mpr (Or.inr (Or.inl rfl))
  have hbc_s₁ : ({b, c} : Finset (Fin n)) ∈ s₁ := by
    rw [hs₁_eq]; exact mem_triangleEdges_iff.mpr (Or.inr (Or.inr rfl))
  have had_s₂ : ({a, d} : Finset (Fin n)) ∈ s₂ :=
    (mem_triangle_iff_subset hH₀sub hs₂ {a, d}).mpr
      ⟨by rw [hs₂_verts]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp only [true_or, or_true],
       pair_card_two hda.symm⟩
  have hbd_s₂ : ({b, d} : Finset (Fin n)) ∈ s₂ :=
    (mem_triangle_iff_subset hH₀sub hs₂ {b, d}).mpr
      ⟨by rw [hs₂_verts]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp only [true_or, or_true],
       pair_card_two hdb.symm⟩
  let E5 : Finset (Finset (Fin n)) := {{a, b}, {a, c}, {b, c}, {a, d}, {b, d}}
  have hE5_sub : E5 ⊆ E := by
    intro x hx
    simp only [E5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact habE
    · exact mem_hypergraphSupport.mpr ⟨s₁, hs₁, hac_s₁⟩
    · exact mem_hypergraphSupport.mpr ⟨s₁, hs₁, hbc_s₁⟩
    · exact mem_hypergraphSupport.mpr ⟨s₂, hs₂, had_s₂⟩
    · exact mem_hypergraphSupport.mpr ⟨s₂, hs₂, hbd_s₂⟩
  have hE5_card : E5.card = 5 := by
    have hab_ac : ({a, b} : Finset (Fin n)) ≠ {a, c} := fun h ↦ by
      have : b ∈ ({a, c} : Finset (Fin n)) := h ▸ by simp
      simp [hab.ne.symm, hbc.ne] at this
    have hab_bc : ({a, b} : Finset (Fin n)) ≠ {b, c} := fun h ↦ by
      have : a ∈ ({b, c} : Finset (Fin n)) := h ▸ by simp
      simp [hab.ne, hac.ne] at this
    have hab_ad : ({a, b} : Finset (Fin n)) ≠ {a, d} := fun h ↦ by
      have : b ∈ ({a, d} : Finset (Fin n)) := h ▸ by simp
      simp [hab.ne.symm, hdb.symm] at this
    have hab_bd : ({a, b} : Finset (Fin n)) ≠ {b, d} := fun h ↦ by
      have : a ∈ ({b, d} : Finset (Fin n)) := h ▸ by simp
      simp [hab.ne, hda.symm] at this
    have hac_bc : ({a, c} : Finset (Fin n)) ≠ {b, c} := fun h ↦ by
      have : a ∈ ({b, c} : Finset (Fin n)) := h ▸ by simp
      simp [hab.ne, hac.ne] at this
    have hac_ad : ({a, c} : Finset (Fin n)) ≠ {a, d} := fun h ↦ by
      have : c ∈ ({a, d} : Finset (Fin n)) := h ▸ by simp
      simp [hac.ne.symm, hdc.symm] at this
    have hac_bd : ({a, c} : Finset (Fin n)) ≠ {b, d} := fun h ↦ by
      have : a ∈ ({b, d} : Finset (Fin n)) := h ▸ by simp
      simp [hab.ne, hda.symm] at this
    have hbc_ad : ({b, c} : Finset (Fin n)) ≠ {a, d} := fun h ↦ by
      have : b ∈ ({a, d} : Finset (Fin n)) := h ▸ by simp
      simp [hab.ne.symm, hdb.symm] at this
    have hbc_bd : ({b, c} : Finset (Fin n)) ≠ {b, d} := fun h ↦ by
      have : c ∈ ({b, d} : Finset (Fin n)) := h ▸ by simp
      simp [hbc.ne.symm, hdc.symm] at this
    have had_bd : ({a, d} : Finset (Fin n)) ≠ {b, d} := fun h ↦ by
      have : a ∈ ({b, d} : Finset (Fin n)) := h ▸ by simp
      simp [hab.ne, hda.symm] at this
    simp only [E5]
    rw [Finset.card_insert_of_notMem (by simp [hab_ac, hab_bc, hab_ad, hab_bd]),
      Finset.card_insert_of_notMem (by simp [hac_bc, hac_ad, hac_bd]),
      Finset.card_insert_of_notMem (by simp [hbc_ad, hbc_bd]),
      Finset.card_insert_of_notMem (by simp [had_bd]), Finset.card_singleton]
  -- Pick the second triangle s₃ ∈ H₀ through {a, c} (distinct from s₁)
  have hacE : ({a, c} : Finset (Fin n)) ∈ E := mem_hypergraphSupport.mpr ⟨s₁, hs₁, hac_s₁⟩
  have hdeg_ac := hdeg_eq2 {a, c} hacE
  rcases Finset.exists_mem_ne (by omega : 1 < (H₀.filter (fun T ↦ ({a, c} : Finset (Fin n)) ∈ T)).card)
    s₁ with ⟨s₃, hs₃_f, hs₃_ne⟩
  have hs₃ : s₃ ∈ H₀ := (Finset.mem_filter.mp hs₃_f).1
  have hac_s₃ : ({a, c} : Finset (Fin n)) ∈ s₃ := (Finset.mem_filter.mp hs₃_f).2
  have hac_sub_s₃ : ({a, c} : Finset (Fin n)) ⊆ triVerts s₃ := edge_subset_triVerts hac_s₃
  have hdiff3_card : (triVerts s₃ \ {a, c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hac_sub_s₃, triVerts_card hH₀sub hs₃, pair_card_two hac.ne]
  rcases Finset.card_eq_one.mp hdiff3_card with ⟨x, hx_eq⟩
  have hx_mem : x ∈ triVerts s₃ \ {a, c} := by rw [hx_eq]; exact Finset.mem_singleton_self x
  have hx_s₃ : x ∈ triVerts s₃ := (Finset.mem_sdiff.mp hx_mem).1
  have hx_not : x ∉ ({a, c} : Finset (Fin n)) := (Finset.mem_sdiff.mp hx_mem).2
  have hxa : x ≠ a := fun h ↦ hx_not (by simp [h])
  have hxc : x ≠ c := fun h ↦ hx_not (by simp [h])
  have hs₃_verts : triVerts s₃ = {a, c, x} := by
    have hsub_v : ({a, c, x} : Finset (Fin n)) ⊆ triVerts s₃ := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hac_sub_s₃ (by simp)
      · exact hac_sub_s₃ (by simp)
      · exact hx_s₃
    have hcard_acx : ({a, c, x} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hac.ne, hxa.symm]),
        Finset.card_insert_of_notMem (by simp [hxc.symm]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub_v (by rw [triVerts_card hH₀sub hs₃]; omega)).symm
  -- Show x = d: otherwise {a, x} and {c, x} would be two distinct edges outside E5, giving |E| ≥ 7!
  have hxb : x ≠ b := by
    intro h
    apply hs₃_ne
    apply triangle_eq_of_triVerts_eq hH₀sub hs₃ hs₁
    rw [hs₃_verts, hs₁_eq, triVerts_triangleEdges, h]
    ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp only [true_or, or_true])
  have hax_E : ({a, x} : Finset (Fin n)) ∈ E :=
    mem_hypergraphSupport.mpr ⟨s₃, hs₃, (mem_triangle_iff_subset hH₀sub hs₃ {a, x}).mpr
      ⟨by rw [hs₃_verts]; intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; rcases hy with rfl | rfl <;> simp only [true_or, or_true],
       pair_card_two hxa.symm⟩⟩
  have hcx_E : ({c, x} : Finset (Fin n)) ∈ E :=
    mem_hypergraphSupport.mpr ⟨s₃, hs₃, (mem_triangle_iff_subset hH₀sub hs₃ {c, x}).mpr
      ⟨by rw [hs₃_verts]; intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; rcases hy with rfl | rfl <;> simp only [true_or, or_true],
       pair_card_two hxc.symm⟩⟩
  have hxd : x = d := by
    by_contra hxd
    have hax_not : ({a, x} : Finset (Fin n)) ∉ E5 := by
      simp only [E5, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
      · have : x ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
        simp [hxa, hxb] at this
      · have : x ∈ ({a, c} : Finset (Fin n)) := h ▸ by simp
        simp [hxa, hxc] at this
      · have : x ∈ ({b, c} : Finset (Fin n)) := h ▸ by simp
        simp [hxb, hxc] at this
      · have : x ∈ ({a, d} : Finset (Fin n)) := h ▸ by simp
        simp [hxa, hxd] at this
      · have : x ∈ ({b, d} : Finset (Fin n)) := h ▸ by simp
        simp [hxb, hxd] at this
    have hcx_not : ({c, x} : Finset (Fin n)) ∉ E5 := by
      simp only [E5, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
      · have : x ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
        simp [hxa, hxb] at this
      · have : x ∈ ({a, c} : Finset (Fin n)) := h ▸ by simp
        simp [hxa, hxc] at this
      · have : x ∈ ({b, c} : Finset (Fin n)) := h ▸ by simp
        simp [hxb, hxc] at this
      · have : x ∈ ({a, d} : Finset (Fin n)) := h ▸ by simp
        simp [hxa, hxd] at this
      · have : x ∈ ({b, d} : Finset (Fin n)) := h ▸ by simp
        simp [hxb, hxd] at this
    have hax_cx : ({a, x} : Finset (Fin n)) ≠ {c, x} := fun h ↦ by
      have : a ∈ ({c, x} : Finset (Fin n)) := h ▸ by simp
      simp [hac.ne, hxa.symm] at this
    have hsub7 : insert ({a, x} : Finset (Fin n)) (insert ({c, x} : Finset (Fin n)) E5) ⊆ E := by
      intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact hax_E
      · exact hcx_E
      · exact hE5_sub hy
    have h7 := Finset.card_le_card hsub7
    rw [Finset.card_insert_of_notMem (by simp [hax_cx, hax_not]),
      Finset.card_insert_of_notMem hcx_not, hE5_card, hE6] at h7
    omega
  rw [hxd] at hs₃_verts hcx_E
  -- So E = insert {c, d} E5 = all 6 edges of K₄ on {a, b, c, d}!
  have hcd_not : ({c, d} : Finset (Fin n)) ∉ E5 := by
    simp only [E5, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · have : c ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
      simp [hac.ne.symm, hbc.ne.symm] at this
    · have : d ∈ ({a, c} : Finset (Fin n)) := h ▸ by simp
      simp [hda, hdc] at this
    · have : d ∈ ({b, c} : Finset (Fin n)) := h ▸ by simp
      simp [hdb, hdc] at this
    · have : c ∈ ({a, d} : Finset (Fin n)) := h ▸ by simp
      simp [hac.ne.symm, hdc.symm] at this
    · have : c ∈ ({b, d} : Finset (Fin n)) := h ▸ by simp
      simp [hbc.ne.symm, hdc.symm] at this
  have hE_eq : E = insert ({c, d} : Finset (Fin n)) E5 := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hcx_E
      · exact hE5_sub hy
    · rw [Finset.card_insert_of_notMem hcd_not, hE5_card, hE6]
  -- Pick the second triangle s₄ ∈ H₀ through {b, c} (distinct from s₁)
  have hbcE : ({b, c} : Finset (Fin n)) ∈ E := mem_hypergraphSupport.mpr ⟨s₁, hs₁, hbc_s₁⟩
  have hdeg_bc := hdeg_eq2 {b, c} hbcE
  rcases Finset.exists_mem_ne (by omega : 1 < (H₀.filter (fun T ↦ ({b, c} : Finset (Fin n)) ∈ T)).card)
    s₁ with ⟨s₄, hs₄_f, hs₄_ne⟩
  have hs₄ : s₄ ∈ H₀ := (Finset.mem_filter.mp hs₄_f).1
  have hbc_s₄ : ({b, c} : Finset (Fin n)) ∈ s₄ := (Finset.mem_filter.mp hs₄_f).2
  have hbc_sub_s₄ : ({b, c} : Finset (Fin n)) ⊆ triVerts s₄ := edge_subset_triVerts hbc_s₄
  have hdiff4_card : (triVerts s₄ \ {b, c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hbc_sub_s₄, triVerts_card hH₀sub hs₄, pair_card_two hbc.ne]
  rcases Finset.card_eq_one.mp hdiff4_card with ⟨y, hy_eq⟩
  have hy_mem : y ∈ triVerts s₄ \ {b, c} := by rw [hy_eq]; exact Finset.mem_singleton_self y
  have hy_s₄ : y ∈ triVerts s₄ := (Finset.mem_sdiff.mp hy_mem).1
  have hy_not : y ∉ ({b, c} : Finset (Fin n)) := (Finset.mem_sdiff.mp hy_mem).2
  have hyb : y ≠ b := fun h ↦ hy_not (by simp [h])
  have hyc : y ≠ c := fun h ↦ hy_not (by simp [h])
  have hs₄_verts : triVerts s₄ = {b, c, y} := by
    have hsub_v : ({b, c, y} : Finset (Fin n)) ⊆ triVerts s₄ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hbc_sub_s₄ (by simp)
      · exact hbc_sub_s₄ (by simp)
      · exact hy_s₄
    have hcard_bcy : ({b, c, y} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc.ne, hyb.symm]),
        Finset.card_insert_of_notMem (by simp [hyc.symm]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub_v (by rw [triVerts_card hH₀sub hs₄]; omega)).symm
  have hya : y ≠ a := by
    intro h
    apply hs₄_ne
    apply triangle_eq_of_triVerts_eq hH₀sub hs₄ hs₁
    rw [hs₄_verts, hs₁_eq, triVerts_triangleEdges, h]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp only [true_or, or_true])
  -- Since {b, y} ∈ E = K₄ edges and y ∉ {a, b, c}, we must have y = d
  have hby_E : ({b, y} : Finset (Fin n)) ∈ E :=
    mem_hypergraphSupport.mpr ⟨s₄, hs₄, (mem_triangle_iff_subset hH₀sub hs₄ {b, y}).mpr
      ⟨by rw [hs₄_verts]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp only [true_or, or_true],
       pair_card_two hyb.symm⟩⟩
  have hyd : y = d := by
    rw [hE_eq] at hby_E
    simp only [E5, Finset.mem_insert, Finset.mem_singleton] at hby_E
    rcases hby_E with h | h | h | h | h | h
    · have : y ∈ ({c, d} : Finset (Fin n)) := h ▸ by simp
      simp [hyc] at this; exact this
    · have : y ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
      simp [hya, hyb] at this
    · have : y ∈ ({a, c} : Finset (Fin n)) := h ▸ by simp
      simp [hya, hyc] at this
    · have : y ∈ ({b, c} : Finset (Fin n)) := h ▸ by simp
      simp [hyb, hyc] at this
    · have : y ∈ ({a, d} : Finset (Fin n)) := h ▸ by simp
      simp [hya] at this; exact this
    · have : y ∈ ({b, d} : Finset (Fin n)) := h ▸ by simp
      simp [hyb] at this; exact this
  rw [hyd] at hs₄_verts
  -- Now s₁={a,b,c}, s₂={a,b,d}, s₃={a,c,d}, s₄={b,c,d} are all in H₀.
  -- Since e₁, e₂ ∈ t, we have (e₁ ∪ e₂).card ≤ 3, so e₁ and e₂ CANNOT be vertex-disjoint!
  have hu3 : (e₁ ∪ e₂).card ≤ 3 := by
    have hsub_t : e₁ ∪ e₂ ⊆ triVerts t :=
      Finset.union_subset (edge_subset_triVerts he₁t) (edge_subset_triVerts he₂t)
    exact (Finset.card_le_card hsub_t).trans (by rw [triVerts_card hsub ht])
  -- Helper: any two edges in E with |e₁ ∪ e₂| ≤ 3 lie in one of s₁, s₂, s₃, s₄!
  have hmem_s : ∀ s ∈ H₀, ∀ e : Finset (Fin n), e ⊆ triVerts s → e.card = 2 → e ∈ s :=
    fun s hs e h1 h2 ↦ (mem_triangle_iff_subset hH₀sub hs e).mpr ⟨h1, h2⟩
  have he₁_sub : e₁ ⊆ ({a, b, c, d} : Finset (Fin n)) := by
    have he₁E : e₁ ∈ E := he₁
    rw [hE_eq] at he₁E
    simp only [E5, Finset.mem_insert, Finset.mem_singleton] at he₁E
    rcases he₁E with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp only [true_or, or_true])
  have he₂_sub : e₂ ⊆ ({a, b, c, d} : Finset (Fin n)) := by
    have he₂E : e₂ ∈ E := he₂
    rw [hE_eq] at he₂E
    simp only [E5, Finset.mem_insert, Finset.mem_singleton] at he₂E
    rcases he₂E with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp only [true_or, or_true])
  have hu_sub : e₁ ∪ e₂ ⊆ ({a, b, c, d} : Finset (Fin n)) := Finset.union_subset he₁_sub he₂_sub
  have hcard4v : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, hda.symm]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hdb.symm]),
      Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
  -- Since e₁ ∪ e₂ ⊆ {a, b, c, d} has card ≤ 3 < 4, it omits one of a, b, c, d!
  have hne_full : e₁ ∪ e₂ ≠ ({a, b, c, d} : Finset (Fin n)) := by
    intro h; rw [h, hcard4v] at hu3; omega
  have hssub : e₁ ∪ e₂ ⊂ ({a, b, c, d} : Finset (Fin n)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hu_sub, hne_full⟩
  rcases Finset.exists_of_ssubset hssub with ⟨w, hw_in, hw_not⟩
  have hc₁ : e₁.card = 2 := support_edge_card hH₀sub he₁
  have hc₂ : e₂.card = 2 := support_edge_card hH₀sub he₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
  rcases hw_in with hwa | hwb | hwc | hwd
  · -- w = a omitted -> e₁ ∪ e₂ ⊆ {b, c, d} = triVerts s₄
    have hsub4 : e₁ ∪ e₂ ⊆ triVerts s₄ := by
      rw [hs₄_verts]
      intro z hz
      have hzin := hu_sub hz
      have hza : z ≠ a := fun h ↦ hw_not (hwa ▸ h ▸ hz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzin ⊢; rcases hzin with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hza | simp only [true_or, or_true]
    exact ⟨s₄, hs₄, hmem_s s₄ hs₄ e₁ (Finset.subset_union_left.trans hsub4) hc₁,
      hmem_s s₄ hs₄ e₂ (Finset.subset_union_right.trans hsub4) hc₂⟩
  · -- w = b omitted -> e₁ ∪ e₂ ⊆ {a, c, d} = triVerts s₃
    have hsub3 : e₁ ∪ e₂ ⊆ triVerts s₃ := by
      rw [hs₃_verts]
      intro z hz
      have hzin := hu_sub hz
      have hzb : z ≠ b := fun h ↦ hw_not (hwb ▸ h ▸ hz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzin ⊢; rcases hzin with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hzb | simp only [true_or, or_true]
    exact ⟨s₃, hs₃, hmem_s s₃ hs₃ e₁ (Finset.subset_union_left.trans hsub3) hc₁,
      hmem_s s₃ hs₃ e₂ (Finset.subset_union_right.trans hsub3) hc₂⟩
  · -- w = c omitted -> e₁ ∪ e₂ ⊆ {a, b, d} = triVerts s₂
    have hsub2 : e₁ ∪ e₂ ⊆ triVerts s₂ := by
      rw [hs₂_verts]
      intro z hz
      have hzin := hu_sub hz
      have hzc : z ≠ c := fun h ↦ hw_not (hwc ▸ h ▸ hz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzin ⊢; rcases hzin with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hzc | simp only [true_or, or_true]
    exact ⟨s₂, hs₂, hmem_s s₂ hs₂ e₁ (Finset.subset_union_left.trans hsub2) hc₁,
      hmem_s s₂ hs₂ e₂ (Finset.subset_union_right.trans hsub2) hc₂⟩
  · -- w = d omitted -> e₁ ∪ e₂ ⊆ {a, b, c} = triVerts s₁
    have hsub1 : e₁ ∪ e₂ ⊆ triVerts s₁ := by
      rw [hs₁_eq, triVerts_triangleEdges]
      intro z hz
      have hzin := hu_sub hz
      have hzd : z ≠ d := fun h ↦ hw_not (hwd ▸ h ▸ hz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzin ⊢; rcases hzin with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hzd | simp only [true_or, or_true]
    exact ⟨s₁, hs₁, hmem_s s₁ hs₁ e₁ (Finset.subset_union_left.trans hsub1) hc₁,
      hmem_s s₁ hs₁ e₂ (Finset.subset_union_right.trans hsub1) hc₂⟩

/-- Neither orientation of a punctured Heawood / Fano leaf can occur inside
`triangleHypergraph G`. -/
theorem not_hasPuncturedFanoLeaf_of_triangleHypergraph {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G) :
    ¬ HasPuncturedFanoLeaf T' := by
  rintro (⟨H₀, hH₀, hE, h5⟩ | ⟨H₀, hH₀, h4, h6, t, ht, e₁, he₁, e₂, he₂, hne, he₁t, he₂t, hno⟩)
  · exact no_punctured_fano_subhypergraph_in_triangleHypergraph (hH₀.trans hsub) hE h5
  · rcases not_orientation_two_in_triangleHypergraph hsub hH₀ h4 h6 ht he₁ he₂ hne he₁t he₂t with
      ⟨s, hs, h1, h2⟩
    exact hno s hs ⟨h1, h2⟩

end TriangleHypergraph

/-- Pure hypergraph hypothesis: every nonempty, minimally non-2-colorable, 3-uniform, 3-regular,
`C₄`-free hypergraph of order `≥ 8` whose contracted digraph (for some perfect matching) is
2-regular, strongly connected, and has no even directed cycle contains a punctured Fano leaf. -/
def PuncturedFanoLeafConjecture : Prop :=
  ∀ {β : Type} [DecidableEq β] (H : Finset (Finset β)),
    H.Nonempty →
    HypergraphMinNonTwoColorable H →
    (∀ e ∈ H, e.card = 3) →
    (∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = 3) →
    HypergraphC4Free H →
    8 ≤ (hypergraphSupport H).card →
    H.card = (hypergraphSupport H).card →
    (∃ M : hypergraphSupport H ≃ H,
      (∀ u : hypergraphSupport H, (u : β) ∈ (M u : Finset β)) ∧
      DigraphStronglyConnected (contractedDigraph M) ∧
      ¬ HasEvenDirectedCycle (contractedDigraph M)) →
    HasPuncturedFanoLeaf H

/-- **C4a bridge:** `PuncturedFanoLeafConjecture` implies `TriangleTwoColorableLe3`. -/
theorem triangleTwoColorableLe3_of_punctured_fano_leaf (hleaf : PuncturedFanoLeafConjecture) :
    TriangleTwoColorableLe3 := by
  rw [triangleTwoColorableLe3_iff]
  intro m G hdeg3
  by_contra hnot
  rcases exists_strong_no_even_dicycle_of_not_two_colorable G hdeg3 hnot with
    ⟨T', hsub, hne, hmin, h8, hcard, M, hM, _hout, hin, hsc, hnoeven⟩
  have h3 : ∀ e ∈ T', e.card = 3 := fun e he ↦ triangleHypergraph_three_uniform G e (hsub he)
  have hreg : ∀ v ∈ hypergraphSupport T', (T'.filter (fun e ↦ v ∈ e)).card = 3 := by
    intro v hv
    have hdeg2 := hin ⟨v, hv⟩
    -- in-degree 2 plus the matched edge M ⟨v, hv⟩ gives degree 3
    have hbij : (T'.filter (fun e ↦ v ∈ e)).card =
        ((T'.filter (fun e ↦ v ∈ e)).erase (M ⟨v, hv⟩ : Finset (Finset (Fin m)))).card + 1 := by
      have hmem : (M ⟨v, hv⟩ : Finset (Finset (Fin m))) ∈ T'.filter (fun e ↦ v ∈ e) :=
        Finset.mem_filter.mpr ⟨(M ⟨v, hv⟩).property, hM ⟨v, hv⟩⟩
      exact (Finset.card_erase_add_one hmem).symm
    have hcard_in : (Finset.univ.filter (fun u ↦ contractedDigraph M u ⟨v, hv⟩)).card =
        ((T'.filter (fun e ↦ v ∈ e)).erase (M ⟨v, hv⟩ : Finset (Finset (Fin m)))).card := by
      refine Finset.card_bij (fun u _ ↦ (M u : Finset (Finset (Fin m)))) ?_ ?_ ?_
      · intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨(M u).property, hu'.2⟩⟩
        intro h
        exact hu'.1 (M.injective (Subtype.ext h))
      · intro u₁ _ u₂ _ h; exact M.injective (Subtype.ext h)
      · intro e he
        have he' := Finset.mem_erase.mp he
        have heT : e ∈ T' := (Finset.mem_filter.mp he'.2).1
        refine ⟨M.symm ⟨e, heT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro h
          apply he'.1
          have := congrArg (fun w ↦ (M w : Finset (Finset (Fin m)))) h
          simpa using this
        · simpa using (Finset.mem_filter.mp he'.2).2
        · simp
    omega
  have hc4 : HypergraphC4Free T' := hypergraphC4Free_of_subset_triangleHypergraph hsub
  have hl : HasPuncturedFanoLeaf T' :=
    hleaf T' hne hmin h3 hreg hc4 h8 hcard ⟨M, hM, hsc, hnoeven⟩
  exact not_hasPuncturedFanoLeaf_of_triangleHypergraph hsub hl

/-- Direct Erdős #151 frontier corollary of C4a. -/
theorem erdos_151_n40_or_n41_of_ramsey_and_punctured_fano_leaf
    (hR : KnownRamsey3BoundsUpTo39) (h41 : H 41 ≤ 10)
    (hleaf : PuncturedFanoLeafConjecture) :
    (∀ G : SimpleGraph (Fin 40), cliqueTransversalNumber G ≤ 40 - H 40) ∨
    (∀ G : SimpleGraph (Fin 41), cliqueTransversalNumber G ≤ 41 - H 41) :=
  erdos_151_n40_or_n41_of_ramsey_and_tri3 hR h41
    (triangleTwoColorableLe3_of_punctured_fano_leaf hleaf)

end MathLean.Erdos151.C4
