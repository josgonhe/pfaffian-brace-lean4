module

public import MathLean.Erdos151.C1_Seymour

/-!
# Fase C, Bloque C2: small Kruskal–Katona bound for triangle hypergraphs

Elementary counting: if `T'` is any subhypergraph of the edge–triangle hypergraph of a finite
simple graph and its support `E` (the graph edges used) has at most 7 elements, then `T'` has
at most 4 triangles; moreover `T'.card < E.card` whenever `T'` is nonempty. Consequently the
Fano plane (7 edges, 7 triangles) and the punctured Fano plane (6 triangles on 7 edges) cannot
occur inside an edge–triangle hypergraph, and the minimally non-2-colorable 3-regular triangle
core produced by Bloque C1 uses at least 8 graph edges.
-/

@[expose] public section

namespace MathLean.Erdos151.C2

open MathLean.Erdos151 Finset MathLean.Erdos151.C1

variable {n : ℕ}

/-! ### Basic structure of triangles -/

/-- The three vertices of a triangle `triangleEdges a b c`. -/
def triVerts (T : Finset (Finset (Fin n))) : Finset (Fin n) := T.biUnion id

lemma triVerts_triangleEdges {a b c : Fin n} : triVerts (triangleEdges a b c) = {a, b, c} :=
  biUnion_triangleEdges

/-- Every triangle of a subhypergraph of the triangle hypergraph has the form
`triangleEdges a b c` with `a, b, c` pairwise adjacent in `G`. -/
lemma exists_triangle_of_mem {G : SimpleGraph (Fin n)} {T' : Finset (Finset (Finset (Fin n)))}
    (hsub : T' ⊆ triangleHypergraph G) {T : Finset (Finset (Fin n))} (hT : T ∈ T') :
    ∃ a b c : Fin n, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ T = triangleEdges a b c :=
  mem_triangleHypergraph.mp (hsub hT)

lemma triVerts_card {G : SimpleGraph (Fin n)} {T' : Finset (Finset (Finset (Fin n)))}
    (hsub : T' ⊆ triangleHypergraph G) {T : Finset (Finset (Fin n))} (hT : T ∈ T') :
    (triVerts T).card = 3 := by
  rcases exists_triangle_of_mem hsub hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [triVerts_triangleEdges, Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
    Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]

/-- A triangle is exactly the set of 2-element subsets of its vertex set. -/
lemma mem_triangle_iff_subset {G : SimpleGraph (Fin n)} {T' : Finset (Finset (Finset (Fin n)))}
    (hsub : T' ⊆ triangleHypergraph G) {T : Finset (Finset (Fin n))} (hT : T ∈ T')
    (e : Finset (Fin n)) : e ∈ T ↔ e ⊆ triVerts T ∧ e.card = 2 := by
  rcases exists_triangle_of_mem hsub hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [triVerts_triangleEdges]
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [← biUnion_triangleEdges]
      exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩
    · rcases mem_triangleEdges_iff.mp he with rfl | rfl | rfl
      · exact pair_card_two hab.ne
      · exact pair_card_two hac.ne
      · exact pair_card_two hbc.ne
  · rintro ⟨hsub', hcard⟩
    -- a 2-subset of {a,b,c} is one of the three pairs
    rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
    have hx : x ∈ ({a, b, c} : Finset (Fin n)) := hsub' (by simp)
    have hy : y ∈ ({a, b, c} : Finset (Fin n)) := hsub' (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [mem_triangleEdges_iff]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl hxy

/-- Two triangles with the same vertex set are equal. -/
lemma triangle_eq_of_triVerts_eq {G : SimpleGraph (Fin n)} {T' : Finset (Finset (Finset (Fin n)))}
    (hsub : T' ⊆ triangleHypergraph G) {T₁ T₂ : Finset (Finset (Fin n))}
    (h₁ : T₁ ∈ T') (h₂ : T₂ ∈ T') (h : triVerts T₁ = triVerts T₂) : T₁ = T₂ := by
  ext e
  rw [mem_triangle_iff_subset hsub h₁, mem_triangle_iff_subset hsub h₂, h]

/-- Every edge of a triangle is contained in its vertex set. -/
lemma edge_subset_triVerts {T : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ T) :
    e ⊆ triVerts T := fun _ hx ↦ Finset.mem_biUnion.mpr ⟨e, he, hx⟩

/-- Support edges are edges of `G`, hence 2-element sets. -/
lemma support_edge_card {G : SimpleGraph (Fin n)} {T' : Finset (Finset (Finset (Fin n)))}
    (hsub : T' ⊆ triangleHypergraph G) {e : Finset (Fin n)}
    (he : e ∈ hypergraphSupport T') : e.card = 2 := by
  have he' : e ∈ hypergraphSupport (triangleHypergraph G) := by
    rcases mem_hypergraphSupport.mp he with ⟨T, hT, heT⟩
    exact mem_hypergraphSupport.mpr ⟨T, hsub hT, heT⟩
  rcases support_triangleHypergraph_adj he' with ⟨u, v, huv, rfl⟩
  exact pair_card_two huv.ne

lemma triangle_subset_support {T' : Finset (Finset (Finset (Fin n)))}
    {T : Finset (Finset (Fin n))} (hT : T ∈ T') : T ⊆ hypergraphSupport T' :=
  edge_subset_support hT

/-! ### The low-degree case -/

/-- If every support edge lies in at most one triangle of `T'`, then `3 |T'| ≤ |E|`. -/
lemma three_mul_card_le_of_degree_le_one {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G)
    (hdeg : ∀ e ∈ hypergraphSupport T', (T'.filter (fun T ↦ e ∈ T)).card ≤ 1) :
    3 * T'.card ≤ (hypergraphSupport T').card := by
  have hcount := sum_degree_eq_sum_card T' (fun T hT ↦ triangle_subset_support hT)
  have h1 : ∑ e ∈ hypergraphSupport T', (T'.filter (fun T ↦ e ∈ T)).card ≤
      (hypergraphSupport T').card := by
    calc ∑ e ∈ hypergraphSupport T', (T'.filter (fun T ↦ e ∈ T)).card
        ≤ ∑ _e ∈ hypergraphSupport T', 1 := Finset.sum_le_sum hdeg
      _ = (hypergraphSupport T').card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have h2 : ∑ T ∈ T', T.card = 3 * T'.card := by
    rw [Finset.sum_congr rfl (fun T hT ↦ triangleHypergraph_three_uniform G T (hsub hT)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-! ### Two triangles through one edge -/

/-- If an edge lies in two distinct triangles of `T'`, we get the configuration of the proof. -/
lemma exists_two_triangles_config {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G)
    {e : Finset (Fin n)} {t₁ t₂ : Finset (Finset (Fin n))}
    (ht₁ : t₁ ∈ T') (ht₂ : t₂ ∈ T') (hne : t₁ ≠ t₂) (he₁ : e ∈ t₁) (he₂ : e ∈ t₂) :
    ∃ u v a b : Fin n, u ≠ v ∧ a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      e = {u, v} ∧ t₁ = triangleEdges u v a ∧ t₂ = triangleEdges u v b := by
  have hecard : e.card = 2 := by
    rcases exists_triangle_of_mem hsub ht₁ with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    exact ((mem_triangle_iff_subset hsub ht₁ e).mp he₁).2
  rcases Finset.card_eq_two.mp hecard with ⟨u, v, huv, rfl⟩
  -- third vertex of each triangle
  have third : ∀ t ∈ T', ({u, v} : Finset (Fin n)) ∈ t →
      ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ t = triangleEdges u v w := by
    intro t ht het
    have hcard := triVerts_card hsub ht
    have hsub' : ({u, v} : Finset (Fin n)) ⊆ triVerts t := edge_subset_triVerts het
    have hdiff : (triVerts t \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub', hcard, pair_card_two huv]
    rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
    have hwmem : w ∈ triVerts t \ {u, v} := hw ▸ Finset.mem_singleton_self w
    have hwt : w ∈ triVerts t := (Finset.mem_sdiff.mp hwmem).1
    have hwuv : w ∉ ({u, v} : Finset (Fin n)) := (Finset.mem_sdiff.mp hwmem).2
    have hwu : w ≠ u := fun h ↦ hwuv (by simp [h])
    have hwv : w ≠ v := fun h ↦ hwuv (by simp [h])
    refine ⟨w, hwu, hwv, ?_⟩
    rcases exists_triangle_of_mem hsub ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rw [triVerts_triangleEdges] at hwt hsub'
    symm
    apply triangleEdges_eq_of_vertices hxy.ne hxz.ne hyz.ne huv hwu.symm hwv.symm
    · exact hsub' (by simp)
    · exact hsub' (by simp)
    · exact hwt
  rcases third t₁ ht₁ he₁ with ⟨a, hau, hav, rfl⟩
  rcases third t₂ ht₂ he₂ with ⟨b, hbu, hbv, rfl⟩
  have hab : a ≠ b := by
    rintro rfl; exact hne rfl
  exact ⟨u, v, a, b, huv, hab, hau, hav, hbu, hbv, rfl, rfl, rfl⟩

/-! ### Main bound -/

/-- **Small Kruskal–Katona bound.** If `T'` is a subhypergraph of the edge–triangle hypergraph
of a simple graph and uses at most 7 graph edges, then `T'` contains at most 4 triangles. -/
theorem card_triangles_le_four_of_card_edges_le_seven {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G)
    (hE : (hypergraphSupport T').card ≤ 7) : T'.card ≤ 4 := by
  classical
  let E := hypergraphSupport T'
  by_cases hdeg : ∀ e ∈ E, (T'.filter (fun T ↦ e ∈ T)).card ≤ 1
  · have := three_mul_card_le_of_degree_le_one hsub hdeg
    omega
  push Not at hdeg
  rcases hdeg with ⟨e, heE, hdeg2⟩
  -- two distinct triangles through e
  rcases Finset.one_lt_card.mp hdeg2 with ⟨t₁, ht₁, t₂, ht₂, hne⟩
  have ht₁' := Finset.mem_filter.mp ht₁
  have ht₂' := Finset.mem_filter.mp ht₂
  rcases exists_two_triangles_config hsub ht₁'.1 ht₂'.1 hne ht₁'.2 ht₂'.2 with
    ⟨u, v, a, b, huv, hab, hau, hav, hbu, hbv, rfl, ht₁eq, ht₂eq⟩
  let E0 : Finset (Finset (Fin n)) := {{u, v}, {u, a}, {v, a}, {u, b}, {v, b}}
  let Q : Finset (Fin n) := {u, v, a, b}
  have hQ : Q.card = 4 := by
    simp only [Q]
    rw [Finset.card_insert_of_notMem (by simp [huv, hau.symm, hbu.symm]),
      Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]),
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  -- E0 ⊆ E
  have hE0 : E0 ⊆ E := by
    intro x hx
    simp only [E0, Finset.mem_insert, Finset.mem_singleton] at hx
    have h1 : triangleEdges u v a ⊆ E := by rw [← ht₁eq]; exact triangle_subset_support ht₁'.1
    have h2 : triangleEdges u v b ⊆ E := by rw [← ht₂eq]; exact triangle_subset_support ht₂'.1
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h1 (by simp [triangleEdges])
    · exact h1 (by simp [triangleEdges])
    · exact h1 (by simp [triangleEdges])
    · exact h2 (by simp [triangleEdges])
    · exact h2 (by simp [triangleEdges])
  -- edges in E0 are subsets of Q
  have hE0Q : ∀ x ∈ E0, x ⊆ Q := by
    intro x hx
    simp only [E0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> intro y hy <;>
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy ⊢ <;> tauto
  -- |E0| = 5
  have hE0card : E0.card = 5 := by
    have d1 : ({u, v} : Finset (Fin n)) ≠ {u, a} := by
      intro h; have : v ∈ ({u, a} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' 
      · exact huv h'.symm
      · exact hav h'.symm
    have d2 : ({u, v} : Finset (Fin n)) ≠ {v, a} := by
      intro h; have : u ∈ ({v, a} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact huv h'
      · exact hau h'.symm
    have d3 : ({u, v} : Finset (Fin n)) ≠ {u, b} := by
      intro h; have : v ∈ ({u, b} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact huv h'.symm
      · exact hbv h'.symm
    have d4 : ({u, v} : Finset (Fin n)) ≠ {v, b} := by
      intro h; have : u ∈ ({v, b} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact huv h'
      · exact hbu h'.symm
    have d5 : ({u, a} : Finset (Fin n)) ≠ {v, a} := by
      intro h; have : u ∈ ({v, a} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact huv h'
      · exact hau h'.symm
    have d6 : ({u, a} : Finset (Fin n)) ≠ {u, b} := by
      intro h; have : a ∈ ({u, b} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact hau h'
      · exact hab h'
    have d7 : ({u, a} : Finset (Fin n)) ≠ {v, b} := by
      intro h; have : u ∈ ({v, b} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact huv h'
      · exact hbu h'.symm
    have d8 : ({v, a} : Finset (Fin n)) ≠ {u, b} := by
      intro h; have : v ∈ ({u, b} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact huv h'.symm
      · exact hbv h'.symm
    have d9 : ({v, a} : Finset (Fin n)) ≠ {v, b} := by
      intro h; have : a ∈ ({v, b} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact hav h'
      · exact hab h'
    have d10 : ({u, b} : Finset (Fin n)) ≠ {v, b} := by
      intro h; have : u ∈ ({v, b} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact huv h'
      · exact hbu h'.symm
    simp only [E0]
    rw [Finset.card_insert_of_notMem (by simp [d1, d2, d3, d4]),
      Finset.card_insert_of_notMem (by simp [d5, d6, d7]),
      Finset.card_insert_of_notMem (by simp [d8, d9]),
      Finset.card_insert_of_notMem (by simp [d10]), Finset.card_singleton]
  let R := E \ E0
  have hRcard : R.card ≤ 2 := by
    have : R.card = E.card - E0.card := Finset.card_sdiff_of_subset hE0
    have hEc : E.card = (hypergraphSupport T').card := rfl
    omega
  -- a support edge contained in Q is in E0 or is {a,b}
  have hinside : ∀ r ∈ E, r ⊆ Q → r ∈ E0 ∨ r = {a, b} := by
    intro r hr hrQ
    have hrc : r.card = 2 := support_edge_card hsub hr
    rcases Finset.card_eq_two.mp hrc with ⟨x, y, hxy, rfl⟩
    have hx := hrQ (show x ∈ ({x, y} : Finset (Fin n)) by simp)
    have hy := hrQ (show y ∈ ({x, y} : Finset (Fin n)) by simp)
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · left; simp [E0]
    · left; simp [E0]
    · left; simp [E0]
    · left; simp [E0, Finset.pair_comm]
    · exact absurd rfl hxy
    · left; simp [E0]
    · left; simp [E0]
    · left; simp [E0, Finset.pair_comm]
    · left; simp [E0, Finset.pair_comm]
    · exact absurd rfl hxy
    · right; rfl
    · left; simp [E0, Finset.pair_comm]
    · left; simp [E0, Finset.pair_comm]
    · right; exact Finset.pair_comm _ _
    · exact absurd rfl hxy
  -- every triangle whose edges are all inside Q is one of the four triangles on Q
  have hQ_triangles : ∀ t ∈ T', triVerts t ⊆ Q →
      t = triangleEdges u v a ∨ t = triangleEdges u v b ∨ t = triangleEdges u a b ∨
        t = triangleEdges v a b := by
    intro t ht htQ
    have hcard := triVerts_card hsub ht
    have key : ∀ x y w : Fin n, x ≠ y → x ≠ w → y ≠ w →
        triVerts t = {x, y, w} → t = triangleEdges x y w := by
      intro x y w hxy hxw hyw hVt
      rcases exists_triangle_of_mem hsub ht with ⟨p, q, r, hpq, hpr, hqr, rfl⟩
      rw [triVerts_triangleEdges] at hVt
      symm
      apply triangleEdges_eq_of_vertices hpq.ne hpr.ne hqr.ne hxy hxw hyw
      · rw [hVt]; simp
      · rw [hVt]; simp
      · rw [hVt]; simp
    have hmiss : (Q \ triVerts t).card = 1 := by
      rw [Finset.card_sdiff_of_subset htQ, hQ, hcard]
    rcases Finset.card_eq_one.mp hmiss with ⟨z, hz⟩
    have hzmem : z ∈ Q \ triVerts t := hz ▸ Finset.mem_singleton_self z
    have hzQ : z ∈ Q := (Finset.mem_sdiff.mp hzmem).1
    have hzt : z ∉ triVerts t := (Finset.mem_sdiff.mp hzmem).2
    have hverts : triVerts t = Q.erase z := by
      ext x
      simp only [Finset.mem_erase]
      constructor
      · intro hx; exact ⟨fun h ↦ hzt (h ▸ hx), htQ hx⟩
      · rintro ⟨hxz, hxQ⟩
        by_contra hxt
        have : x ∈ Q \ triVerts t := Finset.mem_sdiff.mpr ⟨hxQ, hxt⟩
        rw [hz, Finset.mem_singleton] at this
        exact hxz this
    have hzcases : z = u ∨ z = v ∨ z = a ∨ z = b := by
      simpa [Q] using hzQ
    rcases hzcases with hzu | hzv | hza | hzb
    · right; right; right
      apply key v a b hav.symm hbv.symm hab
      rw [hverts, hzu]
      ext x
      simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2 | h2 | h2⟩
        · exact absurd h2 h1
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
      · rintro (rfl | rfl | rfl)
        · exact ⟨huv.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hau, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hbu, Or.inr (Or.inr (Or.inr rfl))⟩
    · right; right; left
      apply key u a b hau.symm hbu.symm hab
      rw [hverts, hzv]
      ext x
      simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2 | h2 | h2⟩
        · exact Or.inl h2
        · exact absurd h2 h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
      · rintro (rfl | rfl | rfl)
        · exact ⟨huv, Or.inl rfl⟩
        · exact ⟨hav, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hbv, Or.inr (Or.inr (Or.inr rfl))⟩
    · right; left
      apply key u v b huv hbu.symm hbv.symm
      rw [hverts, hza]
      ext x
      simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2 | h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact absurd h2 h1
        · exact Or.inr (Or.inr h2)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hau.symm, Or.inl rfl⟩
        · exact ⟨hav.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    · left
      apply key u v a huv hau.symm hav.symm
      rw [hverts, hzb]
      ext x
      simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2 | h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
        · exact absurd h2 h1
      · rintro (rfl | rfl | rfl)
        · exact ⟨hbu.symm, Or.inl rfl⟩
        · exact ⟨hbv.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab, Or.inr (Or.inr (Or.inl rfl))⟩

  -- A triangle containing an edge with a vertex outside Q has two edges outside E0 ∪ {{a,b}}
  -- incident to that vertex.
  have houtside : ∀ t ∈ T', ∀ r ∈ t, ¬ r ⊆ Q →
      ∃ r' ∈ t, r' ≠ r ∧ r' ∈ E ∧ ¬ r' ⊆ Q := by
    intro t ht r hr hrQ
    -- pick w ∈ r, w ∉ Q
    have : ∃ w ∈ r, w ∉ Q := by
      by_contra hno
      push Not at hno
      exact hrQ hno
    rcases this with ⟨w, hwr, hwQ⟩
    -- the other two edges of t through... w lies in two edges of t
    rcases exists_triangle_of_mem hsub ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    -- vertex set has 3 elements, w is one, pick the edge from w to a vertex not in r
    have hwV : w ∈ triVerts (triangleEdges x y z) := edge_subset_triVerts hr hwr
    have hcardV := triVerts_card hsub ht
    -- r = {w, s}; the third vertex of t is the one not in r
    have hrsub : r ⊆ triVerts (triangleEdges x y z) := edge_subset_triVerts hr
    have hrc : r.card = 2 := ((mem_triangle_iff_subset hsub ht r).mp hr).2
    have hdiff : (triVerts (triangleEdges x y z) \ r).card = 1 := by
      rw [Finset.card_sdiff_of_subset hrsub, hcardV, hrc]
    rcases Finset.card_eq_one.mp hdiff with ⟨p, hp⟩
    have hpmem : p ∈ triVerts (triangleEdges x y z) \ r := hp ▸ Finset.mem_singleton_self p
    have hpV : p ∈ triVerts (triangleEdges x y z) := (Finset.mem_sdiff.mp hpmem).1
    have hpr : p ∉ r := (Finset.mem_sdiff.mp hpmem).2
    have hwp : w ≠ p := fun h ↦ hpr (h ▸ hwr)
    have hwp_edge : ({w, p} : Finset (Fin n)) ∈ triangleEdges x y z := by
      rw [mem_triangle_iff_subset hsub ht]
      refine ⟨?_, pair_card_two hwp⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hwV
      · exact hpV
    have hne_r : ({w, p} : Finset (Fin n)) ≠ r := by
      intro h; exact hpr (h ▸ (by simp : p ∈ ({w, p} : Finset (Fin n))))
    refine ⟨{w, p}, hwp_edge, hne_r, triangle_subset_support ht hwp_edge, ?_⟩
    intro hsubQ
    exact hwQ (hsubQ (by simp))
  by_cases habR : ({a, b} : Finset (Fin n)) ∈ R
  · -- Subcase {a,b} ∈ R
    have habE : ({a, b} : Finset (Fin n)) ∈ E := (Finset.mem_sdiff.mp habR).1
    let R' := R.erase {a, b}
    have hR'card : R'.card ≤ 1 := by
      rw [Finset.card_erase_of_mem habR]; omega
    -- every triangle is contained in Q
    have hall : ∀ t ∈ T', triVerts t ⊆ Q := by
      intro t ht
      by_contra hnot
      -- some vertex outside Q, hence some edge not ⊆ Q
      have : ∃ r ∈ t, ¬ r ⊆ Q := by
        by_contra hno
        push Not at hno
        apply hnot
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩
        exact hno r hr hxr
      rcases this with ⟨r, hr, hrQ⟩
      have hrE : r ∈ E := triangle_subset_support ht hr
      rcases houtside t ht r hr hrQ with ⟨r', hr', hne', hr'E, hr'Q⟩
      -- r and r' are in R' : not in E0 (since not ⊆ Q... edges of E0 are ⊆ Q), not {a,b} (⊆ Q)
      have hmemR' : ∀ s ∈ E, ¬ s ⊆ Q → s ∈ R' := by
        intro s hs hsQ
        have hsE0 : s ∉ E0 := fun h ↦ hsQ (hE0Q s h)
        have hsab : s ≠ {a, b} := by
          intro h; apply hsQ; rw [h]; intro y hy
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto
        exact Finset.mem_erase.mpr ⟨hsab, Finset.mem_sdiff.mpr ⟨hs, hsE0⟩⟩
      have h1 := hmemR' r hrE hrQ
      have h2 := hmemR' r' hr'E hr'Q
      have : 1 < R'.card := Finset.one_lt_card.mpr ⟨r, h1, r', h2, hne'.symm⟩
      omega
    -- T' injects into the four triangles
    have hsub4 : T' ⊆ insert (triangleEdges u v a) (insert (triangleEdges u v b)
          (insert (triangleEdges u a b) (@singleton _ (Finset (Finset (Finset (Fin n)))) _ (triangleEdges v a b)))) := by
      intro t ht
      rcases hQ_triangles t ht (hall t ht) with h | h | h | h <;> simp [h]
    have := Finset.card_le_card hsub4
    have h4 : (insert (triangleEdges u v a) (insert (triangleEdges u v b)
        (insert (triangleEdges u a b) (@singleton _ (Finset (Finset (Finset (Fin n)))) _ (triangleEdges v a b))))).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    omega
  · -- Subcase {a,b} ∉ R
    -- every triangle other than t₁, t₂ contains an edge of R
    have hab_not_E0 : ({a, b} : Finset (Fin n)) ∉ E0 := by
      intro hh
      simp only [E0, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with hh | hh | hh | hh | hh
      · have : a ∈ ({u, v} : Finset (Fin n)) := hh ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hau h'
        · exact hav h'
      · have : b ∈ ({u, a} : Finset (Fin n)) := hh ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hbu h'
        · exact hab h'.symm
      · have : b ∈ ({v, a} : Finset (Fin n)) := hh ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hbv h'
        · exact hab h'.symm
      · have : a ∈ ({u, b} : Finset (Fin n)) := hh ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hau h'
        · exact hab h'
      · have : a ∈ ({v, b} : Finset (Fin n)) := hh ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hav h'
        · exact hab h'
    have hab_not_E : ({a, b} : Finset (Fin n)) ∉ E := fun h ↦
      habR (Finset.mem_sdiff.mpr ⟨h, hab_not_E0⟩)
    have hother : ∀ t ∈ T', t ≠ triangleEdges u v a → t ≠ triangleEdges u v b →
        ∃ r ∈ t, r ∈ R := by
      intro t ht h1 h2
      by_contra hno
      push Not at hno
      have htE0 : ∀ r ∈ t, r ∈ E0 := by
        intro r hr
        have hrE : r ∈ E := triangle_subset_support ht hr
        by_contra hrE0
        exact hno r hr (Finset.mem_sdiff.mpr ⟨hrE, hrE0⟩)
      have htQ : triVerts t ⊆ Q := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩
        exact hE0Q r (htE0 r hr) hxr
      rcases hQ_triangles t ht htQ with h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact hab_not_E (triangle_subset_support ht (show ({a, b} : Finset (Fin n)) ∈ t by
          rw [h]; simp [triangleEdges]))
      · exact hab_not_E (triangle_subset_support ht (show ({a, b} : Finset (Fin n)) ∈ t by
          rw [h]; simp [triangleEdges]))
    have hR_outside : ∀ r ∈ R, ¬ r ⊆ Q := by
      intro r hr hrQ
      rcases hinside r (Finset.mem_sdiff.mp hr).1 hrQ with h | h
      · exact (Finset.mem_sdiff.mp hr).2 h
      · exact habR (h ▸ hr)
    have htwo : ∀ t ∈ T', ∀ r ∈ t, r ∈ R → ∃ r' ∈ t, r' ∈ R ∧ r' ≠ r := by
      intro t ht r hr hrR
      rcases houtside t ht r hr (hR_outside r hrR) with ⟨r', hr', hne', hr'E, hr'Q⟩
      refine ⟨r', hr', Finset.mem_sdiff.mpr ⟨hr'E, fun h ↦ hr'Q (hE0Q r' h)⟩, hne'⟩
    let Rest := (T'.erase (triangleEdges u v a)).erase (triangleEdges u v b)
    have hRest_mem : ∀ t ∈ Rest, t ∈ T' ∧ t ≠ triangleEdges u v a ∧ t ≠ triangleEdges u v b :=
      fun t ht ↦ ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht),
        (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1, (Finset.mem_erase.mp ht).1⟩
    -- every remaining triangle contains every edge of R
    have hrest : ∀ t ∈ Rest, ∀ r ∈ R, r ∈ t := by
      intro t ht r hr
      rcases hRest_mem t ht with ⟨htT, ht1, ht2⟩
      rcases hother t htT ht1 ht2 with ⟨s, hst, hsR⟩
      by_cases hsr : s = r
      · exact hsr ▸ hst
      rcases htwo t htT s hst hsR with ⟨s', hs't, hs'R, hs'ne⟩
      by_contra hrt
      have hs'r : s' ≠ r := fun h ↦ hrt (h ▸ hs't)
      have hsub3 : ({s, s', r} : Finset (Finset (Fin n))) ⊆ R := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hc : ({s, s', r} : Finset (Finset (Fin n))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hs'ne.symm, hsr]),
          Finset.card_insert_of_notMem (by simp [hs'r]), Finset.card_singleton]
      have := Finset.card_le_card hsub3
      omega
    have hRestCard : Rest.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      rcases hRest_mem t₁ ht₁ with ⟨ht₁T, _, _⟩
      rcases hRest_mem t₂ ht₂ with ⟨ht₂T, ht₂1, ht₂2⟩
      rcases hother t₂ ht₂T ht₂1 ht₂2 with ⟨s, hst, hsR⟩
      rcases htwo t₂ ht₂T s hst hsR with ⟨s', hs't, hs'R, hs'ne⟩
      have hs₁ : s ∈ t₁ := hrest t₁ ht₁ s hsR
      have hs'₁ : s' ∈ t₁ := hrest t₁ ht₁ s' hs'R
      have hunion : ∀ t ∈ T', s ∈ t → s' ∈ t → triVerts t = s ∪ s' := by
        intro t ht hst' hs't'
        have hsubU : s ∪ s' ⊆ triVerts t :=
          Finset.union_subset (edge_subset_triVerts hst') (edge_subset_triVerts hs't')
        have hsc : s.card = 2 := support_edge_card hsub (Finset.mem_sdiff.mp hsR).1
        have hs'c : s'.card = 2 := support_edge_card hsub (Finset.mem_sdiff.mp hs'R).1
        have hU3 : 3 ≤ (s ∪ s').card := by
          by_contra hlt
          push Not at hlt
          have hs_eq : s = s ∪ s' :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
          have hs'_sub : s' ⊆ s := by
            have := Finset.subset_union_right (s₁ := s) (s₂ := s')
            rw [← hs_eq] at this
            exact this
          exact hs'ne (Finset.eq_of_subset_of_card_le hs'_sub (by omega))
        exact (Finset.eq_of_subset_of_card_le hsubU (by have := triVerts_card hsub ht; omega)).symm
      exact triangle_eq_of_triVerts_eq hsub ht₁T ht₂T
        ((hunion t₁ ht₁T hs₁ hs'₁).trans (hunion t₂ ht₂T hst hs't).symm)
    -- |T'| ≤ |Rest| + 2 ≤ 3
    have h1 : Rest.card = ((T'.erase (triangleEdges u v a)).erase (triangleEdges u v b)).card := rfl
    have h2 := Finset.pred_card_le_card_erase (s := T'.erase (triangleEdges u v a))
      (a := triangleEdges u v b)
    have h3 := Finset.pred_card_le_card_erase (s := T') (a := triangleEdges u v a)
    omega


/-! ### Strict inequality, Fano exclusion, and combination with Bloque C1 -/

/-- If some support edge lies in at least two triangles of `T'`, then the support has at least
5 edges. -/
lemma five_le_support_of_degree_ge_two {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G)
    {e : Finset (Fin n)} (heE : e ∈ hypergraphSupport T')
    (hdeg2 : 1 < (T'.filter (fun T ↦ e ∈ T)).card) :
    5 ≤ (hypergraphSupport T').card := by
  classical
  rcases Finset.one_lt_card.mp hdeg2 with ⟨t₁, ht₁, t₂, ht₂, hne⟩
  have ht₁' := Finset.mem_filter.mp ht₁
  have ht₂' := Finset.mem_filter.mp ht₂
  rcases exists_two_triangles_config hsub ht₁'.1 ht₂'.1 hne ht₁'.2 ht₂'.2 with
    ⟨u, v, a, b, huv, hab, hau, hav, hbu, hbv, rfl, ht₁eq, ht₂eq⟩
  let E0 : Finset (Finset (Fin n)) := {{u, v}, {u, a}, {v, a}, {u, b}, {v, b}}
  have hE0 : E0 ⊆ hypergraphSupport T' := by
    intro x hx
    simp only [E0, Finset.mem_insert, Finset.mem_singleton] at hx
    have h1 : triangleEdges u v a ⊆ hypergraphSupport T' := by
      rw [← ht₁eq]; exact triangle_subset_support ht₁'.1
    have h2 : triangleEdges u v b ⊆ hypergraphSupport T' := by
      rw [← ht₂eq]; exact triangle_subset_support ht₂'.1
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h1 (by simp [triangleEdges])
    · exact h1 (by simp [triangleEdges])
    · exact h1 (by simp [triangleEdges])
    · exact h2 (by simp [triangleEdges])
    · exact h2 (by simp [triangleEdges])
  have hE0card : E0.card = 5 := by
      have d1 : ({u, v} : Finset (Fin n)) ≠ {u, a} := by
        intro h; have : v ∈ ({u, a} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h' 
        · exact huv h'.symm
        · exact hav h'.symm
      have d2 : ({u, v} : Finset (Fin n)) ≠ {v, a} := by
        intro h; have : u ∈ ({v, a} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact huv h'
        · exact hau h'.symm
      have d3 : ({u, v} : Finset (Fin n)) ≠ {u, b} := by
        intro h; have : v ∈ ({u, b} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact huv h'.symm
        · exact hbv h'.symm
      have d4 : ({u, v} : Finset (Fin n)) ≠ {v, b} := by
        intro h; have : u ∈ ({v, b} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact huv h'
        · exact hbu h'.symm
      have d5 : ({u, a} : Finset (Fin n)) ≠ {v, a} := by
        intro h; have : u ∈ ({v, a} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact huv h'
        · exact hau h'.symm
      have d6 : ({u, a} : Finset (Fin n)) ≠ {u, b} := by
        intro h; have : a ∈ ({u, b} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hau h'
        · exact hab h'
      have d7 : ({u, a} : Finset (Fin n)) ≠ {v, b} := by
        intro h; have : u ∈ ({v, b} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact huv h'
        · exact hbu h'.symm
      have d8 : ({v, a} : Finset (Fin n)) ≠ {u, b} := by
        intro h; have : v ∈ ({u, b} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact huv h'.symm
        · exact hbv h'.symm
      have d9 : ({v, a} : Finset (Fin n)) ≠ {v, b} := by
        intro h; have : a ∈ ({v, b} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hav h'
        · exact hab h'
      have d10 : ({u, b} : Finset (Fin n)) ≠ {v, b} := by
        intro h; have : u ∈ ({v, b} : Finset (Fin n)) := h ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact huv h'
        · exact hbu h'.symm
      simp only [E0]
      rw [Finset.card_insert_of_notMem (by simp [d1, d2, d3, d4]),
        Finset.card_insert_of_notMem (by simp [d5, d6, d7]),
        Finset.card_insert_of_notMem (by simp [d8, d9]),
        Finset.card_insert_of_notMem (by simp [d10]), Finset.card_singleton]
  have := Finset.card_le_card hE0
  omega

/-- **Strict inequality.** Any nonempty subhypergraph of an edge–triangle hypergraph that uses at
most 7 graph edges has strictly fewer triangles than edges. -/
theorem card_lt_support_of_support_le_seven {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G)
    (hne : T'.Nonempty) (hE : (hypergraphSupport T').card ≤ 7) :
    T'.card < (hypergraphSupport T').card := by
  classical
  by_cases hdeg : ∀ e ∈ hypergraphSupport T', (T'.filter (fun T ↦ e ∈ T)).card ≤ 1
  · have h3 := three_mul_card_le_of_degree_le_one hsub hdeg
    -- a nonempty T' contains a triangle, which has 3 edges, so |E| ≥ 3
    rcases hne with ⟨t, ht⟩
    have htc : t.card = 3 := triangleHypergraph_three_uniform G t (hsub ht)
    have hsubE : t ⊆ hypergraphSupport T' := triangle_subset_support ht
    have h3E := Finset.card_le_card hsubE
    omega
  · push Not at hdeg
    rcases hdeg with ⟨e, heE, hdeg2⟩
    have h5 := five_le_support_of_degree_ge_two hsub heE hdeg2
    have h4 := card_triangles_le_four_of_card_edges_le_seven hsub hE
    omega

/-- **Fano exclusion.** No subhypergraph of an edge–triangle hypergraph has 7 triangles on
7 edges. -/
theorem no_fano_subhypergraph_in_triangleHypergraph {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G)
    (hE : (hypergraphSupport T').card = 7) : T'.card ≠ 7 := by
  intro h7
  have hne : T'.Nonempty := Finset.card_pos.mp (by omega)
  have := card_lt_support_of_support_le_seven hsub hne (by omega)
  omega

/-- **Punctured-Fano exclusion.** No subhypergraph of an edge–triangle hypergraph has at least
5 triangles on at most 7 edges (this covers `F₇` and `F₇ - e`). -/
theorem no_punctured_fano_subhypergraph_in_triangleHypergraph {G : SimpleGraph (Fin n)}
    {T' : Finset (Finset (Finset (Fin n)))} (hsub : T' ⊆ triangleHypergraph G)
    (hE : (hypergraphSupport T').card ≤ 7) : ¬ 5 ≤ T'.card := by
  intro h5
  have := card_triangles_le_four_of_card_edges_le_seven hsub hE
  omega

/-- **C1 + C2.** If `G` has at most 3 triangles through every edge and is not
triangle-2-colorable, then it contains a nonempty, minimally non-2-colorable, 3-regular triangle
core `T'` with `|T'| = |V(T')|` and at least 8 active graph edges. -/
theorem eight_le_support_of_min_non_two_colorable_triangle_core {G : SimpleGraph (Fin n)}
    (hdeg3 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 3)
    (hnot : ¬ GraphTriangleTwoColorable G) :
    ∃ T' ⊆ triangleHypergraph G, T'.Nonempty ∧ HypergraphMinNonTwoColorable T' ∧
      T'.card = (hypergraphSupport T').card ∧
      (∀ e ∈ hypergraphSupport T', (T'.filter (fun T ↦ e ∈ T)).card = 3) ∧
      8 ≤ (hypergraphSupport T').card ∧ 8 ≤ T'.card := by
  rcases exists_three_regular_triangle_core_of_not_two_colorable G hdeg3 hnot with
    ⟨T', hsub, hne, hmin, hcard, hreg⟩
  refine ⟨T', hsub, hne, hmin, hcard, fun e he ↦ (hreg e he).1, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have := card_lt_support_of_support_le_seven hsub hne (by omega)
    omega
  · by_contra hlt
    push Not at hlt
    have := card_lt_support_of_support_le_seven hsub hne (by omega)
    omega


end MathLean.Erdos151.C2
