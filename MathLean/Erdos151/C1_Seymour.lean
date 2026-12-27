module

public import MathLean.Erdos151
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fase C, Bloque C1: Seymour's reduction for minimally non-2-colorable hypergraphs

Elementary linear-algebra proof (over `ℚ`) of Seymour's theorem (1974): every finite
hypergraph that is minimally non-2-colorable satisfies `|V(H)| ≤ |E(H)|`.
Corollaries: a minimally non-2-colorable 3-uniform hypergraph of maximum degree `≤ 3` is
3-regular with `|V| = |E|`; and any graph with `≤ 3` triangles per edge whose triangles
cannot be properly 2-colored on the edges contains a nonempty 3-regular "triangle core".

Convention: as usual for 2-colorability of hypergraphs, empty hyperedges are excluded
(an empty hyperedge is never properly 2-colored, which would make the statement false);
`TriangleHypergraph` below never has empty edges since every triangle has 3 edges.
-/

@[expose] public section

namespace MathLean.Erdos151.C1

open MathLean.Erdos151 Finset

/-! ### Hypergraphs as finite sets of finite edges -/

variable {α : Type*} [DecidableEq α]

/-- A hypergraph (set of edges) is 2-colorable if some 2-coloring of its vertices meets every
edge in both colors. -/
def HypergraphTwoColorable (H : Finset (Finset α)) : Prop :=
  ∃ c : α → Bool, ∀ e ∈ H, (∃ u ∈ e, c u = true) ∧ (∃ v ∈ e, c v = false)

/-- Minimally non-2-colorable: not 2-colorable, but deleting any edge makes it 2-colorable. -/
def HypergraphMinNonTwoColorable (H : Finset (Finset α)) : Prop :=
  ¬ HypergraphTwoColorable H ∧ ∀ e ∈ H, HypergraphTwoColorable (H.erase e)

/-- The set of vertices lying in at least one edge. -/
def hypergraphSupport (H : Finset (Finset α)) : Finset α := H.biUnion id

lemma mem_hypergraphSupport {H : Finset (Finset α)} {v : α} :
    v ∈ hypergraphSupport H ↔ ∃ e ∈ H, v ∈ e := by
  simp [hypergraphSupport]

/-- 2-colorability is inherited by subhypergraphs. -/
lemma HypergraphTwoColorable.mono {H H' : Finset (Finset α)} (h : HypergraphTwoColorable H)
    (hsub : H' ⊆ H) : HypergraphTwoColorable H' := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, fun e he ↦ hc e (hsub he)⟩

/-- Minimality in the "every proper subhypergraph" form. -/
lemma HypergraphMinNonTwoColorable.proper_subset {H : Finset (Finset α)}
    (hmin : HypergraphMinNonTwoColorable H) {H' : Finset (Finset α)} (hsub : H' ⊂ H) :
    HypergraphTwoColorable H' := by
  rcases Finset.exists_of_ssubset hsub with ⟨e, he, he'⟩
  exact (hmin.2 e he).mono (fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ he' (h ▸ hx), hsub.1 hx⟩)

/-- Every finite non-2-colorable hypergraph contains a minimally non-2-colorable
subhypergraph. -/
lemma exists_min_non_two_colorable_subset {H : Finset (Finset α)}
    (hH : ¬ HypergraphTwoColorable H) :
    ∃ H' ⊆ H, HypergraphMinNonTwoColorable H' := by
  classical
  let P : Finset (Finset (Finset α)) := H.powerset.filter (fun K ↦ ¬ HypergraphTwoColorable K)
  have hP : P.Nonempty := ⟨H, by simp [P, hH]⟩
  rcases P.exists_min_image Finset.card hP with ⟨H', hH'P, hmincard⟩
  have hH'sub : H' ⊆ H := Finset.mem_powerset.mp (Finset.mem_filter.mp hH'P).1
  have hH'not : ¬ HypergraphTwoColorable H' := (Finset.mem_filter.mp hH'P).2
  refine ⟨H', hH'sub, hH'not, ?_⟩
  intro e he
  by_contra hne
  have hmem : H'.erase e ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨(Finset.erase_subset e H').trans hH'sub, hne⟩
  have := hmincard _ hmem
  rw [Finset.card_erase_of_mem he] at this
  have := Finset.card_pos.mpr ⟨e, he⟩
  omega

/-! ### Seymour's theorem -/

/-- **Seymour (1974).** If `H` is a finite, minimally non-2-colorable hypergraph with no empty
edge, then `|V(H)| ≤ |E(H)|`. -/
theorem seymour_card_le_of_min_non_two_colorable {H : Finset (Finset α)}
    (hmin : HypergraphMinNonTwoColorable H) (hne : ∀ e ∈ H, e.Nonempty) :
    (hypergraphSupport H).card ≤ H.card := by
  classical
  by_contra hlt
  push Not at hlt
  let V := hypergraphSupport H
  -- incidence map
  let L : (V → ℚ) →ₗ[ℚ] (↥H → ℚ) :=
    { toFun := fun x e ↦ ∑ v : V, if (v : α) ∈ (e : Finset α) then x v else 0
      map_add' := by
        intro x y; funext e
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun v _ ↦ ?_)
        split_ifs <;> simp
      map_smul' := by
        intro r x; funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ ↦ ?_)
        split_ifs <;> simp }
  have hdim : Module.finrank ℚ (↥H → ℚ) < Module.finrank ℚ (V → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    exact hlt
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨x, hxker, hx0⟩
  have hLx : ∀ e : ↥H, ∑ v : V, (if (v : α) ∈ (e : Finset α) then x v else 0) = 0 := by
    intro e
    have := LinearMap.mem_ker.mp hxker
    exact congrFun this e
  -- nonzero support of x
  let S : Finset α := V.filter (fun v ↦ ∃ hv : v ∈ V, x ⟨v, hv⟩ ≠ 0)
  have hSV : S ⊆ V := Finset.filter_subset _ _
  have hS_ne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    apply hx0
    funext v
    by_contra hv
    have : (v : α) ∈ S := Finset.mem_filter.mpr ⟨v.2, v.2, by simpa using hv⟩
    rw [hS] at this
    exact Finset.notMem_empty _ this
  -- some edge meets S
  rcases hS_ne with ⟨v0, hv0⟩
  rcases mem_hypergraphSupport.mp (hSV hv0) with ⟨e0, he0, _⟩
  -- but we need an edge meeting S; v0 itself lies in some edge
  let H0 : Finset (Finset α) := H.filter (fun e ↦ Disjoint e S)
  have hH0_sub : H0 ⊂ H := by
    rcases mem_hypergraphSupport.mp (hSV hv0) with ⟨e1, he1, hv0e1⟩
    refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ?_
    refine ⟨e1, he1, ?_⟩
    simp only [H0, Finset.mem_filter, not_and]
    intro _
    rw [Finset.not_disjoint_iff]
    exact ⟨v0, hv0e1, hv0⟩
  rcases hmin.proper_subset hH0_sub with ⟨c0, hc0⟩
  -- value of x on α
  let xv : α → ℚ := fun v ↦ if hv : v ∈ V then x ⟨v, hv⟩ else 0
  have hxv : ∀ v : V, xv v = x v := by
    intro v; simp [xv, v.2]
  have hS_iff : ∀ v, v ∈ S ↔ v ∈ V ∧ xv v ≠ 0 := by
    intro v
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hv', hne⟩; exact ⟨hv, by simpa [xv, hv'] using hne⟩
    · rintro ⟨hv, hne⟩; exact ⟨hv, hv, by simpa [xv, hv] using hne⟩
  let c : α → Bool := fun v ↦ if v ∈ S then decide (0 < xv v) else c0 v
  apply hmin.1
  refine ⟨c, ?_⟩
  intro e he
  by_cases hdisj : Disjoint e S
  · -- colored by c0
    have he0' : e ∈ H0 := Finset.mem_filter.mpr ⟨he, hdisj⟩
    rcases hc0 e he0' with ⟨⟨u, hu, hcu⟩, ⟨w, hw, hcw⟩⟩
    have huS : u ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj hu h
    have hwS : w ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj hw h
    exact ⟨⟨u, hu, by simp [c, huS, hcu]⟩, ⟨w, hw, by simp [c, hwS, hcw]⟩⟩
  · -- e meets S: the signed sum over e ∩ S vanishes with a nonzero term
    have hsum : ∑ v ∈ e, xv v = 0 := by
      have h1 := hLx ⟨e, he⟩
      have h2 : ∑ v : V, (if (v : α) ∈ e then x v else 0) =
          ∑ v ∈ V, (if v ∈ e then xv v else 0) := by
        rw [← Finset.sum_coe_sort V]
        refine Finset.sum_congr rfl (fun v _ ↦ ?_)
        rw [hxv]
      rw [h2, ← Finset.sum_filter] at h1
      have h3 : ∑ v ∈ V.filter (fun v ↦ v ∈ e), xv v = ∑ v ∈ e, xv v := by
        congr 1
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro hv
          refine ⟨?_, hv⟩
          rcases hne e he with ⟨w, hw⟩
          -- v ∈ e ⊆ V
          exact mem_hypergraphSupport.mpr ⟨e, he, hv⟩
      rw [h3] at h1
      exact h1
    have hsumS : ∑ v ∈ e.filter (fun v ↦ v ∈ S), xv v = 0 := by
      rw [← hsum]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v hv hv'
      have hvS : v ∉ S := fun h ↦ hv' (Finset.mem_filter.mpr ⟨hv, h⟩)
      by_contra hne0
      exact hvS ((hS_iff v).mpr ⟨mem_hypergraphSupport.mpr ⟨e, he, hv⟩, hne0⟩)
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨u, hue, huS⟩
    have hu_mem : u ∈ e.filter (fun v ↦ v ∈ S) := Finset.mem_filter.mpr ⟨hue, huS⟩
    have hu_ne : xv u ≠ 0 := ((hS_iff u).mp huS).2
    -- both signs occur
    have hpos : ∃ p ∈ e.filter (fun v ↦ v ∈ S), 0 < xv p := by
      by_contra hno
      push Not at hno
      have hneg : ∀ p ∈ e.filter (fun v ↦ v ∈ S), xv p ≤ 0 := hno
      have hlt : ∑ p ∈ e.filter (fun v ↦ v ∈ S), xv p < 0 := by
        apply Finset.sum_neg
        · intro p hp
          exact lt_of_le_of_ne (hneg p hp) (fun h ↦ ((hS_iff p).mp (Finset.mem_filter.mp hp).2).2 h)
        · exact ⟨u, hu_mem⟩
      linarith
    have hneg : ∃ q ∈ e.filter (fun v ↦ v ∈ S), xv q < 0 := by
      by_contra hno
      push Not at hno
      have hlt : 0 < ∑ p ∈ e.filter (fun v ↦ v ∈ S), xv p := by
        apply Finset.sum_pos
        · intro p hp
          exact lt_of_le_of_ne (hno p hp) (fun h ↦ ((hS_iff p).mp (Finset.mem_filter.mp hp).2).2 h.symm)
        · exact ⟨u, hu_mem⟩
      linarith
    rcases hpos with ⟨p, hp, hppos⟩
    rcases hneg with ⟨q, hq, hqneg⟩
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    refine ⟨⟨p, hp'.1, ?_⟩, ⟨q, hq'.1, ?_⟩⟩
    · simp [c, hp'.2, hppos]
    · simp [c, hq'.2, not_lt.mpr hqneg.le]

/-! ### Double counting and the 3-regular corollary -/

/-- Handshaking: the sum of degrees over the support equals the sum of edge sizes. -/
lemma sum_degree_eq_sum_card (H : Finset (Finset α)) (hsub : ∀ e ∈ H, e ⊆ hypergraphSupport H) :
    ∑ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = ∑ e ∈ H, e.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e he ↦ ?_)
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub e he h, h⟩⟩

lemma edge_subset_support {H : Finset (Finset α)} {e : Finset α} (he : e ∈ H) :
    e ⊆ hypergraphSupport H := fun v hv ↦ mem_hypergraphSupport.mpr ⟨e, he, hv⟩

/-- **Corollary.** A minimally non-2-colorable 3-uniform hypergraph with maximum degree at most
3 has `|E| = |V|` and is 3-regular. -/
theorem min_non_two_colorable_three_regular {H : Finset (Finset α)}
    (hmin : HypergraphMinNonTwoColorable H)
    (h3 : ∀ e ∈ H, e.card = 3)
    (hdeg : ∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card ≤ 3) :
    H.card = (hypergraphSupport H).card ∧
      ∀ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card = 3 := by
  classical
  have hsey := seymour_card_le_of_min_non_two_colorable hmin
    (fun e he ↦ Finset.card_pos.mp (by rw [h3 e he]; omega))
  have hcount := sum_degree_eq_sum_card H (fun e he ↦ edge_subset_support he)
  have hsum_edges : ∑ e ∈ H, e.card = 3 * H.card := by
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_deg : ∑ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card ≤
      3 * (hypergraphSupport H).card := by
    calc ∑ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card
        ≤ ∑ _v ∈ hypergraphSupport H, 3 := Finset.sum_le_sum hdeg
      _ = 3 * (hypergraphSupport H).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : H.card = (hypergraphSupport H).card := by omega
  refine ⟨hcard, ?_⟩
  have heq : ∑ v ∈ hypergraphSupport H, (H.filter (fun e ↦ v ∈ e)).card =
      ∑ _v ∈ hypergraphSupport H, 3 := by
    rw [hcount, hsum_edges, Finset.sum_const, smul_eq_mul, mul_comm, hcard]
  exact (Finset.sum_eq_sum_iff_of_le hdeg).mp heq

/-! ### The edge–triangle hypergraph of a finite simple graph -/

/-- The three edges of the triangle on `a, b, c`. -/
def triangleEdges (a b c : Fin n) : Finset (Finset (Fin n)) := {{a, b}, {a, c}, {b, c}}

/-- The edge–triangle hypergraph of `G`: vertices are the 2-element sets (edges of `G`),
edges are the triples of edges of the triangles of `G`. -/
noncomputable def triangleHypergraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Finset (Finset (Fin n))) :=
  letI := Classical.decRel G.Adj
  (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ : Finset (Fin n))).filter
    (fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)).image
    (fun t ↦ triangleEdges t.1 t.2.1 t.2.2)

lemma mem_triangleHypergraph {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Finset (Fin n))} :
    T ∈ triangleHypergraph G ↔
      ∃ a b c : Fin n, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ T = triangleEdges a b c := by
  classical
  simp only [triangleHypergraph, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨hab, hac, hbc⟩, rfl⟩
    exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  · rintro ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact ⟨⟨a, b, c⟩, ⟨hab, hac, hbc⟩, rfl⟩

/-- "`G` is triangle-2-colorable" in the sense of the conclusion of `TriangleTwoColorableLe3`:
some subgraph `F ≤ G` is triangle-free and contains an edge of every triangle of `G`. -/
def GraphTriangleTwoColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ a b c : Fin n, G.Adj a b → G.Adj a c → G.Adj b c →
      F.Adj a b ∨ F.Adj a c ∨ F.Adj b c

/-- `TriangleTwoColorableLe3` says exactly: every `G` with `≤ 3` triangles per edge is
triangle-2-colorable in the sense of `GraphTriangleTwoColorable`. -/
theorem triangleTwoColorableLe3_iff :
    TriangleTwoColorableLe3 ↔
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
        (∀ u v : Fin m, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 3) →
        GraphTriangleTwoColorable G :=
  Iff.rfl

/-- The edge–triangle hypergraph is 2-colorable iff `G` is triangle-2-colorable. -/
theorem hypergraphTwoColorable_triangleHypergraph_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    HypergraphTwoColorable (triangleHypergraph G) ↔ GraphTriangleTwoColorable G := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let F : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ G.Adj u v ∧ c {u, v} = true
        symm := ⟨fun u v ⟨h, hc'⟩ ↦ ⟨h.symm, by rwa [Finset.pair_comm]⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
    refine ⟨F, fun u v h ↦ h.1, ?_, ?_⟩
    · intro t ht
      rcases Finset.card_eq_three.mp ht.card_eq with ⟨a, b, d, hab, had, hbd, rfl⟩
      have h1 := ht.isClique (by simp) (by simp) hab
      have h2 := ht.isClique (by simp) (by simp) had
      have h3 := ht.isClique (by simp) (by simp) hbd
      have hT : triangleEdges a b d ∈ triangleHypergraph G :=
        mem_triangleHypergraph.mpr ⟨a, b, d, h1.1, h2.1, h3.1, rfl⟩
      rcases (hc _ hT).2 with ⟨e, he, hce⟩
      simp only [triangleEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Bool.false_ne_true (hce.symm.trans h1.2)
      · exact Bool.false_ne_true (hce.symm.trans h2.2)
      · exact Bool.false_ne_true (hce.symm.trans h3.2)
    · intro a b d hab hac hbd
      have hT : triangleEdges a b d ∈ triangleHypergraph G :=
        mem_triangleHypergraph.mpr ⟨a, b, d, hab, hac, hbd, rfl⟩
      rcases (hc _ hT).1 with ⟨e, he, hce⟩
      simp only [triangleEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inl ⟨hab, hce⟩
      · exact Or.inr (Or.inl ⟨hac, hce⟩)
      · exact Or.inr (Or.inr ⟨hbd, hce⟩)
  · rintro ⟨F, hFG, hFtf, hFhit⟩
    let c : Finset (Fin n) → Bool := fun e ↦ decide (∃ u ∈ e, ∃ v ∈ e, F.Adj u v)
    have hc_pair : ∀ u v : Fin n, c {u, v} = true ↔ F.Adj u v := by
      intro u v
      simp only [c, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, y, hy, hxy⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd hxy (F.loopless.irrefl _)
        · exact hxy
        · exact hxy.symm
        · exact absurd hxy (F.loopless.irrefl _)
      · intro h; exact ⟨u, by simp, v, by simp, h⟩
    have hc_pair_false : ∀ u v : Fin n, c {u, v} = false ↔ ¬ F.Adj u v := by
      intro u v; rw [← hc_pair]; cases c {u, v} <;> simp
    refine ⟨c, ?_⟩
    intro T hT
    rcases mem_triangleHypergraph.mp hT with ⟨a, b, d, hab, hac, hbd, rfl⟩
    constructor
    · rcases hFhit a b d hab hac hbd with h | h | h
      · exact ⟨{a, b}, by simp [triangleEdges], (hc_pair a b).mpr h⟩
      · exact ⟨{a, d}, by simp [triangleEdges], (hc_pair a d).mpr h⟩
      · exact ⟨{b, d}, by simp [triangleEdges], (hc_pair b d).mpr h⟩
    · -- F is triangle-free, so some edge of the triangle is missing in F
      by_contra hno
      push Not at hno
      have h1 : F.Adj a b := (hc_pair a b).mp (by
        have := hno {a, b} (by simp [triangleEdges]); simpa using this)
      have h2 : F.Adj a d := (hc_pair a d).mp (by
        have := hno {a, d} (by simp [triangleEdges]); simpa using this)
      have h3 : F.Adj b d := (hc_pair b d).mp (by
        have := hno {b, d} (by simp [triangleEdges]); simpa using this)
      apply hFtf {a, b, d}
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact h1
        · exact h2
        · exact h1.symm
        · exact absurd rfl hxy
        · exact h3
        · exact h2.symm
        · exact h3.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
          Finset.card_insert_of_notMem (by simp [hbd.ne]), Finset.card_singleton]

/-- Every edge–triangle of the triangle hypergraph has exactly 3 edges. -/
lemma card_triangleEdges {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (triangleEdges a b c).card = 3 := by
  have h1 : ({a, b} : Finset (Fin n)) ≠ {a, c} := by
    intro h
    have : b ∈ ({a, c} : Finset (Fin n)) := h ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'
    · exact hab h'.symm
    · exact hbc h'
  have h2 : ({a, b} : Finset (Fin n)) ≠ {b, c} := by
    intro h
    have : a ∈ ({b, c} : Finset (Fin n)) := h ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'
    · exact hab h'
    · exact hac h'
  have h3 : ({a, c} : Finset (Fin n)) ≠ {b, c} := by
    intro h
    have : a ∈ ({b, c} : Finset (Fin n)) := h ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'
    · exact hab h'
    · exact hac h'
  simp [triangleEdges, h1, h2, h3]

lemma triangleHypergraph_three_uniform {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ T ∈ triangleHypergraph G, T.card = 3 := by
  intro T hT
  rcases mem_triangleHypergraph.mp hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact card_triangleEdges hab.ne hac.ne hbc.ne

lemma pair_card_two {x y : Fin n} (h : x ≠ y) : ({x, y} : Finset (Fin n)).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [h]), Finset.card_singleton]

lemma mem_triangleEdges_iff {a b c : Fin n} {e : Finset (Fin n)} :
    e ∈ triangleEdges a b c ↔ e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
  simp [triangleEdges]

/-- The vertices of the three edges of a triangle are exactly its three vertices. -/
lemma biUnion_triangleEdges {a b c : Fin n} :
    (triangleEdges a b c).biUnion id = {a, b, c} := by
  ext w
  simp only [triangleEdges, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id]
  constructor
  · rintro ⟨e, (rfl | rfl | rfl), hw⟩ <;> simp only [Finset.mem_insert,
      Finset.mem_singleton] at hw <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact ⟨{w, b}, Or.inl rfl, by simp⟩
    · exact ⟨{a, w}, Or.inl rfl, by simp⟩
    · exact ⟨{a, w}, Or.inr (Or.inl rfl), by simp⟩

/-- Any two distinct vertices of a triangle of `G` are adjacent. -/
lemma adj_of_mem_triangle {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) {x y : Fin n}
    (hx : x ∈ ({a, b, c} : Finset (Fin n))) (hy : y ∈ ({a, b, c} : Finset (Fin n)))
    (hxy : x ≠ y) : G.Adj x y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy

/-- If `u, v, w` are three distinct vertices of the triangle `a, b, c`, then the edges of the
triangle on `u, v, w` are the edges of the triangle on `a, b, c`. -/
lemma triangleEdges_eq_of_vertices {a b c u v w : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u ∈ ({a, b, c} : Finset (Fin n))) (hv : v ∈ ({a, b, c} : Finset (Fin n)))
    (hw : w ∈ ({a, b, c} : Finset (Fin n))) :
    triangleEdges u v w = triangleEdges a b c := by
  have hsub : ({u, v, w} : Finset (Fin n)) ⊆ {a, b, c} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc1 : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem
      (by simp [hbc]), Finset.card_singleton]
  have hc2 : ({u, v, w} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_insert_of_notMem
      (by simp [hvw]), Finset.card_singleton]
  have hverts : ({u, v, w} : Finset (Fin n)) = {a, b, c} :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hsubE : triangleEdges u v w ⊆ triangleEdges a b c := by
    intro e he
    have hcard_e : e.card = 2 := by
      rcases mem_triangleEdges_iff.mp he with rfl | rfl | rfl
      · exact pair_card_two huv
      · exact pair_card_two huw
      · exact pair_card_two hvw
    have he_sub : e ⊆ ({a, b, c} : Finset (Fin n)) := by
      intro x hx
      rw [← hverts]
      rcases mem_triangleEdges_iff.mp he with rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
    -- a 2-subset of the 3-set {a,b,c} is one of its three pairs
    have hpair : e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
      by_cases ha : a ∈ e <;> by_cases hb : b ∈ e <;> by_cases hc : c ∈ e
      · exfalso
        have hsub3 : ({a, b, c} : Finset (Fin n)) ⊆ e := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have := Finset.card_le_card hsub3
        omega
      · left; symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [pair_card_two hab]; omega
      · right; left; symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [pair_card_two hac]; omega
      · exfalso
        have hsub1 : e ⊆ ({a} : Finset (Fin n)) := by
          intro x hx
          have := he_sub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with h | h | h
          · exact h
          · exact absurd (h ▸ hx) hb
          · exact absurd (h ▸ hx) hc
        have := Finset.card_le_card hsub1
        rw [Finset.card_singleton] at this
        omega
      · right; right; symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [pair_card_two hbc]; omega
      · exfalso
        have hsub1 : e ⊆ ({b} : Finset (Fin n)) := by
          intro x hx
          have := he_sub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with h | h | h
          · exact absurd (h ▸ hx) ha
          · exact h
          · exact absurd (h ▸ hx) hc
        have := Finset.card_le_card hsub1
        rw [Finset.card_singleton] at this
        omega
      · exfalso
        have hsub1 : e ⊆ ({c} : Finset (Fin n)) := by
          intro x hx
          have := he_sub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with h | h | h
          · exact absurd (h ▸ hx) ha
          · exact absurd (h ▸ hx) hb
          · exact h
        have := Finset.card_le_card hsub1
        rw [Finset.card_singleton] at this
        omega
      · exfalso
        have hempty : e = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have := he_sub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · exact ha (h ▸ hx)
          · exact hb (h ▸ hx)
          · exact hc (h ▸ hx)
        rw [hempty, Finset.card_empty] at hcard_e
        omega
    rcases hpair with rfl | rfl | rfl <;> simp [triangleEdges]
  have hcardA : (triangleEdges a b c).card = 3 := card_triangleEdges hab hac hbc
  have hcardU : (triangleEdges u v w).card = 3 := card_triangleEdges huv huw hvw
  exact Finset.eq_of_subset_of_card_le hsubE (by omega)

/-- Triangles of `G` through the edge `{u, v}` are in bijection with the common neighbors. -/
lemma card_triangles_through_edge {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : G.Adj u v) :
    ((triangleHypergraph G).filter (fun T ↦ ({u, v} : Finset (Fin n)) ∈ T)).card =
      (commonNeighborsFinset G u v).card := by
  classical
  symm
  refine Finset.card_bij (fun w _ ↦ triangleEdges u v w) ?_ ?_ ?_
  · intro w hw
    have hw' : G.Adj u w ∧ G.Adj v w := by simpa [commonNeighborsFinset] using hw
    refine Finset.mem_filter.mpr ⟨mem_triangleHypergraph.mpr ⟨u, v, w, huv, hw'.1, hw'.2, rfl⟩, ?_⟩
    simp [triangleEdges]
  · intro w1 h1 w2 h2 heq
    have hw1' : G.Adj u w1 ∧ G.Adj v w1 := by simpa [commonNeighborsFinset] using h1
    have hU : ({u, v, w1} : Finset (Fin n)) = {u, v, w2} := by
      rw [← biUnion_triangleEdges (a := u) (b := v) (c := w1),
        ← biUnion_triangleEdges (a := u) (b := v) (c := w2), heq]
    have : w1 ∈ ({u, v, w2} : Finset (Fin n)) := hU ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h hw1'.1.ne.symm
    · exact absurd h hw1'.2.ne.symm
    · exact h
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTmem, huvT⟩
    rcases mem_triangleHypergraph.mp hTmem with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hpair_sub : ({u, v} : Finset (Fin n)) ⊆ {a, b, c} := by
      intro x hx
      rw [← biUnion_triangleEdges]
      exact Finset.mem_biUnion.mpr ⟨_, huvT, hx⟩
    have hcabc : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_insert_of_notMem
        (by simp [hbc.ne]), Finset.card_singleton]
    have hdiff : (({a, b, c} : Finset (Fin n)) \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, hcabc, pair_card_two huv.ne]
    rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
    have hwmem : w ∈ ({a, b, c} : Finset (Fin n)) \ {u, v} := hw ▸ Finset.mem_singleton_self w
    have hw3 : w ∈ ({a, b, c} : Finset (Fin n)) := (Finset.mem_sdiff.mp hwmem).1
    have hwuv : w ∉ ({u, v} : Finset (Fin n)) := (Finset.mem_sdiff.mp hwmem).2
    have hwu : w ≠ u := fun h ↦ hwuv (by simp [h])
    have hwv : w ≠ v := fun h ↦ hwuv (by simp [h])
    have hu3 : u ∈ ({a, b, c} : Finset (Fin n)) := hpair_sub (by simp)
    have hv3 : v ∈ ({a, b, c} : Finset (Fin n)) := hpair_sub (by simp)
    have hT_eq : triangleEdges u v w = triangleEdges a b c :=
      triangleEdges_eq_of_vertices hab.ne hac.ne hbc.ne huv.ne hwu.symm hwv.symm hu3 hv3 hw3
    refine ⟨w, ?_, hT_eq⟩
    simp only [commonNeighborsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_of_mem_triangle hab hac hbc hu3 hw3 hwu.symm,
      adj_of_mem_triangle hab hac hbc hv3 hw3 hwv.symm⟩

/-- Every vertex of the triangle hypergraph is an edge of `G`. -/
lemma support_triangleHypergraph_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {e : Finset (Fin n)} (he : e ∈ hypergraphSupport (triangleHypergraph G)) :
    ∃ u v : Fin n, G.Adj u v ∧ e = {u, v} := by
  rcases mem_hypergraphSupport.mp he with ⟨T, hT, heT⟩
  rcases mem_triangleHypergraph.mp hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  simp only [triangleEdges, Finset.mem_insert, Finset.mem_singleton] at heT
  rcases heT with rfl | rfl | rfl
  · exact ⟨a, b, hab, rfl⟩
  · exact ⟨a, c, hac, rfl⟩
  · exact ⟨b, c, hbc, rfl⟩

/-- The degree in a subhypergraph is at most the degree in the triangle hypergraph. -/
lemma degree_sub_le {n : ℕ} {G : SimpleGraph (Fin n)} {T' : Finset (Finset (Finset (Fin n)))}
    (hsub : T' ⊆ triangleHypergraph G) (e : Finset (Fin n)) :
    (T'.filter (fun T ↦ e ∈ T)).card ≤
      ((triangleHypergraph G).filter (fun T ↦ e ∈ T)).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-- **Graph corollary of Seymour's reduction.** If `G` has at most 3 triangles through every
edge and is not triangle-2-colorable, then some nonempty subhypergraph `T'` of its
edge–triangle hypergraph is minimally non-2-colorable, satisfies `|T'| = |V(T')|`, and is
3-regular: every edge `e ∈ V(T')` lies in exactly 3 triangles of `T'` (hence in exactly 3
triangles of `G`). -/
theorem exists_three_regular_triangle_core_of_not_two_colorable {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hdeg3 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 3)
    (hnot : ¬ GraphTriangleTwoColorable G) :
    ∃ T' ⊆ triangleHypergraph G, T'.Nonempty ∧ HypergraphMinNonTwoColorable T' ∧
      T'.card = (hypergraphSupport T').card ∧
      ∀ e ∈ hypergraphSupport T',
        (T'.filter (fun T ↦ e ∈ T)).card = 3 ∧
        ∃ u v : Fin n, G.Adj u v ∧ e = {u, v} ∧ (commonNeighborsFinset G u v).card = 3 := by
  classical
  have hnotH : ¬ HypergraphTwoColorable (triangleHypergraph G) :=
    fun h ↦ hnot ((hypergraphTwoColorable_triangleHypergraph_iff G).mp h)
  rcases exists_min_non_two_colorable_subset hnotH with ⟨T', hsub, hmin⟩
  have h3u : ∀ T ∈ T', T.card = 3 := fun T hT ↦ triangleHypergraph_three_uniform G T (hsub hT)
  have hsuppG : ∀ e ∈ hypergraphSupport T', e ∈ hypergraphSupport (triangleHypergraph G) := by
    intro e he
    rcases mem_hypergraphSupport.mp he with ⟨T, hT, heT⟩
    exact mem_hypergraphSupport.mpr ⟨T, hsub hT, heT⟩
  have hdegle : ∀ e ∈ hypergraphSupport T', (T'.filter (fun T ↦ e ∈ T)).card ≤ 3 := by
    intro e he
    rcases support_triangleHypergraph_adj (hsuppG e he) with ⟨u, v, huv, rfl⟩
    exact (degree_sub_le hsub _).trans
      ((card_triangles_through_edge G huv).le.trans (hdeg3 u v huv))
  rcases min_non_two_colorable_three_regular hmin h3u hdegle with ⟨hcard, hreg⟩
  have hne : T'.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact hmin.1 ⟨fun _ ↦ true, fun e he ↦ absurd he (Finset.notMem_empty e)⟩
  refine ⟨T', hsub, hne, hmin, hcard, ?_⟩
  intro e he
  refine ⟨hreg e he, ?_⟩
  rcases support_triangleHypergraph_adj (hsuppG e he) with ⟨u, v, huv, rfl⟩
  refine ⟨u, v, huv, rfl, ?_⟩
  have h1 := hreg _ he
  have h2 := degree_sub_le hsub ({u, v} : Finset (Fin n))
  have h3 := (card_triangles_through_edge G huv).le
  have h4 := hdeg3 u v huv
  omega

/-- **Clean corollary.** If `G` has at most 3 triangles through every edge and every nonempty
minimally non-2-colorable subhypergraph of its edge–triangle hypergraph fails to be 3-regular
on its support (e.g. if every edge lies in at most 2 triangles, or if the edge–triangle
hypergraph has no nonempty 3-regular subhypergraph), then `G` is triangle-2-colorable. -/
theorem graphTriangleTwoColorable_of_no_three_regular_core {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hdeg3 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 3)
    (hcore : ∀ T' ⊆ triangleHypergraph G, T'.Nonempty → HypergraphMinNonTwoColorable T' →
      ¬ ∀ e ∈ hypergraphSupport T', (T'.filter (fun T ↦ e ∈ T)).card = 3) :
    GraphTriangleTwoColorable G := by
  by_contra hnot
  rcases exists_three_regular_triangle_core_of_not_two_colorable G hdeg3 hnot with
    ⟨T', hsub, hne, hmin, _, hreg⟩
  exact hcore T' hsub hne hmin (fun e he ↦ (hreg e he).1)

/-- **At most 2 triangles per edge** implies triangle-2-colorability (via Seymour's reduction;
the same conclusion was already proved directly in `erdos_151_of_edge_in_at_most_two_triangles`
at the level of clique transversals). -/
theorem graphTriangleTwoColorable_of_edge_in_at_most_two_triangles {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hdeg2 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 2) :
    GraphTriangleTwoColorable G := by
  classical
  apply graphTriangleTwoColorable_of_no_three_regular_core G
    (fun u v huv ↦ (hdeg2 u v huv).trans (by omega))
  intro T' hsub hne hmin hreg
  -- pick a support vertex
  have hsupp : (hypergraphSupport T').Nonempty := by
    rcases hne with ⟨T, hT⟩
    have hT3 : T.card = 3 := triangleHypergraph_three_uniform G T (hsub hT)
    rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨e, he⟩
    exact ⟨e, mem_hypergraphSupport.mpr ⟨T, hT, he⟩⟩
  rcases hsupp with ⟨e, he⟩
  have hsuppG : e ∈ hypergraphSupport (triangleHypergraph G) := by
    rcases mem_hypergraphSupport.mp he with ⟨T, hT, heT⟩
    exact mem_hypergraphSupport.mpr ⟨T, hsub hT, heT⟩
  rcases support_triangleHypergraph_adj hsuppG with ⟨u, v, huv, rfl⟩
  have h1 := hreg _ he
  have h2 := degree_sub_le hsub ({u, v} : Finset (Fin n))
  have h3 := (card_triangles_through_edge G huv).le
  have h4 := hdeg2 u v huv
  omega

end MathLean.Erdos151.C1
