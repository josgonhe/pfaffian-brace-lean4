module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Erdős Problem #151

Statement (Erdős–Gallai [Er88], Erdős–Gallai–Tuza [EGT92, Problem 1]):
For a finite graph `G`, let `τ(G)` denote the clique transversal number:
the minimum cardinality of a set of vertices meeting every maximal clique of `G`
of size at least `2`.
Let `H(n)` be the largest `k` such that every triangle-free graph on `n` vertices
contains an independent set of size `k`.

Conjecture / Question:
For every `n : ℕ` and every simple graph `G` on `n` vertices,
`τ(G) ≤ n - H(n)`.

This module formalizes the exact definitions and conjecture, and proves foundational
sanity and structural lemmas (including `H n ≤ n`, equivalence with `τ(G) + H(n) ≤ n`,
the complement / `β(G)` characterization used in SAT encodings, and the triangle-free case).
-/

@[expose] public section

namespace MathLean.Erdos151

open SimpleGraph

/-- A finite vertex set `c` is a maximal clique of `G` if it is a clique and no strictly
larger finite vertex set is a clique of `G`. On a finite vertex type `V`, this coincides
with inclusion-maximal cliques in `Set V`. -/
def IsMaximalClique {V : Type*} (G : SimpleGraph V) (c : Finset V) : Prop :=
  G.IsClique (c : Set V) ∧ ∀ c' : Finset V, G.IsClique (c' : Set V) → c ⊆ c' → c' = c

/-- A finite vertex set `t` is a clique transversal of `G` if it contains at least one
vertex from every maximal clique of `G` of cardinality at least `2`.
Isolated vertices form maximal cliques of size `1` and need not be hit. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (t : Finset V) : Prop :=
  ∀ c : Finset V, IsMaximalClique G c → 2 ≤ c.card → ∃ v ∈ t, v ∈ c

/-- The clique transversal number `τ(G)` of a graph on `Fin n`: the minimum size of a
clique transversal of `G`. -/
noncomputable def cliqueTransversalNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ t : Finset (Fin n), IsCliqueTransversal G t ∧ t.card = k}

/-- `H(n)`: the largest `k : ℕ` such that every triangle-free graph on `Fin n` contains
an independent set of size `k`. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
    ∃ s : Finset (Fin n), G.IsNIndepSet k s}

/-- Exact formal statement of Erdős Problem #151. -/
def erdos_151_statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), cliqueTransversalNumber G ≤ n - H n

/-- The edgeless graph on `Fin n` is triangle-free. -/
lemma bot_cliqueFree_three (n : ℕ) : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
  intro s hs
  have hcard : s.card = 3 := hs.card_eq
  rcases Finset.one_lt_card.mp (by omega : 1 < s.card) with ⟨u, hu, v, hv, huv⟩
  exact hs.isClique hu hv huv

/-- Every graph on `Fin n` admits `Finset.univ` as a clique transversal. -/
lemma isCliqueTransversal_univ {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsCliqueTransversal G Finset.univ := by
  intro c _ hc2
  have hne : c.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨v, hv⟩
  exact ⟨v, Finset.mem_univ v, hv⟩

/-- The set of cardinalities of clique transversals of `G` is nonempty. -/
lemma cliqueTransversal_set_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) :
    ({k : ℕ | ∃ t : Finset (Fin n), IsCliqueTransversal G t ∧ t.card = k}).Nonempty :=
  ⟨n, Finset.univ, isCliqueTransversal_univ G, by simp⟩

/-- Any clique transversal `t` gives an upper bound `τ(G) ≤ t.card`. -/
lemma cliqueTransversalNumber_le {n : ℕ} (G : SimpleGraph (Fin n))
    {t : Finset (Fin n)} (ht : IsCliqueTransversal G t) :
    cliqueTransversalNumber G ≤ t.card :=
  Nat.sInf_le ⟨t, ht, rfl⟩

/-- There exists a clique transversal achieving `τ(G)`. -/
lemma exists_min_cliqueTransversal {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ t : Finset (Fin n), IsCliqueTransversal G t ∧ t.card = cliqueTransversalNumber G :=
  Nat.sInf_mem (cliqueTransversal_set_nonempty G)

/-- The set defining `H n` contains `0`. -/
lemma zero_mem_H_set (n : ℕ) :
    0 ∈ {k : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ s : Finset (Fin n), G.IsNIndepSet k s} := by
  intro G _
  refine ⟨∅, ?_, by simp⟩
  simp [SimpleGraph.IsIndepSet]

/-- Every element of the set defining `H n` is at most `n`. -/
lemma mem_H_set_le (n k : ℕ)
    (hk : ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ s : Finset (Fin n), G.IsNIndepSet k s) :
    k ≤ n := by
  rcases hk ⊥ (bot_cliqueFree_three n) with ⟨s, hs⟩
  have hle : s.card ≤ n := by simpa using Finset.card_le_univ s
  exact hs.card_eq ▸ hle

/-- The set defining `H n` is bounded above by `n`. -/
lemma bddAbove_H_set (n : ℕ) :
    BddAbove {k : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ s : Finset (Fin n), G.IsNIndepSet k s} :=
  ⟨n, fun k hk ↦ mem_H_set_le n k hk⟩

/-- Sanity bound: `H n ≤ n` for all `n`. -/
theorem H_le (n : ℕ) : H n ≤ n := by
  unfold H
  exact csSup_le ⟨0, zero_mem_H_set n⟩ (fun k hk ↦ mem_H_set_le n k hk)

/-- Every triangle-free graph on `Fin n` contains an independent set of size `H n`. -/
theorem H_spec (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    ∃ s : Finset (Fin n), G.IsNIndepSet (H n) s := by
  have hmem : H n ∈ {k : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ s : Finset (Fin n), G.IsNIndepSet k s} :=
    Nat.sSup_mem ⟨0, zero_mem_H_set n⟩ (bddAbove_H_set n)
  exact hmem G hG

/-- No `Nat` subtraction trap: `τ(G) ≤ n - H(n)` is equivalent to `τ(G) + H(n) ≤ n`. -/
theorem cliqueTransversalNumber_le_sub_iff (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - H n ↔ cliqueTransversalNumber G + H n ≤ n := by
  have hH : H n ≤ n := H_le n
  omega

/-- Complement characterization (used in SAT encodings and `β(G) = n - τ(G)` reductions):
`τ(G) ≤ n - H(n)` holds iff there exists a set `s` of at least `H(n)` vertices
containing no maximal clique of `G` of size at least `2`. -/
theorem erdos_151_complement_iff (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - H n ↔
      ∃ s : Finset (Fin n), H n ≤ s.card ∧
        ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card → ¬ (c ⊆ s) := by
  constructor
  · intro hle
    rcases exists_min_cliqueTransversal G with ⟨t, ht, htcard⟩
    refine ⟨Finset.univ \ t, ?_, ?_⟩
    · have hcard : (Finset.univ \ t).card = n - t.card := by
        rw [Finset.card_sdiff]
        simp
      have hH : H n ≤ n := H_le n
      omega
    · intro c hc hc2 hcs
      rcases ht c hc hc2 with ⟨v, hvt, hvc⟩
      have hvs : v ∈ Finset.univ \ t := hcs hvc
      exact (Finset.mem_sdiff.mp hvs).2 hvt
  · rintro ⟨s, hsH, hsno⟩
    have ht : IsCliqueTransversal G (Finset.univ \ s) := by
      intro c hc hc2
      by_contra hnone
      push Not at hnone
      apply hsno c hc hc2
      intro v hvc
      by_contra hvs
      have hmem : v ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvs⟩
      exact hnone v hmem hvc
    have hle := cliqueTransversalNumber_le G ht
    have hcard : (Finset.univ \ s).card = n - s.card := by
      rw [Finset.card_sdiff]
      simp
    omega

/-- Verified base case of Erdős #151: every triangle-free graph satisfies `τ(G) ≤ n - H(n)`. -/
theorem erdos_151_of_triangleFree (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    cliqueTransversalNumber G ≤ n - H n := by
  rw [erdos_151_complement_iff]
  rcases H_spec n G hG with ⟨s, hs⟩
  refine ⟨s, le_of_eq hs.card_eq.symm, ?_⟩
  intro c hc hc2 hcs
  rcases Finset.one_lt_card.mp (by omega : 1 < c.card) with ⟨u, hu, v, hv, huv⟩
  have hadj : G.Adj u v := hc.1 hu hv huv
  exact hs.isIndepSet (hcs hu) (hcs hv) huv hadj


/-! ### Spanning Triangle-Free Hitting Subgraph Reduction -/

/-- If `G` admits a triangle-free graph `G'` on `Fin n` such that every maximal clique of `G`
of size at least `2` contains an edge of `G'`, then `τ(G) ≤ n - H(n)`. -/
theorem erdos_151_of_triangleFree_hitting_subgraph {n : ℕ} (G G' : SimpleGraph (Fin n))
    (hG' : G'.CliqueFree 3)
    (hhit : ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card →
      ∃ u ∈ c, ∃ v ∈ c, G'.Adj u v) :
    cliqueTransversalNumber G ≤ n - H n := by
  rw [erdos_151_complement_iff]
  rcases H_spec n G' hG' with ⟨s, hs⟩
  refine ⟨s, le_of_eq hs.card_eq.symm, ?_⟩
  intro c hc hc2 hcs
  rcases hhit c hc hc2 with ⟨u, hu, v, hv, huv⟩
  exact hs.isIndepSet (hcs hu) (hcs hv) huv.ne huv

/-! ### Bipartite & 3-Regular Multigraph 2-Edge-Coloring (Max-Cut + Even-Cycle Proof) -/

section MultigraphColoring

/-- Edges in `edges` incident to vertex `v`. -/
private def mgInc {V E : Type*} [DecidableEq V] (endpts : E → V × V)
    (edges : Finset E) (v : V) : Finset E :=
  edges.filter (fun e ↦ (endpts e).1 = v ∨ (endpts e).2 = v)

private lemma mem_mgInc {V E : Type*} [DecidableEq V] {endpts : E → V × V}
    {edges : Finset E} {v : V} {e : E} :
    e ∈ mgInc endpts edges v ↔ e ∈ edges ∧ ((endpts e).1 = v ∨ (endpts e).2 = v) := by
  simp [mgInc]

/-- Other endpoint of an edge `e` incident to `v`. -/
private def mgOther {V E : Type*} [DecidableEq V] (endpts : E → V × V) (e : E) (v : V) : V :=
  if (endpts e).1 = v then (endpts e).2 else (endpts e).1

private lemma mgOther_ne {V E : Type*} [DecidableEq V] {endpts : E → V × V} {e : E} {v : V}
    (hloop : (endpts e).1 ≠ (endpts e).2) (hv : (endpts e).1 = v ∨ (endpts e).2 = v) :
    mgOther endpts e v ≠ v := by
  unfold mgOther
  split_ifs with h1
  · subst h1; exact hloop.symm
  · rcases hv with h | h
    · exact absurd h h1
    · subst h; exact hloop

private lemma mgOther_inc {V E : Type*} [DecidableEq V] {endpts : E → V × V} {e : E} {v : V} :
    (endpts e).1 = mgOther endpts e v ∨ (endpts e).2 = mgOther endpts e v := by
  unfold mgOther
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- In a finite bipartite multigraph where every active vertex has degree at least `2`,
there exists a nonempty even-length simple cycle of edges. -/
private lemma exists_even_cycle_of_bipartite_min_deg_two {V E : Type*} [DecidableEq V]
    (endpts : E → V × V) (side : V → Bool) (edges : Finset E)
    (hne : edges.Nonempty)
    (hbip : ∀ e ∈ edges, side (endpts e).1 ≠ side (endpts e).2)
    (hdeg : ∀ v : V, (mgInc endpts edges v).Nonempty → 2 ≤ (mgInc endpts edges v).card) :
    ∃ (len : ℕ) (vs : ℕ → V) (es : ℕ → E),
      2 ≤ len ∧ len % 2 = 0 ∧
      (∀ t < len, es t ∈ edges) ∧
      (∀ t < len, ((endpts (es t)).1 = vs t ∧ (endpts (es t)).2 = vs (t + 1)) ∨
                  ((endpts (es t)).1 = vs (t + 1) ∧ (endpts (es t)).2 = vs t)) ∧
      vs len = vs 0 ∧
      (∀ i < len, ∀ j < len, i ≠ j → vs i ≠ vs j) ∧
      (∀ i < len, ∀ j < len, i ≠ j → es i ≠ es j) := by
  classical
  rcases hne with ⟨e0, he0⟩
  have nextEdge : ∀ (v : V) (ep : E), ep ∈ mgInc endpts edges v →
      ∃ en ∈ mgInc endpts edges v, en ≠ ep := by
    intro v ep hep
    have h2 := hdeg v ⟨ep, hep⟩
    have hne' : ((mgInc endpts edges v).erase ep).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hcard := Finset.card_erase_of_mem hep
      rw [hemp, Finset.card_empty] at hcard
      omega
    rcases hne' with ⟨en, hen⟩
    exact ⟨en, Finset.mem_of_mem_erase hen, Finset.ne_of_mem_erase hen⟩
  let step : (V × E) → (V × E) := fun p ↦
    let v_next := mgOther endpts p.2 p.1
    if h : p.2 ∈ mgInc endpts edges v_next then
      (v_next, Classical.choose (nextEdge v_next p.2 h))
    else
      (v_next, p.2)
  have hstep_fst : ∀ p : V × E, (step p).1 = mgOther endpts p.2 p.1 := by
    intro p; dsimp [step]; split_ifs <;> rfl
  have hstep_snd : ∀ (p : V × E) (h : p.2 ∈ mgInc endpts edges (mgOther endpts p.2 p.1)),
      (step p).2 = Classical.choose (nextEdge (mgOther endpts p.2 p.1) p.2 h) := by
    intro p h; dsimp [step]; simp [h]
  let seq : ℕ → V × E := fun k ↦ step^[k] ((endpts e0).1, e0)
  have hseq_succ : ∀ m, seq (m + 1) = step (seq m) := fun m ↦
    Function.iterate_succ_apply' step m ((endpts e0).1, e0)
  let Wv : ℕ → V := fun k ↦ (seq k).1
  let We : ℕ → E := fun k ↦ (seq k).2
  have hinv : ∀ k, We k ∈ edges ∧ ((endpts (We k)).1 = Wv k ∨ (endpts (We k)).2 = Wv k) ∧
      Wv (k + 1) = mgOther endpts (We k) (Wv k) ∧ We (k + 1) ≠ We k := by
    intro k
    induction k with
    | zero =>
      have hv1 : Wv 1 = mgOther endpts e0 (endpts e0).1 := hstep_fst ((endpts e0).1, e0)
      have hmem1 : e0 ∈ mgInc endpts edges (mgOther endpts e0 (endpts e0).1) :=
        mem_mgInc.mpr ⟨he0, mgOther_inc⟩
      have he1 : We 1 = Classical.choose (nextEdge _ e0 hmem1) :=
        hstep_snd ((endpts e0).1, e0) hmem1
      have hspec := Classical.choose_spec (nextEdge _ e0 hmem1)
      exact ⟨he0, Or.inl rfl, hv1, he1 ▸ hspec.2⟩
    | succ k ih =>
      have hmem_prev : (seq k).2 ∈ mgInc endpts edges (mgOther endpts (seq k).2 (seq k).1) :=
        mem_mgInc.mpr ⟨ih.1, mgOther_inc⟩
      have hWe_succ : We (k + 1) = Classical.choose (nextEdge _ (seq k).2 hmem_prev) := by
        dsimp only [We]; rw [hseq_succ k]; exact hstep_snd (seq k) hmem_prev
      have hspec := Classical.choose_spec (nextEdge _ (seq k).2 hmem_prev)
      have hWe_in : We (k + 1) ∈ mgInc endpts edges (Wv (k + 1)) := by
        rw [ih.2.2.1, hWe_succ]; exact hspec.1
      rcases mem_mgInc.mp hWe_in with ⟨he_mem, he_inc⟩
      have hv_next : Wv (k + 2) = mgOther endpts (We (k + 1)) (Wv (k + 1)) := by
        dsimp only [Wv, We]; rw [hseq_succ (k + 1)]; exact hstep_fst (seq (k + 1))
      have hmem_next : (seq (k + 1)).2 ∈
          mgInc endpts edges (mgOther endpts (seq (k + 1)).2 (seq (k + 1)).1) :=
        mem_mgInc.mpr ⟨he_mem, mgOther_inc⟩
      have hWe_next : We (k + 2) = Classical.choose (nextEdge _ (seq (k + 1)).2 hmem_next) := by
        dsimp only [We]; rw [hseq_succ (k + 1)]; exact hstep_snd (seq (k + 1)) hmem_next
      have hspec2 := Classical.choose_spec (nextEdge _ (seq (k + 1)).2 hmem_next)
      exact ⟨he_mem, he_inc, hv_next, hWe_next ▸ hspec2.2⟩
  let V_used : Finset V := edges.biUnion (fun e ↦ {(endpts e).1, (endpts e).2})
  have hWv_mem : ∀ k, Wv k ∈ V_used := by
    intro k
    rw [Finset.mem_biUnion]
    refine ⟨We k, (hinv k).1, ?_⟩
    rcases (hinv k).2.1 with h | h <;> simp [h]
  have hex_rep : ∃ j, ∃ i < j, Wv i = Wv j := by
    by_contra hno
    push Not at hno
    have hinj : Set.InjOn Wv (Finset.range (V_used.card + 1) : Set ℕ) := by
      intro a _ b _ hab
      by_contra hne_ab
      rcases lt_or_gt_of_ne hne_ab with hlt | hgt
      · exact hno b a hlt hab
      · exact hno a b hgt hab.symm
    have hcard_le : (Finset.range (V_used.card + 1)).card ≤ V_used.card :=
      Finset.card_le_card_of_injOn Wv (fun k _ ↦ hWv_mem k) hinj
    simp at hcard_le
  let j := Nat.find hex_rep
  rcases Nat.find_spec hex_rep with ⟨i, hij, hWij⟩
  have hj_min : ∀ j' < j, ∀ i' < j', Wv i' ≠ Wv j' := fun j' hj' ↦ by
    have h := Nat.find_min hex_rep hj'
    push Not at h
    exact h
  let len := j - i
  let vs : ℕ → V := fun t ↦ Wv (i + t)
  let es : ℕ → E := fun t ↦ We (i + t)
  have hside_step : ∀ k, side (Wv (k + 1)) = !(side (Wv k)) := by
    intro k
    have hne_s := hbip (We k) (hinv k).1
    rw [(hinv k).2.2.1]
    unfold mgOther
    split_ifs with h1
    · rw [← h1]
      cases h : side (endpts (We k)).1 <;> cases h' : side (endpts (We k)).2 <;> simp_all
    · rcases (hinv k).2.1 with h | h
      · exact absurd h h1
      · rw [← h]
        cases h' : side (endpts (We k)).1 <;> cases h'' : side (endpts (We k)).2 <;> simp_all
  have hside_shift : ∀ t, side (Wv (i + t)) =
      if t % 2 = 0 then side (Wv i) else !(side (Wv i)) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have h1 : i + (t + 1) = (i + t) + 1 := by omega
      rw [h1, hside_step, iht]
      by_cases hpar : t % 2 = 0
      · have hpar' : (t + 1) % 2 ≠ 0 := by omega
        simp [hpar, hpar']
      · have hpar' : (t + 1) % 2 = 0 := by omega
        simp [hpar, hpar']
  have hlen_even : len % 2 = 0 := by
    have hs := hside_shift len
    have hij_eq : i + len = j := by omega
    rw [hij_eq, hWij] at hs
    by_contra hodd
    simp [hodd] at hs
    cases h : side (Wv j) <;> simp [j, h] at hs
  have hlen_ge2 : 2 ≤ len := by omega
  have hend : ∀ t < len, ((endpts (es t)).1 = vs t ∧ (endpts (es t)).2 = vs (t + 1)) ∨
      ((endpts (es t)).1 = vs (t + 1) ∧ (endpts (es t)).2 = vs t) := by
    intro t _
    have hv1 : vs (t + 1) = mgOther endpts (es t) (vs t) := by
      change Wv (i + (t + 1)) = mgOther endpts (We (i + t)) (Wv (i + t))
      have : i + (t + 1) = (i + t) + 1 := by omega
      rw [this]
      exact (hinv (i + t)).2.2.1
    rw [hv1]
    unfold mgOther
    split_ifs with h1
    · exact Or.inl ⟨h1, rfl⟩
    · rcases (hinv (i + t)).2.1 with h | h
      · exact absurd h h1
      · exact Or.inr ⟨rfl, h⟩
  have hvs_inj : ∀ a < len, ∀ b < len, a ≠ b → vs a ≠ vs b := by
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hj_min (i + b) (by omega) (i + a) (by omega)
    · exact (hj_min (i + a) (by omega) (i + b) (by omega)).symm
  have hes_inj : ∀ a < len, ∀ b < len, a ≠ b → es a ≠ es b := by
    intro a ha b hb hab heq
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm heq.symm (by omega)
    have ha_end := hend a ha
    have hb_end := hend b hb
    rw [← heq] at hb_end
    have hpair : (vs b = vs a ∧ vs (b + 1) = vs (a + 1)) ∨
        (vs b = vs (a + 1) ∧ vs (b + 1) = vs a) := by
      rcases ha_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb_end with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
      · exact Or.inr ⟨h4.symm.trans h2, h3.symm.trans h1⟩
      · exact Or.inr ⟨h3.symm.trans h1, h4.symm.trans h2⟩
      · exact Or.inl ⟨h4.symm.trans h2, h3.symm.trans h1⟩
    rcases hpair with ⟨hba, _⟩ | ⟨hba1, _⟩
    · exact hvs_inj b hb a ha (by omega) hba
    · by_cases hba_succ : b = a + 1
      · subst hba_succ
        have hnb := (hinv (i + a)).2.2.2
        have : i + (a + 1) = (i + a) + 1 := by omega
        exact hnb (by simpa [es, this] using heq.symm)
      · exact hvs_inj b hb (a + 1) (by omega) (by omega) hba1
  refine ⟨len, vs, es, hlen_ge2, hlen_even, fun t _ ↦ (hinv (i + t)).1, hend, ?_, hvs_inj, hes_inj⟩
  change Wv (i + len) = Wv i
  have : i + len = j := by omega
  rw [this, hWij]

/-- Every finite bipartite multigraph admits a 2-edge-coloring in which every vertex of
degree at least `2` is incident to edges of both colors. -/
private lemma bipartite_edge_two_color {V E : Type*} [DecidableEq V]
    (endpts : E → V × V) (side : V → Bool) :
    ∀ (m : ℕ) (edges : Finset E), edges.card = m →
      (∀ e ∈ edges, side (endpts e).1 ≠ side (endpts e).2) →
      ∃ col : E → Bool, ∀ v : V, 2 ≤ (mgInc endpts edges v).card →
        (∃ e₁ ∈ mgInc endpts edges v, col e₁ = true) ∧
        (∃ e₂ ∈ mgInc endpts edges v, col e₂ = false) := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro edges hcard hbip
    by_cases hemp : edges = ∅
    · subst hemp
      refine ⟨fun _ ↦ true, fun v hv ↦ ?_⟩
      simp [mgInc] at hv
    have hne : edges.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
    have hloop : ∀ e ∈ edges, (endpts e).1 ≠ (endpts e).2 := by
      intro e he heq; exact hbip e he (by rw [heq])
    by_cases hleaf : ∃ v : V, (mgInc endpts edges v).card = 1
    · rcases hleaf with ⟨v, hv1⟩
      rcases Finset.card_eq_one.mp hv1 with ⟨e, he_eq⟩
      have he_inc : e ∈ mgInc endpts edges v := by rw [he_eq]; simp
      have he_mem : e ∈ edges := (mem_mgInc.mp he_inc).1
      have hv_end : (endpts e).1 = v ∨ (endpts e).2 = v := (mem_mgInc.mp he_inc).2
      let u := mgOther endpts e v
      have hu_end : (endpts e).1 = u ∨ (endpts e).2 = u := mgOther_inc
      let edges' := edges.erase e
      have hcard' : edges'.card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem he_mem
      have hbip' : ∀ e' ∈ edges', side (endpts e').1 ≠ side (endpts e').2 :=
        fun e' he' ↦ hbip e' (Finset.mem_of_mem_erase he')
      rcases ih edges'.card hcard' edges' rfl hbip' with ⟨col', hcol'⟩
      have hnot_inc_other : ∀ w : V, w ≠ u → w ≠ v → e ∉ mgInc endpts edges w := by
        intro w hwu hwv hmem
        rcases (mem_mgInc.mp hmem).2 with h1 | h2
        · rcases hv_end with hv1' | hv2'
          · exact hwv (h1.symm.trans hv1')
          · have hu1 : u = (endpts e).1 := by
              dsimp [u, mgOther]
              split_ifs with h
              · exact absurd (h.trans hv2'.symm) (hloop e he_mem)
              · rfl
            exact hwu (h1.symm.trans hu1.symm)
        · rcases hv_end with hv1' | hv2'
          · have hu2 : u = (endpts e).2 := by dsimp [u, mgOther]; simp [hv1']
            exact hwu (h2.symm.trans hu2.symm)
          · exact hwv (h2.symm.trans hv2')
      have hinc_other_eq : ∀ w : V, w ≠ u → w ≠ v →
          mgInc endpts edges' w = mgInc endpts edges w := by
        intro w hwu hwv
        ext x
        simp only [mem_mgInc, edges', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hx⟩, h⟩; exact ⟨hx, h⟩
        · rintro ⟨hx, h⟩
          refine ⟨⟨?_, hx⟩, h⟩
          rintro rfl; exact hnot_inc_other w hwu hwv (mem_mgInc.mpr ⟨hx, h⟩)
      by_cases hu1 : (mgInc endpts edges' u).card = 1
      · rcases Finset.card_eq_one.mp hu1 with ⟨e', he'_eq⟩
        have he'_inc : e' ∈ mgInc endpts edges' u := by rw [he'_eq]; simp
        have he'_ne : e' ≠ e := Finset.ne_of_mem_erase (mem_mgInc.mp he'_inc).1
        let col := Function.update col' e (!(col' e'))
        refine ⟨col, fun w hw ↦ ?_⟩
        by_cases hwu : w = u
        · subst hwu
          have he_u : e ∈ mgInc endpts edges u := mem_mgInc.mpr ⟨he_mem, hu_end⟩
          have he'_u : e' ∈ mgInc endpts edges u :=
            mem_mgInc.mpr ⟨Finset.mem_of_mem_erase (mem_mgInc.mp he'_inc).1,
              (mem_mgInc.mp he'_inc).2⟩
          cases hce' : col' e'
          · exact ⟨⟨e, he_u, by simp [col, hce']⟩, ⟨e', he'_u, by simp [col, he'_ne, hce']⟩⟩
          · exact ⟨⟨e', he'_u, by simp [col, he'_ne, hce']⟩, ⟨e, he_u, by simp [col, hce']⟩⟩
        · have hwv : w ≠ v := by rintro rfl; omega
          have hinc_eq := hinc_other_eq w hwu hwv
          have hw' : 2 ≤ (mgInc endpts edges' w).card := by rw [hinc_eq]; exact hw
          rcases hcol' w hw' with ⟨⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩⟩
          have he1_ne : e1 ≠ e := Finset.ne_of_mem_erase (mem_mgInc.mp he1).1
          have he2_ne : e2 ≠ e := Finset.ne_of_mem_erase (mem_mgInc.mp he2).1
          rw [hinc_eq] at he1 he2
          exact ⟨⟨e1, he1, by simp [col, he1_ne, hc1]⟩, ⟨e2, he2, by simp [col, he2_ne, hc2]⟩⟩
      · refine ⟨col', fun w hw ↦ ?_⟩
        by_cases hwu : w = u
        · subst hwu
          have hcard_u : (mgInc endpts edges u).card ≤ (mgInc endpts edges' u).card + 1 := by
            have hsub : mgInc endpts edges u ⊆ insert e (mgInc endpts edges' u) := by
              intro x hx
              by_cases hxe : x = e
              · simp [hxe]
              · simp only [Finset.mem_insert, mem_mgInc, edges', Finset.mem_erase]
                exact Or.inr ⟨⟨hxe, (mem_mgInc.mp hx).1⟩, (mem_mgInc.mp hx).2⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          have hw' : 2 ≤ (mgInc endpts edges' u).card := by omega
          rcases hcol' u hw' with ⟨⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩⟩
          have hsub' : mgInc endpts edges' u ⊆ mgInc endpts edges u := fun x hx ↦
            mem_mgInc.mpr ⟨Finset.mem_of_mem_erase (mem_mgInc.mp hx).1, (mem_mgInc.mp hx).2⟩
          exact ⟨⟨e1, hsub' he1, hc1⟩, ⟨e2, hsub' he2, hc2⟩⟩
        · have hwv : w ≠ v := by rintro rfl; omega
          have hinc_eq := hinc_other_eq w hwu hwv
          have hw' : 2 ≤ (mgInc endpts edges' w).card := by rw [hinc_eq]; exact hw
          rcases hcol' w hw' with ⟨⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩⟩
          rw [hinc_eq] at he1 he2
          exact ⟨⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩⟩
    · push Not at hleaf
      have hdeg2 : ∀ v : V, (mgInc endpts edges v).Nonempty → 2 ≤ (mgInc endpts edges v).card := by
        intro v hv
        have hpos : 0 < (mgInc endpts edges v).card := Finset.card_pos.mpr hv
        have hne1 := hleaf v
        omega
      rcases exists_even_cycle_of_bipartite_min_deg_two endpts side edges hne hbip hdeg2 with
        ⟨len, vs, es, hlen2, hlen_even, hes_mem, hend, hv_close, _, hes_inj⟩
      let cycEdges : Finset E := (Finset.range len).image es
      have hcyc_sub : cycEdges ⊆ edges := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
        exact hes_mem t (Finset.mem_range.mp ht)
      have hcyc_ne : cycEdges.Nonempty :=
        ⟨es 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
      let edges' := edges \ cycEdges
      have hcard' : edges'.card < m := by
        rw [← hcard]
        have h1 : edges'.card = edges.card - cycEdges.card := by
          dsimp only [edges']
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcyc_sub]
        have hpos : 0 < cycEdges.card := Finset.card_pos.mpr hcyc_ne
        have hle : cycEdges.card ≤ edges.card := Finset.card_le_card hcyc_sub
        omega
      have hbip' : ∀ e ∈ edges', side (endpts e).1 ≠ side (endpts e).2 :=
        fun e he ↦ hbip e (Finset.mem_sdiff.mp he).1
      rcases ih edges'.card hcard' edges' rfl hbip' with ⟨col', hcol'⟩
      classical
      let col : E → Bool := fun e ↦
        if h : ∃ t < len, es t = e then decide (Classical.choose h % 2 = 0) else col' e
      have hcol_es : ∀ t < len, col (es t) = decide (t % 2 = 0) := by
        intro t ht
        have hex : ∃ t' < len, es t' = es t := ⟨t, ht, rfl⟩
        simp only [col, hex, ↓reduceDIte]
        have hspec := Classical.choose_spec hex
        have heq : Classical.choose hex = t := by
          by_contra hne_t
          exact hes_inj _ hspec.1 t ht hne_t hspec.2
        rw [heq]
      have hcol_off : ∀ e ∈ edges', col e = col' e := by
        intro e he
        have hnot : ¬ ∃ t < len, es t = e := by
          rintro ⟨t, ht, rfl⟩
          exact (Finset.mem_sdiff.mp he).2
            (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
        simp [col, hnot]
      refine ⟨col, fun w hw ↦ ?_⟩
      by_cases hwon : ∃ t < len, vs t = w
      · rcases hwon with ⟨t, ht, rfl⟩
        have het_inc : es t ∈ mgInc endpts edges (vs t) := by
          rw [mem_mgInc]
          refine ⟨hes_mem t ht, ?_⟩
          rcases hend t ht with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        by_cases ht0 : t = 0
        · subst ht0
          have hlast_lt : len - 1 < len := by omega
          have hlast_inc : es (len - 1) ∈ mgInc endpts edges (vs 0) := by
            rw [mem_mgInc]
            refine ⟨hes_mem (len - 1) hlast_lt, ?_⟩
            have hstep_len : len - 1 + 1 = len := by omega
            rcases hend (len - 1) hlast_lt with ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [hstep_len, hv_close] at h2; exact Or.inr h2
            · rw [hstep_len, hv_close] at h1; exact Or.inl h1
          refine ⟨⟨es 0, het_inc, ?_⟩, ⟨es (len - 1), hlast_inc, ?_⟩⟩
          · rw [hcol_es 0 (by omega)]; simp
          · rw [hcol_es (len - 1) hlast_lt]; simp [show (len - 1) % 2 ≠ 0 by omega]
        · have hprev_lt : t - 1 < len := by omega
          have hprev_inc : es (t - 1) ∈ mgInc endpts edges (vs t) := by
            rw [mem_mgInc]
            refine ⟨hes_mem (t - 1) hprev_lt, ?_⟩
            have hstep_t : t - 1 + 1 = t := by omega
            rcases hend (t - 1) hprev_lt with ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [hstep_t] at h2; exact Or.inr h2
            · rw [hstep_t] at h1; exact Or.inl h1
          by_cases hpar : t % 2 = 0
          · refine ⟨⟨es t, het_inc, ?_⟩, ⟨es (t - 1), hprev_inc, ?_⟩⟩
            · rw [hcol_es t ht]; simp [hpar]
            · rw [hcol_es (t - 1) hprev_lt]; simp [show (t - 1) % 2 ≠ 0 by omega]
          · refine ⟨⟨es (t - 1), hprev_inc, ?_⟩, ⟨es t, het_inc, ?_⟩⟩
            · rw [hcol_es (t - 1) hprev_lt]; simp [show (t - 1) % 2 = 0 by omega]
            · rw [hcol_es t ht]; simp [hpar]
      · push Not at hwon
        have hinc_eq : mgInc endpts edges' w = mgInc endpts edges w := by
          ext e
          simp only [mem_mgInc, edges', Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨he, _⟩, h⟩; exact ⟨he, h⟩
          · rintro ⟨he, h⟩
            refine ⟨⟨he, ?_⟩, h⟩
            intro hcyc
            rcases Finset.mem_image.mp hcyc with ⟨t, ht, rfl⟩
            have ht' := Finset.mem_range.mp ht
            rcases hend t ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with h' | h'
            · exact hwon t ht' (h1.symm.trans h')
            · by_cases htlast : t + 1 = len
              · rw [htlast, hv_close] at h2; exact hwon 0 (by omega) (h2.symm.trans h')
              · exact hwon (t + 1) (by omega) (h2.symm.trans h')
            · by_cases htlast : t + 1 = len
              · rw [htlast, hv_close] at h1; exact hwon 0 (by omega) (h1.symm.trans h')
              · exact hwon (t + 1) (by omega) (h1.symm.trans h')
            · exact hwon t ht' (h2.symm.trans h')
        have hw' : 2 ≤ (mgInc endpts edges' w).card := by rw [hinc_eq]; exact hw
        rcases hcol' w hw' with ⟨⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩⟩
        have he1' : e1 ∈ edges' := (mem_mgInc.mp he1).1
        have he2' : e2 ∈ edges' := (mem_mgInc.mp he2).1
        rw [hinc_eq] at he1 he2
        exact ⟨⟨e1, he1, (hcol_off e1 he1').trans hc1⟩, ⟨e2, he2, (hcol_off e2 he2').trans hc2⟩⟩

/-- Max-Cut + Bipartite lemma: every finite loopless 3-regular multigraph admits a 2-edge-coloring
with no monochromatic vertex. -/
private lemma three_regular_edge_two_color {V E : Type*} [DecidableEq V]
    (endpts : E → V × V) (V_set : Finset V) (edges : Finset E)
    (hloop : ∀ e ∈ edges, (endpts e).1 ≠ (endpts e).2)
    (hdeg3 : ∀ v ∈ V_set, (mgInc endpts edges v).card = 3) :
    ∃ col : E → Bool, ∀ v ∈ V_set,
      (∃ e₁ ∈ mgInc endpts edges v, col e₁ = true) ∧
      (∃ e₂ ∈ mgInc endpts edges v, col e₂ = false) := by
  classical
  let cut : Finset V → Finset E := fun S ↦
    edges.filter (fun e ↦ decide ((endpts e).1 ∈ S) ≠ decide ((endpts e).2 ∈ S))
  have hpow_ne : V_set.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset V_set⟩
  rcases Finset.exists_max_image V_set.powerset (fun S ↦ (cut S).card) hpow_ne with
    ⟨S, hS_mem, hS_max⟩
  have hS_sub : S ⊆ V_set := Finset.mem_powerset.mp hS_mem
  have hcut_deg : ∀ v ∈ V_set, 2 ≤ (mgInc endpts (cut S) v).card := by
    intro v hv
    by_contra hlt
    push Not at hlt
    let S' : Finset V := if v ∈ S then S.erase v else insert v S
    have hS'_mem : S' ∈ V_set.powerset := by
      rw [Finset.mem_powerset]
      dsimp [S']
      split_ifs
      · exact (Finset.erase_subset v S).trans hS_sub
      · exact Finset.insert_subset hv hS_sub
    have hS'_iff : ∀ w : V, (w ∈ S') ↔ (if w = v then w ∉ S else w ∈ S) := by
      intro w
      dsimp [S']
      by_cases hvs : v ∈ S <;> by_cases hwv : w = v <;> simp [hvs, hwv]
    let inc_v := mgInc endpts edges v
    let non_v := edges.filter (fun e ↦ ¬ ((endpts e).1 = v ∨ (endpts e).2 = v))
    have hcut_split : ∀ T : Finset V, (cut T).card =
        (mgInc endpts (cut T) v).card + (non_v.filter (fun e ↦
          decide ((endpts e).1 ∈ T) ≠ decide ((endpts e).2 ∈ T))).card := by
      intro T
      have h1 : cut T = mgInc endpts (cut T) v ∪
          non_v.filter (fun e ↦ decide ((endpts e).1 ∈ T) ≠ decide ((endpts e).2 ∈ T)) := by
        ext e
        simp only [Finset.mem_union, mem_mgInc, cut, non_v, Finset.mem_filter]
        tauto
      have hdisj : Disjoint (mgInc endpts (cut T) v)
          (non_v.filter (fun e ↦ decide ((endpts e).1 ∈ T) ≠ decide ((endpts e).2 ∈ T))) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [mem_mgInc, non_v, Finset.mem_filter] at he1 he2
        exact he2.1.2 he1.2
      exact (congrArg Finset.card h1).trans (Finset.card_union_of_disjoint hdisj)
    have hnon_eq :
        non_v.filter (fun e ↦ decide ((endpts e).1 ∈ S') ≠ decide ((endpts e).2 ∈ S')) =
        non_v.filter (fun e ↦ decide ((endpts e).1 ∈ S) ≠ decide ((endpts e).2 ∈ S)) := by
      ext e
      simp only [non_v, Finset.mem_filter]
      constructor <;> rintro ⟨⟨he, hnv⟩, hne⟩
      · have h1 : (endpts e).1 ≠ v := fun h ↦ hnv (Or.inl h)
        have h2 : (endpts e).2 ≠ v := fun h ↦ hnv (Or.inr h)
        exact ⟨⟨he, hnv⟩, by simpa [hS'_iff, h1, h2] using hne⟩
      · have h1 : (endpts e).1 ≠ v := fun h ↦ hnv (Or.inl h)
        have h2 : (endpts e).2 ≠ v := fun h ↦ hnv (Or.inr h)
        exact ⟨⟨he, hnv⟩, by simpa [hS'_iff, h1, h2] using hne⟩
    have hinc_flip : mgInc endpts (cut S') v = inc_v \ mgInc endpts (cut S) v := by
      ext e
      simp only [mem_mgInc, cut, inc_v, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, hne'⟩, hv_e⟩
        refine ⟨⟨he, hv_e⟩, ?_⟩
        rintro ⟨⟨_, hne⟩, _⟩
        have hl := hloop e he
        rcases hv_e with h1 | h2
        · have h2ne : (endpts e).2 ≠ v := by rw [← h1]; exact hl.symm
          have ha : decide ((endpts e).1 ∈ S') = !decide ((endpts e).1 ∈ S) := by
            simp [hS'_iff, h1]
          have hb : decide ((endpts e).2 ∈ S') = decide ((endpts e).2 ∈ S) := by
            simp [hS'_iff, h2ne]
          rw [ha, hb] at hne'
          cases h_a : decide ((endpts e).1 ∈ S) <;>
            cases h_b : decide ((endpts e).2 ∈ S) <;> simp_all
        · have h1ne : (endpts e).1 ≠ v := by rw [← h2]; exact hl
          have ha : decide ((endpts e).1 ∈ S') = decide ((endpts e).1 ∈ S) := by
            simp [hS'_iff, h1ne]
          have hb : decide ((endpts e).2 ∈ S') = !decide ((endpts e).2 ∈ S) := by
            simp [hS'_iff, h2]
          rw [ha, hb] at hne'
          cases h_a : decide ((endpts e).1 ∈ S) <;>
            cases h_b : decide ((endpts e).2 ∈ S) <;> simp_all
      · rintro ⟨⟨he, hv_e⟩, hnot⟩
        refine ⟨⟨he, ?_⟩, hv_e⟩
        have hEq : decide ((endpts e).1 ∈ S) = decide ((endpts e).2 ∈ S) := by
          by_contra hne
          exact hnot ⟨⟨he, hne⟩, hv_e⟩
        have hl := hloop e he
        rcases hv_e with h1 | h2
        · have h2ne : (endpts e).2 ≠ v := by rw [← h1]; exact hl.symm
          have ha : decide ((endpts e).1 ∈ S') = !decide ((endpts e).1 ∈ S) := by
            simp [hS'_iff, h1]
          have hb : decide ((endpts e).2 ∈ S') = decide ((endpts e).2 ∈ S) := by
            simp [hS'_iff, h2ne]
          rw [ha, hb, hEq]; cases decide ((endpts e).2 ∈ S) <;> simp
        · have h1ne : (endpts e).1 ≠ v := by rw [← h2]; exact hl
          have ha : decide ((endpts e).1 ∈ S') = decide ((endpts e).1 ∈ S) := by
            simp [hS'_iff, h1ne]
          have hb : decide ((endpts e).2 ∈ S') = !decide ((endpts e).2 ∈ S) := by
            simp [hS'_iff, h2]
          rw [ha, hb, ← hEq]; cases decide ((endpts e).1 ∈ S) <;> simp
    have hsub_inc : mgInc endpts (cut S) v ⊆ inc_v := by
      intro e he
      rw [mem_mgInc] at he ⊢
      exact ⟨(Finset.mem_filter.mp he.1).1, he.2⟩
    have hcard_flip : (mgInc endpts (cut S') v).card = 3 - (mgInc endpts (cut S) v).card := by
      rw [hinc_flip, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_inc]
      exact congrArg (· - _) (hdeg3 v hv)
    have hle_max := hS_max S' hS'_mem
    rw [hcut_split S', hcut_split S, hnon_eq, hcard_flip] at hle_max
    omega
  have hbip : ∀ e ∈ cut S, decide ((endpts e).1 ∈ S) ≠ decide ((endpts e).2 ∈ S) :=
    fun e he ↦ (Finset.mem_filter.mp he).2
  rcases bipartite_edge_two_color endpts (fun v ↦ decide (v ∈ S)) (cut S).card (cut S) rfl hbip
    with ⟨col, hcol⟩
  refine ⟨col, fun v hv ↦ ?_⟩
  rcases hcol v (hcut_deg v hv) with ⟨⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩⟩
  have hsub : mgInc endpts (cut S) v ⊆ mgInc endpts edges v := fun e he ↦
    mem_mgInc.mpr ⟨(Finset.mem_filter.mp (mem_mgInc.mp he).1).1, (mem_mgInc.mp he).2⟩
  exact ⟨⟨e1, hsub he1, hc1⟩, ⟨e2, hsub he2, hc2⟩⟩

/-- Every 3-uniform finite hypergraph of maximum degree at most `2` is 2-colorable. -/
private lemma hypergraph3_deg2_two_color {E : Type*} [DecidableEq E] :
    ∀ (m : ℕ) (F : Finset (Finset E)), F.card = m →
      (∀ T ∈ F, T.card = 3) →
      (∀ e : E, (F.filter (fun T ↦ e ∈ T)).card ≤ 2) →
      ∃ col : E → Bool, ∀ T ∈ F,
        (∃ e₁ ∈ T, col e₁ = true) ∧ (∃ e₂ ∈ T, col e₂ = false) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro F hcard h3 hdeg2
    by_cases hfree : ∃ T ∈ F, ∃ e ∈ T, (F.filter (fun T' ↦ e ∈ T')).card = 1
    · rcases hfree with ⟨T, hTF, e, heT, he1⟩
      let F' := F.erase T
      have hcard' : F'.card < m := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hTF
      have h3' : ∀ T' ∈ F', T'.card = 3 := fun T' hT' ↦ h3 T' (Finset.mem_of_mem_erase hT')
      have hdeg2' : ∀ x : E, (F'.filter (fun T' ↦ x ∈ T')).card ≤ 2 := fun x ↦
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset T F))).trans
          (hdeg2 x)
      rcases ih F'.card hcard' F' rfl h3' hdeg2' with ⟨col', hcol'⟩
      have hT3 := h3 T hTF
      have herase_ne : (T.erase e).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hc := Finset.card_erase_of_mem heT
        rw [hemp, Finset.card_empty] at hc
        omega
      rcases herase_ne with ⟨e1, he1_mem⟩
      have he1T : e1 ∈ T := Finset.mem_of_mem_erase he1_mem
      have he1_ne : e1 ≠ e := Finset.ne_of_mem_erase he1_mem
      let col := Function.update col' e (!(col' e1))
      refine ⟨col, fun T' hT' ↦ ?_⟩
      by_cases hEq : T' = T
      · subst hEq
        cases hc1 : col' e1
        · exact ⟨⟨e, heT, by simp [col, hc1]⟩, ⟨e1, he1T, by simp [col, he1_ne, hc1]⟩⟩
        · exact ⟨⟨e1, he1T, by simp [col, he1_ne, hc1]⟩, ⟨e, heT, by simp [col, hc1]⟩⟩
      · have hT'_in : T' ∈ F' := Finset.mem_erase.mpr ⟨hEq, hT'⟩
        have he_not : e ∉ T' := by
          intro heT'
          have hsub : ({T, T'} : Finset (Finset E)) ⊆ F.filter (fun X ↦ e ∈ X) := by
            intro X hX
            simp only [Finset.mem_insert, Finset.mem_singleton] at hX
            rcases hX with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hTF, heT⟩
            · exact Finset.mem_filter.mpr ⟨hT', heT'⟩
          have h2 : 2 ≤ (F.filter (fun X ↦ e ∈ X)).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hEq)] at this
            exact this
          omega
        rcases hcol' T' hT'_in with ⟨⟨x1, hx1, hcx1⟩, ⟨x2, hx2, hcx2⟩⟩
        have hx1_ne : x1 ≠ e := fun h ↦ he_not (h ▸ hx1)
        have hx2_ne : x2 ≠ e := fun h ↦ he_not (h ▸ hx2)
        exact ⟨⟨x1, hx1, by simp [col, hx1_ne, hcx1]⟩, ⟨x2, hx2, by simp [col, hx2_ne, hcx2]⟩⟩
    · push Not at hfree
      let E_used : Finset E := F.biUnion id
      have hdeg_eq2 : ∀ e ∈ E_used, (F.filter (fun T ↦ e ∈ T)).card = 2 := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨T, hTF, heT⟩
        have hpos : 0 < (F.filter (fun T' ↦ e ∈ T')).card :=
          Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTF, heT⟩⟩
        have hne1 := hfree T hTF e heT
        have hle2 := hdeg2 e
        omega
      have hpair : ∀ e ∈ E_used, ∃ p : Finset E × Finset E,
          p.1 ≠ p.2 ∧ F.filter (fun T ↦ e ∈ T) = {p.1, p.2} := by
        intro e he
        rcases Finset.card_eq_two.mp (hdeg_eq2 e he) with ⟨T1, T2, hne, heq⟩
        exact ⟨(T1, T2), hne, heq⟩
      let endpts : E → Finset E × Finset E := fun e ↦
        if h : e ∈ E_used then Classical.choose (hpair e h) else (∅, ∅)
      have hloop : ∀ e ∈ E_used, (endpts e).1 ≠ (endpts e).2 := by
        intro e he
        simp only [endpts, he, ↓reduceDIte]
        exact (Classical.choose_spec (hpair e he)).1
      have hinc_eq : ∀ T ∈ F, mgInc endpts E_used T = T := by
        intro T hTF
        ext e
        simp only [mem_mgInc]
        constructor
        · rintro ⟨he, hor⟩
          have hspec := (Classical.choose_spec (hpair e he)).2
          have hmem : T ∈ F.filter (fun X ↦ e ∈ X) := by
            rw [hspec]
            simp only [endpts, he, ↓reduceDIte] at hor
            rcases hor with h | h <;> simp [h]
          exact (Finset.mem_filter.mp hmem).2
        · intro heT
          have he : e ∈ E_used := Finset.mem_biUnion.mpr ⟨T, hTF, heT⟩
          refine ⟨he, ?_⟩
          have hspec := (Classical.choose_spec (hpair e he)).2
          have hmem : T ∈ ({(endpts e).1, (endpts e).2} : Finset (Finset E)) := by
            simp only [endpts, he, ↓reduceDIte]
            rw [← hspec]
            exact Finset.mem_filter.mpr ⟨hTF, heT⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
      have hdeg3 : ∀ T ∈ F, (mgInc endpts E_used T).card = 3 := fun T hTF ↦ by
        rw [hinc_eq T hTF]; exact h3 T hTF
      rcases three_regular_edge_two_color endpts F E_used hloop hdeg3 with ⟨col, hcol⟩
      refine ⟨col, fun T hTF ↦ ?_⟩
      simpa [hinc_eq T hTF] using hcol T hTF

end MultigraphColoring

/-! ### Main General Theorem: Every Edge in at Most Two Triangles -/

section AtMostTwoTriangles

/-- Common neighbors of `u` and `v` in `G` as a `Finset (Fin n)`. -/
noncomputable def commonNeighborsFinset {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    Finset (Fin n) :=
  letI := Classical.decRel G.Adj
  Finset.univ.filter (fun w : Fin n ↦ G.Adj u w ∧ G.Adj v w)

private lemma mem_commonNeighborsFinset {n : ℕ} (G : SimpleGraph (Fin n)) {u v w : Fin n} :
    w ∈ commonNeighborsFinset G u v ↔ G.Adj u w ∧ G.Adj v w := by
  classical
  simp [commonNeighborsFinset]

/-- Under the hypothesis that every edge of `G` lies in at most `2` triangles,
every clique of `G` has cardinality at most `4`. -/
private lemma card_le_four_of_edge_in_at_most_two_triangles {n : ℕ} (G : SimpleGraph (Fin n))
    (h2 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 2)
    {c : Finset (Fin n)} (hc : G.IsClique (c : Set (Fin n))) :
    c.card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  rcases Finset.one_lt_card.mp (by omega : 1 < c.card) with ⟨u, hu, v, hv, huv⟩
  have hsub : (c.erase u).erase v ⊆ commonNeighborsFinset G u v := by
    intro w hw
    have hwv : w ≠ v := Finset.ne_of_mem_erase hw
    have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
    have hwc : w ∈ c := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    exact (mem_commonNeighborsFinset G).mpr ⟨hc hu hwc hwu.symm, hc hv hwc hwv.symm⟩
  have hv_in : v ∈ c.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hcard_er : ((c.erase u).erase v).card = c.card - 2 := by
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu]
    omega
  have hle := (Finset.card_le_card hsub).trans (h2 u v (hc hu hv huv))
  omega

/-- If `K` is a 4-clique of `G` and every edge lies in at most `2` triangles, then every
common neighbor of any two distinct vertices of `K` already belongs to `K`. -/
private lemma k4_common_neighbor_mem {n : ℕ} (G : SimpleGraph (Fin n))
    (h2 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 2)
    {K : Finset (Fin n)} (hK : G.IsClique (K : Set (Fin n))) (hK4 : K.card = 4)
    {u v w : Fin n} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v)
    (huw : G.Adj u w) (hvw : G.Adj v w) :
    w ∈ K := by
  let cn := commonNeighborsFinset G u v
  have hsub : (K.erase u).erase v ⊆ cn := by
    intro x hx
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxK : x ∈ K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    exact (mem_commonNeighborsFinset G).mpr ⟨hK hu hxK hxu.symm, hK hv hxK hxv.symm⟩
  have hv_in : v ∈ K.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hcard_er : ((K.erase u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu, hK4]
  have hcn_le : cn.card ≤ 2 := h2 u v (hK hu hv huv)
  have heq : (K.erase u).erase v = cn :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hw_cn : w ∈ cn := (mem_commonNeighborsFinset G).mpr ⟨huw, hvw⟩
  rw [← heq] at hw_cn
  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_cn)

/-- Two 4-cliques sharing an edge must be equal under the `≤ 2` triangles per edge hypothesis. -/
private lemma k4_eq_of_share_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (h2 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 2)
    {K1 K2 : Finset (Fin n)} (hK1 : G.IsClique (K1 : Set (Fin n))) (hK1_4 : K1.card = 4)
    (hK2 : G.IsClique (K2 : Set (Fin n))) (hK2_4 : K2.card = 4)
    {u v : Fin n} (hu1 : u ∈ K1) (hv1 : v ∈ K1) (hu2 : u ∈ K2) (hv2 : v ∈ K2) (huv : u ≠ v) :
    K1 = K2 := by
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro w hw1
  by_cases hwu : w = u
  · exact hwu ▸ hu2
  by_cases hwv : w = v
  · exact hwv ▸ hv2
  exact k4_common_neighbor_mem G h2 hK2 hK2_4 hu2 hv2 huv (hK1 hu1 hw1 (Ne.symm hwu))
    (hK1 hv1 hw1 (Ne.symm hwv))

/-- Canonical edge of a 4-clique `K`: the edge between the two smallest elements of `K`. -/
private def k4CanonEdge {n : ℕ} (K : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ hne : K.Nonempty,
    let a := K.min' hne
    ∃ hne2 : (K.erase a).Nonempty,
      let b := (K.erase a).min' hne2
      (u = a ∧ v = b) ∨ (u = b ∧ v = a)

/-- General verified theorem for Erdős #151:
If every edge of `G` lies in at most `2` triangles, then `τ(G) ≤ n - H(n)`. -/
theorem erdos_151_of_edge_in_at_most_two_triangles (n : ℕ) (G : SimpleGraph (Fin n))
    (h2 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 2) :
    cliqueTransversalNumber G ≤ n - H n := by
  classical
  let triEdges : Finset (Fin n) → Finset (Sym2 (Fin n)) := fun T ↦
    T.offDiag.image (fun p ↦ s(p.1, p.2))
  have hmem_triEdges : ∀ (T : Finset (Fin n)) (u v : Fin n),
      s(u, v) ∈ triEdges T ↔ u ∈ T ∧ v ∈ T ∧ u ≠ v := by
    intro T u v
    simp only [triEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists, Sym2.eq_iff]
    constructor
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨ha, hb, hab⟩
      · exact ⟨hb, ha, hab.symm⟩
    · rintro ⟨hu, hv, huv⟩
      exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
  have htriEdges_card : ∀ (T : Finset (Fin n)), T.card = 3 → (triEdges T).card = 3 := by
    intro T hT3
    rcases Finset.card_eq_three.mp hT3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have heq : triEdges {a, b, c} = {s(a, b), s(a, c), s(b, c)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [hmem_triEdges]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨hu, hv, huv⟩
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
            simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    rw [heq]
    have h1 : s(a, b) ≠ s(a, c) := by
      intro h; simp only [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hbc h
      · exact hac h
    have h2' : s(a, b) ≠ s(b, c) := by
      intro h; simp only [Sym2.eq_iff] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hab h
      · exact hac h
    have h3' : s(a, c) ≠ s(b, c) := by
      intro h; simp only [Sym2.eq_iff] at h
      rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact hab h
      · exact hbc h.symm
    rw [Finset.card_insert_of_notMem (by simp [h1, h2']),
        Finset.card_insert_of_notMem (by simp [h3']), Finset.card_singleton]
  let M3 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun T ↦ IsMaximalClique G T ∧ T.card = 3)
  let F : Finset (Finset (Sym2 (Fin n))) := M3.image triEdges
  have hF3 : ∀ E3 ∈ F, E3.card = 3 := by
    intro E3 hE3
    rcases Finset.mem_image.mp hE3 with ⟨T, hTM3, rfl⟩
    exact htriEdges_card T (Finset.mem_filter.mp hTM3).2.2
  have hFdeg2 : ∀ e : Sym2 (Fin n), (F.filter (fun E3 ↦ e ∈ E3)).card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hadj : G.Adj u v
      · let cn := commonNeighborsFinset G u v
        have hsub : F.filter (fun E3 ↦ s(u, v) ∈ E3) ⊆
            cn.image (fun w ↦ triEdges ({u, v, w} : Finset (Fin n))) := by
          intro E3 hE3
          rcases Finset.mem_filter.mp hE3 with ⟨hE3F, huv_E3⟩
          rcases Finset.mem_image.mp hE3F with ⟨T, hTM3, rfl⟩
          have hT_max := (Finset.mem_filter.mp hTM3).2.1
          have hT3 := (Finset.mem_filter.mp hTM3).2.2
          rcases (hmem_triEdges T u v).mp huv_E3 with ⟨huT, hvT, huv⟩
          have hrem : ((T.erase u).erase v).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvT⟩),
                Finset.card_erase_of_mem huT, hT3]
          rcases Finset.card_eq_one.mp hrem with ⟨w, hw_eq⟩
          have hw_mem : w ∈ (T.erase u).erase v := by rw [hw_eq]; simp
          have hwv : w ≠ v := Finset.ne_of_mem_erase hw_mem
          have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
          have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
          have hTeq : T = {u, v, w} := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx
              by_cases hxu : x = u
              · exact Or.inl hxu
              by_cases hxv : x = v
              · exact Or.inr (Or.inl hxv)
              have hx' : x ∈ (T.erase u).erase v :=
                Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
              rw [hw_eq, Finset.mem_singleton] at hx'
              exact Or.inr (Or.inr hx')
            · rintro (rfl | rfl | rfl) <;> assumption
          refine Finset.mem_image.mpr ⟨w, ?_, by rw [hTeq]⟩
          exact (mem_commonNeighborsFinset G).mpr
            ⟨hT_max.1 huT hwT hwu.symm, hT_max.1 hvT hwT hwv.symm⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (h2 u v hadj))
      · have hemp : F.filter (fun E3 ↦ s(u, v) ∈ E3) = ∅ := by
          ext E3
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hE3F huv_E3
          rcases Finset.mem_image.mp hE3F with ⟨T, hTM3, rfl⟩
          rcases (hmem_triEdges T u v).mp huv_E3 with ⟨huT, hvT, huv⟩
          exact hadj ((Finset.mem_filter.mp hTM3).2.1.1 huT hvT huv)
        rw [hemp]; simp
  rcases hypergraph3_deg2_two_color F.card F rfl hF3 hFdeg2 with ⟨colF, hcolF⟩
  let adj' : Fin n → Fin n → Prop := fun u v ↦
    G.Adj u v ∧
      if _ : ∃ K : Finset (Fin n),
          G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ u ∈ K ∧ v ∈ K then
        ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card = 4 → u ∈ K → v ∈ K →
          k4CanonEdge K u v
      else if ∃ T ∈ M3, u ∈ T ∧ v ∈ T then
        colF s(u, v) = true
      else
        True
  have hadj'_symm : Std.Symm adj' := ⟨fun u v ⟨hadj, hcond⟩ ↦ by
    refine ⟨hadj.symm, ?_⟩
    have hK_iff :
        (∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ v ∈ K ∧ u ∈ K) ↔
        (∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ u ∈ K ∧ v ∈ K) := by
      constructor <;> rintro ⟨K, h1, h2', h3', h4'⟩ <;> exact ⟨K, h1, h2', h4', h3'⟩
    have hM3_iff : (∃ T ∈ M3, v ∈ T ∧ u ∈ T) ↔ (∃ T ∈ M3, u ∈ T ∧ v ∈ T) := by
      constructor <;> rintro ⟨T, hT, h1, h2'⟩ <;> exact ⟨T, hT, h2', h1⟩
    by_cases hK : ∃ K : Finset (Fin n),
        G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ u ∈ K ∧ v ∈ K
    · simp only [hK, ↓reduceDIte] at hcond
      simp only [hK_iff.mpr hK, ↓reduceDIte]
      intro K hKc hK4 hvK huK
      rcases hcond K hKc hK4 huK hvK with ⟨hne, hne2, h1 | h2'⟩
      · exact ⟨hne, hne2, Or.inr ⟨h1.2, h1.1⟩⟩
      · exact ⟨hne, hne2, Or.inl ⟨h2'.2, h2'.1⟩⟩
    · simp only [hK, ↓reduceDIte] at hcond
      have hK' : ¬ ∃ K : Finset (Fin n),
          G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ v ∈ K ∧ u ∈ K := fun h ↦ hK (hK_iff.mp h)
      simp only [hK', ↓reduceDIte]
      by_cases hM : ∃ T ∈ M3, u ∈ T ∧ v ∈ T
      · simp only [hM, ↓reduceIte] at hcond
        simp only [hM3_iff.mpr hM, ↓reduceIte]
        simpa [Sym2.eq_swap] using hcond
      · have hM' : ¬ ∃ T ∈ M3, v ∈ T ∧ u ∈ T := fun h ↦ hM (hM3_iff.mp h)
        simp only [hM', ↓reduceIte]⟩
  have hadj'_loopless : Std.Irrefl adj' := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩
  let G' : SimpleGraph (Fin n) := { Adj := adj', symm := hadj'_symm, loopless := hadj'_loopless }
  apply erdos_151_of_triangleFree_hitting_subgraph G G'
  · intro T hT
    have hT3 : T.card = 3 := hT.card_eq
    rcases Finset.card_eq_three.mp hT3 with ⟨a, b, c, hab, hac, hbc, hTeq⟩
    subst hTeq
    have ha : a ∈ ({a, b, c} : Finset (Fin n)) := by simp
    have hb : b ∈ ({a, b, c} : Finset (Fin n)) := by simp
    have hc : c ∈ ({a, b, c} : Finset (Fin n)) := by simp
    have hab' : G'.Adj a b := hT.isClique ha hb hab
    have hac' : G'.Adj a c := hT.isClique ha hc hac
    have hbc' : G'.Adj b c := hT.isClique hb hc hbc
    have hT_G : G.IsClique (({a, b, c} : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      exact (hT.isClique hx hy hxy).1
    by_cases hmax : IsMaximalClique G ({a, b, c} : Finset (Fin n))
    · have hTM3 : ({a, b, c} : Finset (Fin n)) ∈ M3 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax, hT3⟩
      have hnoK4 : ∀ x ∈ ({a, b, c} : Finset (Fin n)), ∀ y ∈ ({a, b, c} : Finset (Fin n)),
          x ≠ y → ¬ ∃ K : Finset (Fin n),
            G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ x ∈ K ∧ y ∈ K := by
        rintro x hx y hy hxy ⟨K, hKc, hK4, hxK, hyK⟩
        have hsubK : ({a, b, c} : Finset (Fin n)) ⊆ K := by
          intro z hz
          by_cases hzx : z = x
          · exact hzx ▸ hxK
          by_cases hzy : z = y
          · exact hzy ▸ hyK
          exact k4_common_neighbor_mem G h2 hKc hK4 hxK hyK hxy
            (hT_G hx hz (Ne.symm hzx)) (hT_G hy hz (Ne.symm hzy))
        have heq := hmax.2 K hKc hsubK
        rw [heq] at hK4; omega
      have hfalse := (hcolF (triEdges {a, b, c}) (Finset.mem_image.mpr ⟨_, hTM3, rfl⟩)).2
      rcases hfalse with ⟨e, he_in, hce⟩
      induction e using Sym2.ind with
      | _ x y =>
        rcases (hmem_triEdges _ x y).mp he_in with ⟨hx, hy, hxy⟩
        have hxy' : G'.Adj x y := hT.isClique hx hy hxy
        have hcond := hxy'.2
        simp only [hnoK4 x hx y hy hxy, ↓reduceDIte] at hcond
        have hM : ∃ T0 ∈ M3, x ∈ T0 ∧ y ∈ T0 := ⟨{a, b, c}, hTM3, hx, hy⟩
        simp only [hM, ↓reduceIte] at hcond
        rw [hce] at hcond; exact Bool.false_ne_true hcond
    · have hexK : ∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧
          ({a, b, c} : Finset (Fin n)) ⊆ K := by
        unfold IsMaximalClique at hmax
        push Not at hmax
        rcases hmax hT_G with ⟨K, hKc, hsubK, hneK⟩
        have hle4 := card_le_four_of_edge_in_at_most_two_triangles G h2 hKc
        have hlt : ({a, b, c} : Finset (Fin n)).card < K.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubK, hneK.symm⟩)
        exact ⟨K, hKc, by omega, hsubK⟩
      rcases hexK with ⟨K, hKc, hK4, hsubK⟩
      have haK : a ∈ K := hsubK ha
      have hbK : b ∈ K := hsubK hb
      have hcK : c ∈ K := hsubK hc
      have hcan : ∀ x y, x ∈ K → y ∈ K → G'.Adj x y → k4CanonEdge K x y := by
        intro x y hxK hyK hxy'
        have hcond := hxy'.2
        have hKex : ∃ K0 : Finset (Fin n),
            G.IsClique (K0 : Set (Fin n)) ∧ K0.card = 4 ∧ x ∈ K0 ∧ y ∈ K0 :=
          ⟨K, hKc, hK4, hxK, hyK⟩
        simp only [hKex, ↓reduceDIte] at hcond
        exact hcond K hKc hK4 hxK hyK
      rcases hcan a b haK hbK hab' with ⟨hne, hne2, hab_c⟩
      rcases hcan a c haK hcK hac' with ⟨_, _, hac_c⟩
      rcases hab_c with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩ <;>
        rcases hac_c with ⟨ha_eq2, hc_eq⟩ | ⟨ha_eq2, hc_eq⟩
      · exact hbc (hb_eq.trans hc_eq.symm)
      · exact hab (ha_eq2.trans hb_eq.symm)
      · exact hab (ha_eq2.trans hb_eq.symm)
      · exact hbc (hb_eq.trans hc_eq.symm)
  · intro c hc hc2
    have hle4 := card_le_four_of_edge_in_at_most_two_triangles G h2 hc.1
    have hcases : c.card = 2 ∨ c.card = 3 ∨ c.card = 4 := by omega
    rcases hcases with hc_eq2 | hc_eq3 | hc_eq4
    · rcases Finset.card_eq_two.mp hc_eq2 with ⟨u, v, huv, rfl⟩
      refine ⟨u, by simp, v, by simp, hc.1 (by simp) (by simp) huv, ?_⟩
      have hnoK4 : ¬ ∃ K : Finset (Fin n),
          G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ u ∈ K ∧ v ∈ K := by
        rintro ⟨K, hKc, hK4, huK, hvK⟩
        have hsub : ({u, v} : Finset (Fin n)) ⊆ K := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have heq := hc.2 K hKc hsub
        rw [heq] at hK4; rw [Finset.card_pair huv] at hK4; omega
      have hnoM3 : ¬ ∃ T ∈ M3, u ∈ T ∧ v ∈ T := by
        rintro ⟨T, hTM3, huT, hvT⟩
        have hT_max := (Finset.mem_filter.mp hTM3).2.1
        have hT3 := (Finset.mem_filter.mp hTM3).2.2
        have hsub : ({u, v} : Finset (Fin n)) ⊆ T := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have heq := hc.2 T hT_max.1 hsub
        rw [heq] at hT3; rw [Finset.card_pair huv] at hT3; omega
      simp [hnoK4, hnoM3]
    · have hcM3 : c ∈ M3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hc_eq3⟩
      rcases (hcolF (triEdges c) (Finset.mem_image.mpr ⟨c, hcM3, rfl⟩)).1 with ⟨e, he_in, hce⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases (hmem_triEdges c u v).mp he_in with ⟨hu, hv, huv⟩
        refine ⟨u, hu, v, hv, hc.1 hu hv huv, ?_⟩
        have hnoK4 : ¬ ∃ K : Finset (Fin n),
            G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ u ∈ K ∧ v ∈ K := by
          rintro ⟨K, hKc, hK4, huK, hvK⟩
          have hsubK : c ⊆ K := by
            intro z hz
            by_cases hzu : z = u
            · exact hzu ▸ huK
            by_cases hzv : z = v
            · exact hzv ▸ hvK
            exact k4_common_neighbor_mem G h2 hKc hK4 huK hvK huv
              (hc.1 hu hz (Ne.symm hzu)) (hc.1 hv hz (Ne.symm hzv))
          have heq := hc.2 K hKc hsubK
          rw [heq] at hK4; omega
        have hM : ∃ T ∈ M3, u ∈ T ∧ v ∈ T := ⟨c, hcM3, hu, hv⟩
        simp [hnoK4, hM, hce]
    · have hne : c.Nonempty := Finset.card_pos.mp (by omega)
      let a := c.min' hne
      have ha : a ∈ c := Finset.min'_mem c hne
      have hne2 : (c.erase a).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have h1 := Finset.card_erase_of_mem ha
        rw [hemp, Finset.card_empty] at h1; omega
      let b := (c.erase a).min' hne2
      have hb_er : b ∈ c.erase a := Finset.min'_mem _ hne2
      have hb : b ∈ c := Finset.mem_of_mem_erase hb_er
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb_er).symm
      refine ⟨a, ha, b, hb, hc.1 ha hb hab, ?_⟩
      have hKex : ∃ K : Finset (Fin n),
          G.IsClique (K : Set (Fin n)) ∧ K.card = 4 ∧ a ∈ K ∧ b ∈ K :=
        ⟨c, hc.1, hc_eq4, ha, hb⟩
      simp only [hKex, ↓reduceDIte]
      intro K hKc hK4 haK hbK
      have heq : K = c := k4_eq_of_share_edge G h2 hKc hK4 hc.1 hc_eq4 haK hbK ha hb hab
      subst heq
      exact ⟨hne, hne2, Or.inl ⟨rfl, rfl⟩⟩

end AtMostTwoTriangles


/-! ### Minimal-Counterexample Reduction & Conditional Closure for `n ≤ 39` -/

section MinimalCounterexampleReduction

/-- Monotonicity of `H`: if `m ≤ n`, then `H m ≤ H n`. -/
theorem H_mono {m n : ℕ} (hmn : m ≤ n) : H m ≤ H n := by
  unfold H
  apply csSup_le ⟨0, zero_mem_H_set m⟩
  intro k hk
  apply le_csSup (bddAbove_H_set n)
  intro G hG
  let f : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  let Gm : SimpleGraph (Fin m) := G.comap f
  have hGm : Gm.CliqueFree 3 := by
    intro s hs
    apply hG (s.map f)
    refine ⟨?_, by simp [hs.card_eq]⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (congrArg f h)
    exact hs.isClique ha hb hab
  rcases hk Gm hGm with ⟨s, hs⟩
  refine ⟨s.map f, ?_, by simp [hs.card_eq]⟩
  intro x hx y hy hxy hadj
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h ↦ hxy (congrArg f h)
  exact hs.isIndepSet ha hb hab hadj

/-- Induced subgraph of `G` on a vertex subset `U : Finset (Fin n)`, reindexed to `Fin U.card`
via `U.equivFin`. -/
private noncomputable def inducedFinGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) : SimpleGraph (Fin U.card) :=
  G.comap (fun i ↦ ((U.equivFin.symm i) : Fin n))

/-- Pulling back a set `s` avoiding all maximal cliques (`≥ 2`) of `inducedFinGraph G U`
gives a subset `S ⊆ U` of the same cardinality avoiding all maximal cliques (`≥ 2`) of `G`
contained in `U`. -/
private lemma exists_avoiding_subset_of_induced {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n))
    (hU : cliqueTransversalNumber (inducedFinGraph G U) ≤ U.card - H U.card) :
    ∃ S : Finset (Fin n), S ⊆ U ∧ H U.card ≤ S.card ∧
      ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card → ¬ (c ⊆ S) := by
  classical
  rw [erdos_151_complement_iff] at hU
  rcases hU with ⟨s, hsH, hsno⟩
  let emb : Fin U.card ↪ Fin n :=
    ⟨fun i ↦ ((U.equivFin.symm i) : Fin n),
      fun i j hij ↦ U.equivFin.symm.injective (Subtype.ext hij)⟩
  let S : Finset (Fin n) := s.map emb
  refine ⟨S, ?_, by simpa [S] using hsH, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (U.equivFin.symm i).property
  · intro c hc hc2 hcS
    have hcU : c ⊆ U := hcS.trans (by
      intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact (U.equivFin.symm i).property)
    -- Preimage of c under emb
    let c' : Finset (Fin U.card) := s.filter (fun i ↦ emb i ∈ c)
    have hmem_c' : ∀ i : Fin U.card, i ∈ c' ↔ emb i ∈ c := by
      intro i
      simp only [c', Finset.mem_filter]
      constructor
      · exact fun h ↦ h.2
      · intro hi
        have hiS : emb i ∈ S := hcS hi
        rcases Finset.mem_map.mp hiS with ⟨j, hj, hji⟩
        have : j = i := emb.injective hji
        exact ⟨this ▸ hj, hi⟩
    have hc'_map : c'.map emb = c := by
      ext x
      simp only [Finset.mem_map, hmem_c']
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have heq_emb : emb (U.equivFin ⟨x, hcU hx⟩) = x := by
          change ((U.equivFin.symm (U.equivFin ⟨x, hcU hx⟩)) : Fin n) = x
          simp
        exact ⟨U.equivFin ⟨x, hcU hx⟩, heq_emb.symm ▸ hx, heq_emb⟩
    have hc'_card : 2 ≤ c'.card := by
      have : c'.card = c.card := by simpa [hc'_map] using (Finset.card_map emb (s := c')).symm
      omega
    have hc'_max : IsMaximalClique (inducedFinGraph G U) c' := by
      refine ⟨?_, ?_⟩
      · intro i hi j hj hij
        exact hc.1 ((hmem_c' i).mp hi) ((hmem_c' j).mp hj) (fun h ↦ hij (emb.injective h))
      · intro d hd hc'd
        have hd_cl : G.IsClique ((d.map emb : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
          exact hd hi hj (fun h ↦ hxy (congrArg emb h))
        have hc_sub : c ⊆ d.map emb := by
          rw [← hc'_map]
          exact Finset.map_subset_map.mpr hc'd
        have heq_map : d.map emb = c := hc.2 (d.map emb) hd_cl hc_sub
        ext i
        rw [hmem_c' i, ← heq_map, Finset.mem_map]
        exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ ↦ (emb.injective hji) ▸ hj⟩
    have hc'_sub_s : c' ⊆ s := Finset.filter_subset _ s
    exact hsno c' hc'_max hc'_card hc'_sub_s

/-- Vertex-deletion monotonicity: if `H (n - 1) = H n` and Erdős #151 holds for `n - 1`,
then it holds for `n`. -/
theorem erdos_151_of_H_eq_pred {n : ℕ} (hn : 1 ≤ n)
    (hHeq : H (n - 1) = H n)
    (ih : ∀ G' : SimpleGraph (Fin (n - 1)), cliqueTransversalNumber G' ≤ (n - 1) - H (n - 1))
    (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - H n := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  let U : Finset (Fin n) := Finset.univ.erase v0
  have hUcard : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v0)]
    simp
  have hU : cliqueTransversalNumber (inducedFinGraph G U) ≤ U.card - H U.card := by
    let e : Fin U.card ≃ Fin (n - 1) := finCongr hUcard
    let G' : SimpleGraph (Fin (n - 1)) := (inducedFinGraph G U).comap e.symm
    have hG' := ih G'
    rw [erdos_151_complement_iff] at hG' ⊢
    rcases hG' with ⟨s, hsH, hsno⟩
    refine ⟨s.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.card_map, hUcard]; exact hsH
    · intro c hc hc2 hcs
      let c' : Finset (Fin (n - 1)) := c.map e.toEmbedding
      have hc'2 : 2 ≤ c'.card := by simpa [c'] using hc2
      have hc'_sub : c' ⊆ s := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
        have hi' := hcs hi
        rcases Finset.mem_map.mp hi' with ⟨y, hy, hyi⟩
        have : e i = y := by simpa using congrArg e hyi.symm
        exact this ▸ hy
      have hc'_max : IsMaximalClique G' c' := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h ↦ hxy (congrArg e h)
          have hadj := hc.1 hi hj hij
          simpa [G'] using hadj
        · intro d hd hc'd
          have hd_cl : (inducedFinGraph G U).IsClique
              ((d.map e.symm.toEmbedding : Finset (Fin U.card)) : Set (Fin U.card)) := by
            intro i hi j hj hij
            rcases Finset.mem_map.mp hi with ⟨x, hx, rfl⟩
            rcases Finset.mem_map.mp hj with ⟨y, hy, rfl⟩
            exact hd hx hy (fun h ↦ hij (congrArg e.symm h))
          have hc_sub : c ⊆ d.map e.symm.toEmbedding := by
            intro i hi
            have hei : e i ∈ d := hc'd (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
            exact Finset.mem_map.mpr ⟨e i, hei, by simp⟩
          have heq := hc.2 _ hd_cl hc_sub
          ext x
          simp only [c', Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · intro hx
            have hx' : e.symm x ∈ c := heq ▸ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
            exact ⟨e.symm x, hx', by simp⟩
          · rintro ⟨i, hi, rfl⟩
            exact hc'd (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      exact hsno c' hc'_max hc'2 hc'_sub
  rcases exists_avoiding_subset_of_induced G U hU with ⟨S, _, hSH, hSno⟩
  rw [erdos_151_complement_iff]
  refine ⟨S, ?_, hSno⟩
  rw [hUcard, hHeq] at hSH
  exact hSH

/-- Open neighborhood of `v` contains no maximal clique of `G` (since `v` extends any clique
inside `N(v)`). -/
private lemma neighborFinset_avoids_maximal_cliques {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card →
      ¬ (c ⊆ letI := Classical.decRel G.Adj; Finset.univ.filter (G.Adj v)) := by
  classical
  intro c hc _ hsub
  have hv_not : v ∉ c := by
    intro hvc
    have := (Finset.mem_filter.mp (hsub hvc)).2
    exact G.loopless.irrefl v this
  have hcl : G.IsClique ((insert v c : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact (Finset.mem_filter.mp (hsub hy)).2
    · exact ((Finset.mem_filter.mp (hsub hx)).2).symm
    · exact hc.1 hx hy hxy
  have heq := hc.2 (insert v c) hcl (Finset.subset_insert v c)
  have : v ∈ c := heq ▸ Finset.mem_insert_self v c
  exact hv_not this

/-- Minimal-counterexample reduction step (Veljjanoski / AlyciaBHZ):
Suppose Erdős #151 holds for all orders `m < n`, and there exists `r < n` such that
`H n ≤ H r + 1` and `H n + r ≤ n + 3` (i.e. `k - 1 - g ≤ 2` for `k = H n`, `g = n - r`).
Then Erdős #151 holds for every graph `G` on `Fin n`. -/
theorem erdos_151_of_step_gap {n r : ℕ}
    (ih : ∀ m < n, ∀ G' : SimpleGraph (Fin m), cliqueTransversalNumber G' ≤ m - H m)
    (hr : r < n)
    (hHr : H n ≤ H r + 1)
    (hgap : H n + r ≤ n + 3)
    (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - H n := by
  classical
  by_contra hfail
  -- Every avoiding set S of G has S.card < H n
  have hno_big : ∀ S : Finset (Fin n),
      (∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card → ¬ (c ⊆ S)) →
      S.card + 1 ≤ H n := by
    intro S hS
    by_contra hge
    push Not at hge
    exact hfail ((erdos_151_complement_iff n G).mpr ⟨S, by omega, hS⟩)
  -- We will show every edge of G lies in at most 2 triangles, contradicting hfail via our theorem!
  apply hfail
  apply erdos_151_of_edge_in_at_most_two_triangles n G
  intro v u hvu
  -- Open neighborhood Nv, isolated part Iv, non-isolated part Pv
  let Nv : Finset (Fin n) := Finset.univ.filter (G.Adj v)
  have hNv_card : Nv.card + 1 ≤ H n :=
    hno_big Nv (neighborFinset_avoids_maximal_cliques G v)
  let Pv : Finset (Fin n) := Nv.filter (fun x ↦ ∃ y ∈ Nv, G.Adj x y)
  let Iv : Finset (Fin n) := Nv \ Pv
  -- Minimum clique transversal Tp of the induced graph G[Pv]
  let GP : SimpleGraph (Fin Pv.card) := inducedFinGraph G Pv
  rcases exists_min_cliqueTransversal GP with ⟨tp, htp, htp_card⟩
  let embP : Fin Pv.card ↪ Fin n :=
    ⟨fun i ↦ ((Pv.equivFin.symm i) : Fin n),
      fun i j hij ↦ Pv.equivFin.symm.injective (Subtype.ext hij)⟩
  let Tp : Finset (Fin n) := tp.map embP
  have hTp_sub : Tp ⊆ Pv := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact (Pv.equivFin.symm i).property
  have hTp_card : Tp.card = cliqueTransversalNumber GP := by
    rw [Finset.card_map, htp_card]
  -- D = Iv ∪ Tp meets every maximal clique (of size ≥ 1) of G[Nv]
  let D : Finset (Fin n) := Iv ∪ Tp
  have hD_sub_Nv : D ⊆ Nv := by
    apply Finset.union_subset (Finset.sdiff_subset)
    exact hTp_sub.trans (Finset.filter_subset _ Nv)
  have hIv_Tp_disj : Disjoint Iv Tp := by
    rw [Finset.disjoint_left]
    intro x hxIv hxTp
    exact (Finset.mem_sdiff.mp hxIv).2 (hTp_sub hxTp)
  have hD_card : D.card = Iv.card + Tp.card := Finset.card_union_of_disjoint hIv_Tp_disj
  have hNv_split : Nv.card = Iv.card + Pv.card := by
    have h1 : Nv = Iv ∪ Pv := (Finset.sdiff_union_of_subset (Finset.filter_subset _ Nv)).symm
    have hdisj : Disjoint Iv Pv := Finset.sdiff_disjoint
    exact (congrArg Finset.card h1).trans (Finset.card_union_of_disjoint hdisj)
  -- Delete {v} ∪ D from G; call the remaining vertex set U
  let U : Finset (Fin n) := Finset.univ \ insert v D
  have hv_not_D : v ∉ D := by
    intro hvD
    exact G.loopless.irrefl v (Finset.mem_filter.mp (hD_sub_Nv hvD)).2
  have hU_lt : U.card < n := by
    have h1 : U.card = n - (insert v D).card := by
      dsimp only [U]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
      simp
    have h2 : (insert v D).card = D.card + 1 := Finset.card_insert_of_notMem hv_not_D
    have h3 : (insert v D).card ≤ n := by simpa using Finset.card_le_univ (insert v D)
    omega
  have hU_card : U.card = n - 1 - D.card := by
    have h1 : U.card = n - (insert v D).card := by
      dsimp only [U]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
      simp
    rw [h1, Finset.card_insert_of_notMem hv_not_D]
    omega
  -- Apply IH to G[U] to obtain avoiding set S ⊆ U with H U.card ≤ S.card
  rcases exists_avoiding_subset_of_induced G U (ih U.card hU_lt (inducedFinGraph G U)) with
    ⟨S, hSU, hSH, hSno⟩
  have hv_not_S : v ∉ S := fun hvS ↦
    (Finset.mem_sdiff.mp (hSU hvS)).2 (Finset.mem_insert_self v D)
  -- Claim: insert v S avoids every maximal clique of G of size ≥ 2!
  have hvS_avoids : ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card → ¬ (c ⊆ insert v S) := by
    intro c hc hc2 hsub
    by_cases hvc : v ∈ c
    · -- c' = c.erase v is a nonempty maximal clique of G[Nv], hence meets D!
      let c' := c.erase v
      have hc'_sub_Nv : c' ⊆ Nv := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          hc.1 hvc (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm⟩
      have hc'_ne : c'.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have h1 : c'.card = c.card - 1 := Finset.card_erase_of_mem hvc
        rw [hemp, Finset.card_empty] at h1; omega
      -- Show c' meets D
      have hmeet_D : ∃ w ∈ c', w ∈ D := by
        by_cases hc'1 : c'.card = 1
        · rcases Finset.card_eq_one.mp hc'1 with ⟨w, hw_eq⟩
          have hw_c' : w ∈ c' := by rw [hw_eq]; simp
          have hw_Nv : w ∈ Nv := hc'_sub_Nv hw_c'
          -- w must be isolated in G[Nv] (otherwise {v, w, y} is a larger clique containing c!)
          have hw_Iv : w ∈ Iv := by
            rw [Finset.mem_sdiff]
            refine ⟨hw_Nv, ?_⟩
            intro hw_Pv
            rcases (Finset.mem_filter.mp hw_Pv).2 with ⟨y, hyNv, hwy⟩
            have hy_not_c : y ∉ c := by
              intro hyc
              have hyv : y ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ (Finset.mem_filter.mp hyNv).2)
              have hy_c' : y ∈ c' := Finset.mem_erase.mpr ⟨hyv, hyc⟩
              rw [hw_eq, Finset.mem_singleton] at hy_c'
              exact G.loopless.irrefl w (hy_c' ▸ hwy)
            have hcl : G.IsClique ((insert y c : Finset (Fin n)) : Set (Fin n)) := by
              intro a ha b hb hab
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
              have hceq : c = {v, w} := by
                ext z
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hz
                  by_cases hzv : z = v
                  · exact Or.inl hzv
                  · have hz' : z ∈ c' := Finset.mem_erase.mpr ⟨hzv, hz⟩
                    rw [hw_eq, Finset.mem_singleton] at hz'
                    exact Or.inr hz'
                · rintro (rfl | rfl)
                  · exact hvc
                  · exact Finset.mem_of_mem_erase hw_c'
              rw [hceq] at ha hb
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
              · exact absurd rfl hab
              · exact ((Finset.mem_filter.mp hyNv).2).symm
              · exact hwy.symm
              · exact (Finset.mem_filter.mp hyNv).2
              · exact absurd rfl hab
              · exact hc.1 hvc (Finset.mem_of_mem_erase hw_c') (Finset.ne_of_mem_erase hw_c').symm
              · exact hwy
              · exact hc.1 (Finset.mem_of_mem_erase hw_c') hvc (Finset.ne_of_mem_erase hw_c')
              · exact absurd rfl hab
            have heq := hc.2 (insert y c) hcl (Finset.subset_insert y c)
            exact hy_not_c (heq ▸ Finset.mem_insert_self y c)
          exact ⟨w, hw_c', Finset.mem_union_left Tp hw_Iv⟩
        · -- c'.card ≥ 2 => c' ⊆ Pv and c' corresponds to a maximal clique of GP, so Tp meets c'!
          have hc'2 : 2 ≤ c'.card := by
            have := Finset.card_pos.mpr hc'_ne; omega
          have hc'_sub_Pv : c' ⊆ Pv := by
            intro x hx
            refine Finset.mem_filter.mpr ⟨hc'_sub_Nv hx, ?_⟩
            have hne' : (c'.erase x).Nonempty := by
              rw [← Finset.ne_empty_iff_nonempty]
              intro hemp
              have h1 := Finset.card_erase_of_mem hx
              rw [hemp, Finset.card_empty] at h1; omega
            rcases hne' with ⟨y, hy⟩
            exact ⟨y, hc'_sub_Nv (Finset.mem_of_mem_erase hy),
              hc.1 (Finset.mem_of_mem_erase hx)
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
                (Finset.ne_of_mem_erase hy).symm⟩
          let cp : Finset (Fin Pv.card) := Finset.univ.filter (fun i ↦ embP i ∈ c')
          have hcp_map : cp.map embP = c' := by
            ext x
            simp only [cp, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              have heq_emb : embP (Pv.equivFin ⟨x, hc'_sub_Pv hx⟩) = x := by
                change ((Pv.equivFin.symm (Pv.equivFin ⟨x, hc'_sub_Pv hx⟩)) : Fin n) = x
                simp
              exact ⟨Pv.equivFin ⟨x, hc'_sub_Pv hx⟩, heq_emb.symm ▸ hx, heq_emb⟩
          have hcp_card : 2 ≤ cp.card := by
            have : cp.card = c'.card := by simpa [hcp_map] using (Finset.card_map embP (s := cp)).symm
            omega
          have hcp_max : IsMaximalClique GP cp := by
            refine ⟨?_, ?_⟩
            · intro i hi j hj hij
              have hi' := (Finset.mem_filter.mp hi).2
              have hj' := (Finset.mem_filter.mp hj).2
              exact hc.1 (Finset.mem_of_mem_erase hi') (Finset.mem_of_mem_erase hj')
                (fun h ↦ hij (embP.injective h))
            · intro d hd hcpd
              have hd_cl : G.IsClique ((insert v (d.map embP) : Finset (Fin n)) : Set (Fin n)) := by
                intro x hx y hy hxy
                simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
                  Finset.mem_map] at hx hy
                rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp
                    ((Finset.filter_subset _ Nv) (Pv.equivFin.symm j).property)).2
                · exact ((Finset.mem_filter.mp
                    ((Finset.filter_subset _ Nv) (Pv.equivFin.symm i).property)).2).symm
                · exact hd hi hj (fun h ↦ hxy (congrArg embP h))
              have hc_sub_ins : c ⊆ insert v (d.map embP) := by
                intro x hx
                by_cases hxv : x = v
                · simp [hxv]
                · have hx' : x ∈ c' := Finset.mem_erase.mpr ⟨hxv, hx⟩
                  rw [← hcp_map] at hx'
                  exact Finset.mem_insert_of_mem (Finset.map_subset_map.mpr hcpd hx')
              have heq_ins := hc.2 _ hd_cl hc_sub_ins
              ext i
              simp only [cp, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hi
                have hv_ne : embP i ≠ v := fun h ↦
                  G.loopless.irrefl v (h ▸ (Finset.mem_filter.mp
                    ((Finset.filter_subset _ Nv) (Pv.equivFin.symm i).property)).2)
                have hmem_c : embP i ∈ c :=
                  heq_ins ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
                exact Finset.mem_erase.mpr ⟨hv_ne, hmem_c⟩
              · intro hi
                exact hcpd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          rcases htp cp hcp_max hcp_card with ⟨i, hitp, hicp⟩
          exact ⟨embP i, (Finset.mem_filter.mp hicp).2,
            Finset.mem_union_right Iv (Finset.mem_map.mpr ⟨i, hitp, rfl⟩)⟩
      rcases hmeet_D with ⟨w, hwc', hwD⟩
      have hwc : w ∈ c := Finset.mem_of_mem_erase hwc'
      have hwv : w ≠ v := Finset.ne_of_mem_erase hwc'
      have hw_ins := hsub hwc
      rw [Finset.mem_insert] at hw_ins
      rcases hw_ins with rfl | hwS
      · exact hwv rfl
      · exact (Finset.mem_sdiff.mp (hSU hwS)).2 (Finset.mem_insert_of_mem hwD)
    · -- v ∉ c => c ⊆ S, contradicting hSno!
      have hcS : c ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hxS
        · exact absurd hx hvc
        · exact hxS
      exact hSno c hc hc2 hcS
  -- Therefore (insert v S).card + 1 ≤ H n, giving H U.card + 2 ≤ H n, hence U.card < r!
  have hvS_card : (insert v S).card + 1 ≤ H n := hno_big (insert v S) hvS_avoids
  rw [Finset.card_insert_of_notMem hv_not_S] at hvS_card
  have hHU_lt : H U.card + 2 ≤ H n := by omega
  have hU_lt_r : U.card < r := by
    by_contra hge
    push Not at hge
    have := H_mono hge
    omega
  -- Now bound β(GP) := Pv.card - cliqueTransversalNumber GP ≤ 2!
  have hbeta_le2 : Pv.card - cliqueTransversalNumber GP ≤ 2 := by
    have hD_le : D.card ≤ Nv.card := Finset.card_le_card hD_sub_Nv
    have hTp_le_Pv : cliqueTransversalNumber GP ≤ Pv.card := by
      rw [← hTp_card]; exact Finset.card_le_card hTp_sub
    omega
  -- Finally, commonNeighborsFinset G v u is a neighborhood inside GP, hence its card ≤ β(GP) ≤ 2!
  by_cases hcn_empty : (commonNeighborsFinset G v u) = ∅
  · rw [hcn_empty]; simp
  have hcn_ne : (commonNeighborsFinset G v u).Nonempty :=
    Finset.ne_empty_iff_nonempty.mp hcn_empty
  have hu_Nv : u ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩
  have hu_Pv : u ∈ Pv := by
    rcases hcn_ne with ⟨w, hw⟩
    rcases (mem_commonNeighborsFinset G).mp hw with ⟨hvw, huw⟩
    exact Finset.mem_filter.mpr ⟨hu_Nv, w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩, huw⟩
  have hcn_sub_Pv : commonNeighborsFinset G v u ⊆ Pv := by
    intro w hw
    rcases (mem_commonNeighborsFinset G).mp hw with ⟨hvw, huw⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩, u, hu_Nv, huw.symm⟩
  -- Pull back commonNeighborsFinset G v u into Fin Pv.card: it is disjoint from no... wait,
  -- it is the open neighborhood of u' in GP, hence avoids all maximal cliques of GP!
  let u' : Fin Pv.card := Pv.equivFin ⟨u, hu_Pv⟩
  let cnP : Finset (Fin Pv.card) := Finset.univ.filter (GP.Adj u')
  have hcnP_map : cnP.map embP = commonNeighborsFinset G v u := by
    ext w
    simp only [cnP, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_commonNeighborsFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi_Nv : embP i ∈ Nv := (Finset.filter_subset _ Nv) (Pv.equivFin.symm i).property
      have hu_eq : embP u' = u := by
        change ((Pv.equivFin.symm (Pv.equivFin ⟨u, hu_Pv⟩)) : Fin n) = u
        simp
      refine ⟨(Finset.mem_filter.mp hi_Nv).2, ?_⟩
      change G.Adj (embP u') (embP i) at hi
      rwa [hu_eq] at hi
    · rintro ⟨hvw, huw⟩
      have hw_Pv : w ∈ Pv := hcn_sub_Pv ((mem_commonNeighborsFinset G).mpr ⟨hvw, huw⟩)
      have hu_eq : embP u' = u := by
        change ((Pv.equivFin.symm (Pv.equivFin ⟨u, hu_Pv⟩)) : Fin n) = u
        simp
      have hw_eq : embP (Pv.equivFin ⟨w, hw_Pv⟩) = w := by
        change ((Pv.equivFin.symm (Pv.equivFin ⟨w, hw_Pv⟩)) : Fin n) = w
        simp
      refine ⟨Pv.equivFin ⟨w, hw_Pv⟩, ?_, hw_eq⟩
      change G.Adj (embP u') (embP (Pv.equivFin ⟨w, hw_Pv⟩))
      rw [hu_eq, hw_eq]; exact huw
  have hcnP_card : cnP.card = (commonNeighborsFinset G v u).card := by
    simpa [hcnP_map] using (Finset.card_map embP (s := cnP)).symm
  -- Since cnP avoids all maximal cliques of GP, its complement Finset.univ  cnP is a transversal of GP!
  have hcomp_trans : IsCliqueTransversal GP (Finset.univ \ cnP) := by
    intro c hc hc2
    by_contra hnone
    push Not at hnone
    apply neighborFinset_avoids_maximal_cliques GP u' c hc hc2
    intro x hxc
    by_contra hx_not
    have hx_in : x ∈ Finset.univ \ cnP := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
    exact hnone x hx_in hxc
  have htrans_le := cliqueTransversalNumber_le GP hcomp_trans
  have hcomp_card : (Finset.univ \ cnP).card = Pv.card - cnP.card := by
    rw [Finset.card_sdiff]
    simp
  have hcnP_le : cnP.card ≤ Pv.card := by simpa using Finset.card_le_univ cnP
  omega

/-- Classical Ramsey `R(3, k)` bounds up to `n ≤ 39`, stated as explicit hypotheses on `H`
(zero custom axioms). Each inequality `k ≤ H r` states `R(3, k) ≤ r` and `H (r - 1) ≤ k - 1`
states `R(3, k) ≥ r`. -/
structure KnownRamsey3BoundsUpTo39 : Prop where
  h_R3_1 : 1 ≤ H 1
  h_R3_2 : 2 ≤ H 3
  h_R3_3 : 3 ≤ H 6
  h_R3_4 : 4 ≤ H 9
  h_R3_5 : 5 ≤ H 14
  h_R3_6 : 6 ≤ H 18
  h_R3_7 : 7 ≤ H 23
  h_R3_8 : 8 ≤ H 28
  h_R3_9 : 9 ≤ H 36
  h_R3_2_lb : H 2 ≤ 1
  h_R3_3_lb : H 5 ≤ 2
  h_R3_4_lb : H 8 ≤ 3
  h_R3_5_lb : H 13 ≤ 4
  h_R3_6_lb : H 17 ≤ 5
  h_R3_7_lb : H 22 ≤ 6
  h_R3_8_lb : H 27 ≤ 7
  h_R3_9_lb : H 35 ≤ 8
  h_R3_10_lb : H 39 ≤ 9

/-- Conditional formal closure of Erdős Problem #151 for all `n ≤ 39`:
assuming the classical Ramsey bounds `R(3, k)` for `k ≤ 9` and `R(3, 10) ≥ 40`,
every simple graph `G` on `n ≤ 39` vertices satisfies `τ(G) ≤ n - H(n)`. -/
theorem erdos_151_le_39_of_ramsey_bounds (hR : KnownRamsey3BoundsUpTo39) :
    ∀ n ≤ 39, ∀ G : SimpleGraph (Fin n), cliqueTransversalNumber G ≤ n - H n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn G
    -- Helper: if H (n - 1) = H n and 1 ≤ n, close immediately by vertex deletion!
    have stepPred : 1 ≤ n → H (n - 1) = H n → cliqueTransversalNumber G ≤ n - H n := fun h1 heq ↦
      erdos_151_of_H_eq_pred h1 heq (fun G' ↦ ih (n - 1) (by omega) (by omega) G') G
    -- Helper: if n ≤ 2, G is vacuously triangle-free!
    have smallCase : n ≤ 2 → cliqueTransversalNumber G ≤ n - H n := fun hle2 ↦ by
      apply erdos_151_of_triangleFree n G
      intro s hs
      have hcard : s.card ≤ n := by simpa using Finset.card_le_univ s
      have := hs.card_eq
      omega
    -- Split by the exact Ramsey intervals [0..39]
    by_cases h02 : n ≤ 2
    · exact smallCase h02
    by_cases h3 : n = 3
    · subst h3
      have hH3 : H 3 = 2 := le_antisymm ((H_mono (by omega : 3 ≤ 5)).trans hR.h_R3_3_lb) hR.h_R3_2
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 1 < 3)
        (by have := hR.h_R3_1; omega) (by omega) G
    by_cases h45 : n ≤ 5
    · have h1 : H (n - 1) = 2 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 5)).trans hR.h_R3_3_lb)
          (hR.h_R3_2.trans (H_mono (by omega : 3 ≤ n - 1)))
      have h2 : H n = 2 :=
        le_antisymm ((H_mono h45).trans hR.h_R3_3_lb)
          (hR.h_R3_2.trans (H_mono (by omega : 3 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h6 : n = 6
    · subst h6
      have hH6 : H 6 = 3 := le_antisymm ((H_mono (by omega : 6 ≤ 8)).trans hR.h_R3_4_lb) hR.h_R3_3
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 3 < 6)
        (by have := hR.h_R3_2; omega) (by omega) G
    by_cases h78 : n ≤ 8
    · have h1 : H (n - 1) = 3 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 8)).trans hR.h_R3_4_lb)
          (hR.h_R3_3.trans (H_mono (by omega : 6 ≤ n - 1)))
      have h2 : H n = 3 :=
        le_antisymm ((H_mono h78).trans hR.h_R3_4_lb)
          (hR.h_R3_3.trans (H_mono (by omega : 6 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h9 : n = 9
    · subst h9
      have hH9 : H 9 = 4 := le_antisymm ((H_mono (by omega : 9 ≤ 13)).trans hR.h_R3_5_lb) hR.h_R3_4
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 6 < 9)
        (by have := hR.h_R3_3; omega) (by omega) G
    by_cases h10_13 : n ≤ 13
    · have h1 : H (n - 1) = 4 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 13)).trans hR.h_R3_5_lb)
          (hR.h_R3_4.trans (H_mono (by omega : 9 ≤ n - 1)))
      have h2 : H n = 4 :=
        le_antisymm ((H_mono h10_13).trans hR.h_R3_5_lb)
          (hR.h_R3_4.trans (H_mono (by omega : 9 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h14 : n = 14
    · subst h14
      have hH14 : H 14 = 5 :=
        le_antisymm ((H_mono (by omega : 14 ≤ 17)).trans hR.h_R3_6_lb) hR.h_R3_5
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 9 < 14)
        (by have := hR.h_R3_4; omega) (by omega) G
    by_cases h15_17 : n ≤ 17
    · have h1 : H (n - 1) = 5 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 17)).trans hR.h_R3_6_lb)
          (hR.h_R3_5.trans (H_mono (by omega : 14 ≤ n - 1)))
      have h2 : H n = 5 :=
        le_antisymm ((H_mono h15_17).trans hR.h_R3_6_lb)
          (hR.h_R3_5.trans (H_mono (by omega : 14 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h18 : n = 18
    · subst h18
      have hH18 : H 18 = 6 :=
        le_antisymm ((H_mono (by omega : 18 ≤ 22)).trans hR.h_R3_7_lb) hR.h_R3_6
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 14 < 18)
        (by have := hR.h_R3_5; omega) (by omega) G
    by_cases h19_22 : n ≤ 22
    · have h1 : H (n - 1) = 6 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 22)).trans hR.h_R3_7_lb)
          (hR.h_R3_6.trans (H_mono (by omega : 18 ≤ n - 1)))
      have h2 : H n = 6 :=
        le_antisymm ((H_mono h19_22).trans hR.h_R3_7_lb)
          (hR.h_R3_6.trans (H_mono (by omega : 18 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h23 : n = 23
    · subst h23
      have hH23 : H 23 = 7 :=
        le_antisymm ((H_mono (by omega : 23 ≤ 27)).trans hR.h_R3_8_lb) hR.h_R3_7
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 18 < 23)
        (by have := hR.h_R3_6; omega) (by omega) G
    by_cases h24_27 : n ≤ 27
    · have h1 : H (n - 1) = 7 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 27)).trans hR.h_R3_8_lb)
          (hR.h_R3_7.trans (H_mono (by omega : 23 ≤ n - 1)))
      have h2 : H n = 7 :=
        le_antisymm ((H_mono h24_27).trans hR.h_R3_8_lb)
          (hR.h_R3_7.trans (H_mono (by omega : 23 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h28 : n = 28
    · subst h28
      have hH28 : H 28 = 8 :=
        le_antisymm ((H_mono (by omega : 28 ≤ 35)).trans hR.h_R3_9_lb) hR.h_R3_8
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 23 < 28)
        (by have := hR.h_R3_7; omega) (by omega) G
    by_cases h29_35 : n ≤ 35
    · have h1 : H (n - 1) = 8 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 35)).trans hR.h_R3_9_lb)
          (hR.h_R3_8.trans (H_mono (by omega : 28 ≤ n - 1)))
      have h2 : H n = 8 :=
        le_antisymm ((H_mono h29_35).trans hR.h_R3_9_lb)
          (hR.h_R3_8.trans (H_mono (by omega : 28 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h36 : n = 36
    · subst h36
      have hH36 : H 36 = 9 :=
        le_antisymm ((H_mono (by omega : 36 ≤ 39)).trans hR.h_R3_10_lb) hR.h_R3_9
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 28 < 36)
        (by have := hR.h_R3_8; omega) (by omega) G
    · have h1 : H (n - 1) = 9 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 39)).trans hR.h_R3_10_lb)
          (hR.h_R3_9.trans (H_mono (by omega : 36 ≤ n - 1)))
      have h2 : H n = 9 :=
        le_antisymm ((H_mono hn).trans hR.h_R3_10_lb)
          (hR.h_R3_9.trans (H_mono (by omega : 36 ≤ n)))
      exact stepPred (by omega) (by omega)

end MinimalCounterexampleReduction


/-! ### Unconditional Small Ramsey Bounds `R(3, 1..5)` & `R(3, 6) ≥ 18` -/

section SmallRamseyBounds

/-- Reusable Ramsey upper-bound step: if `k ≤ H m`, then for any triangle-free graph `G`
on `Fin n`, if some vertex `v` has degree `≥ k + 1` or non-neighborhood `≥ m`, then `G` has
an independent set of size `k + 1`. -/
private lemma exists_indep_succ_of_deg_or_nondeg {n m k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hHm : k ≤ H m) (v : Fin n)
    (hcase : k + 1 ≤ (Finset.univ.filter (G.Adj v)).card ∨
      m ≤ (Finset.univ.filter (fun w : Fin n ↦ w ≠ v ∧ ¬ G.Adj v w)).card) :
    ∃ s : Finset (Fin n), G.IsNIndepSet (k + 1) s := by
  rcases hcase with hdeg | hnon
  · let Nv : Finset (Fin n) := Finset.univ.filter (G.Adj v)
    rcases Finset.exists_subset_card_eq hdeg with ⟨s, hs_sub, hs_card⟩
    refine ⟨s, ?_, hs_card⟩
    intro x hx y hy hxy hadj
    have hxv : G.Adj v x := (Finset.mem_filter.mp (hs_sub hx)).2
    have hyv : G.Adj v y := (Finset.mem_filter.mp (hs_sub hy)).2
    have hvx : v ≠ x := hxv.ne
    have hvy : v ≠ y := hyv.ne
    apply hG {v, x, y}
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hxv
      · exact hyv
      · exact hxv.symm
      · exact absurd rfl hab
      · exact hadj
      · exact hyv.symm
      · exact hadj.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem (by simp [hvx, hvy]),
          Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  · let U : Finset (Fin n) := Finset.univ.filter (fun w : Fin n ↦ w ≠ v ∧ ¬ G.Adj v w)
    let GU : SimpleGraph (Fin U.card) := inducedFinGraph G U
    let emb : Fin U.card ↪ Fin n :=
      ⟨fun i ↦ ((U.equivFin.symm i) : Fin n),
        fun i j hij ↦ U.equivFin.symm.injective (Subtype.ext hij)⟩
    have hGU : GU.CliqueFree 3 := by
      intro t ht
      apply hG (t.map emb)
      refine ⟨?_, by simp [ht.card_eq]⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
      exact ht.isClique hi hj (fun h ↦ hxy (congrArg emb h))
    rcases H_spec U.card GU hGU with ⟨t, ht⟩
    have hk_le : k ≤ t.card := by
      rw [ht.card_eq]
      exact hHm.trans (H_mono hnon)
    rcases Finset.exists_subset_card_eq hk_le with ⟨t', ht'_sub, ht'_card⟩
    let S : Finset (Fin n) := t'.map emb
    have hv_not_S : v ∉ S := by
      intro hvS
      rcases Finset.mem_map.mp hvS with ⟨i, _, hi⟩
      exact (Finset.mem_filter.mp (U.equivFin.symm i).property).2.1 hi
    refine ⟨insert v S, ?_, by rw [Finset.card_insert_of_notMem hv_not_S, Finset.card_map, ht'_card]⟩
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, S, Finset.mem_map] at hx hy
    rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hxy
    · exact (Finset.mem_filter.mp (U.equivFin.symm j).property).2.2 hadj
    · exact (Finset.mem_filter.mp (U.equivFin.symm i).property).2.2 hadj.symm
    · exact ht.isIndepSet (ht'_sub hi) (ht'_sub hj) (fun h ↦ hxy (congrArg emb h)) hadj

/-- Ramsey step inequality: if `k ≤ H m`, then `k + 1 ≤ H (m + k + 1)`. -/
private lemma H_ramsey_step {m k : ℕ} (hHm : k ≤ H m) : k + 1 ≤ H (m + k + 1) := by
  classical
  unfold H
  apply le_csSup (bddAbove_H_set (m + k + 1))
  intro G hG
  let v0 : Fin (m + k + 1) := ⟨0, by omega⟩
  apply exists_indep_succ_of_deg_or_nondeg G hG hHm v0
  have hpart : (Finset.univ : Finset (Fin (m + k + 1))) =
      insert v0 (Finset.univ.filter (G.Adj v0) ∪
        Finset.univ.filter (fun w : Fin (m + k + 1) ↦ w ≠ v0 ∧ ¬ G.Adj v0 w)) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    by_cases hw : w = v0
    · exact Or.inl hw
    · by_cases hadj : G.Adj v0 w
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr ⟨hw, hadj⟩)
  have hcard : m + k + 1 ≤ 1 + (Finset.univ.filter (G.Adj v0)).card +
      (Finset.univ.filter (fun w : Fin (m + k + 1) ↦ w ≠ v0 ∧ ¬ G.Adj v0 w)).card := by
    have h1 : (Finset.univ : Finset (Fin (m + k + 1))).card = m + k + 1 := by simp
    rw [hpart] at h1
    have h2 := (Finset.card_insert_le v0 (Finset.univ.filter (G.Adj v0) ∪
      Finset.univ.filter (fun w : Fin (m + k + 1) ↦ w ≠ v0 ∧ ¬ G.Adj v0 w))).trans
      (Nat.add_le_add_right (Finset.card_union_le (Finset.univ.filter (G.Adj v0))
        (Finset.univ.filter (fun w : Fin (m + k + 1) ↦ w ≠ v0 ∧ ¬ G.Adj v0 w))) 1)
    omega
  omega

/-- Unconditional bound `R(3, 1) ≤ 1`, i.e., `1 ≤ H 1`. -/
theorem one_le_H_one : 1 ≤ H 1 := by
  unfold H
  apply le_csSup (bddAbove_H_set 1)
  intro G _
  refine ⟨{0}, ?_, by simp⟩
  simp [SimpleGraph.IsIndepSet]

/-- Unconditional bound `R(3, 2) ≤ 3`, i.e., `2 ≤ H 3`. -/
theorem two_le_H_three : 2 ≤ H 3 :=
  H_ramsey_step one_le_H_one

/-- Unconditional bound `R(3, 3) ≤ 6`, i.e., `3 ≤ H 6`. -/
theorem three_le_H_six : 3 ≤ H 6 :=
  H_ramsey_step two_le_H_three

/-- Unconditional bound `R(3, 4) ≤ 9`, i.e., `4 ≤ H 9` (via Handshaking Lemma on `Fin 9`). -/
theorem four_le_H_nine : 4 ≤ H 9 := by
  classical
  unfold H
  apply le_csSup (bddAbove_H_set 9)
  intro G hG
  have hex : ∃ v : Fin 9, (Finset.univ.filter (G.Adj v)).card ≠ 3 := by
    by_contra hall
    push Not at hall
    let pairs := (Finset.univ : Finset (Fin 9)).offDiag.filter (fun p ↦ G.Adj p.1 p.2)
    have hsum : ∑ v : Fin 9, (Finset.univ.filter (G.Adj v)).card = pairs.card := by
      have hbi : pairs = Finset.univ.biUnion
          (fun v : Fin 9 ↦ (Finset.univ.filter (G.Adj v)).map
            ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
        ext ⟨u, w⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hadj⟩; exact ⟨u, w, hadj, rfl⟩
        · rintro ⟨a, b, hadj, hab⟩
          cases hab
          exact ⟨hadj.ne, hadj⟩
      rw [hbi, Finset.card_biUnion]
      · simp [Finset.card_map]
      · intro u _ v _ huv
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨_, _, h⟩
        exact huv (Prod.mk.inj h).1.symm
    let ltPairs := pairs.filter (fun p ↦ p.1 < p.2)
    let gtPairs := pairs.filter (fun p ↦ p.2 < p.1)
    have hsplit : pairs = ltPairs ∪ gtPairs := by
      ext ⟨u, w⟩
      simp only [Finset.mem_union, ltPairs, gtPairs, Finset.mem_filter]
      constructor
      · intro hp
        have hne : u ≠ w := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint ltPairs gtPairs := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hswap : gtPairs = ltPairs.map ⟨Prod.swap, Prod.swap_injective⟩ := by
      ext ⟨u, w⟩
      simp only [gtPairs, ltPairs, pairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and, Finset.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hne, hadj⟩, hlt⟩
        exact ⟨w, u, ⟨⟨hne.symm, hadj.symm⟩, hlt⟩, rfl⟩
      · rintro ⟨a, b, ⟨⟨hne, hadj⟩, hlt⟩, hab⟩
        cases hab
        exact ⟨⟨hne.symm, hadj.symm⟩, hlt⟩
    have heven : pairs.card = 2 * ltPairs.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hswap, Finset.card_map]
      omega
    have h27 : ∑ v : Fin 9, (Finset.univ.filter (G.Adj v)).card = 27 := by
      simp [hall]
    omega
  rcases hex with ⟨v, hv⟩
  apply exists_indep_succ_of_deg_or_nondeg G hG three_le_H_six v
  have hpart : (Finset.univ : Finset (Fin 9)) =
      insert v (Finset.univ.filter (G.Adj v) ∪
        Finset.univ.filter (fun w : Fin 9 ↦ w ≠ v ∧ ¬ G.Adj v w)) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    by_cases hw : w = v
    · exact Or.inl hw
    · by_cases hadj : G.Adj v w
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr ⟨hw, hadj⟩)
  have hcard : 9 ≤ 1 + (Finset.univ.filter (G.Adj v)).card +
      (Finset.univ.filter (fun w : Fin 9 ↦ w ≠ v ∧ ¬ G.Adj v w)).card := by
    have h1 : (Finset.univ : Finset (Fin 9)).card = 9 := by simp
    rw [hpart] at h1
    have h2 := (Finset.card_insert_le v (Finset.univ.filter (G.Adj v) ∪
      Finset.univ.filter (fun w : Fin 9 ↦ w ≠ v ∧ ¬ G.Adj v w))).trans
      (Nat.add_le_add_right (Finset.card_union_le (Finset.univ.filter (G.Adj v))
        (Finset.univ.filter (fun w : Fin 9 ↦ w ≠ v ∧ ¬ G.Adj v w))) 1)
    omega
  omega

/-- Unconditional bound `R(3, 5) ≤ 14`, i.e., `5 ≤ H 14`. -/
theorem five_le_H_fourteen : 5 ≤ H 14 :=
  H_ramsey_step four_le_H_nine

/-- Helper to prove `H n ≤ k` from an explicit triangle-free witness graph on `Fin n`
with no independent set of size `k + 1`. -/
private lemma H_le_of_witness {n k : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3)
    (hno : ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ k) :
    H n ≤ k := by
  rcases H_spec n G hG with ⟨s, hs⟩
  have hle := hno s hs.isIndepSet
  rw [hs.card_eq] at hle
  exact hle

/-- Helper: an independent set contains at most `1` vertex from any edge `{u, v}`. -/
private lemma card_inter_pair_le_one {n : ℕ} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (hs : G.IsIndepSet (s : Set (Fin n))) {u v : Fin n} (hadj : G.Adj u v) :
    (s ∩ {u, v}).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hu : u ∈ s := by
    by_contra hnu
    have hsub : s ∩ {u, v} ⊆ {v} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp ⊢
      rcases hxp with rfl | rfl
      · exact absurd hxs hnu
      · rfl
    have := Finset.card_le_card hsub
    simp at this; omega
  have hv : v ∈ s := by
    by_contra hnv
    have hsub : s ∩ {u, v} ⊆ {u} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp ⊢
      rcases hxp with rfl | rfl
      · rfl
      · exact absurd hxs hnv
    have := Finset.card_le_card hsub
    simp at this; omega
  exact hs hu hv hadj.ne hadj

/-- Helper: an independent set contains at most `2` vertices from any 5-cycle `a-b-c-d-e-a`. -/
private lemma card_inter_c5_le_two {n : ℕ} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (hs : G.IsIndepSet (s : Set (Fin n))) {a b c d e : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a) :
    (s ∩ {a, b, c, d, e}).card ≤ 2 := by
  by_cases ha : a ∈ s
  · have hnb : b ∉ s := fun hb ↦ hs ha hb hab.ne hab
    have hne : e ∉ s := fun he ↦ hs he ha hea.ne hea
    have hsub : s ∩ {a, b, c, d, e} ⊆ insert a (s ∩ {c, d}) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter] at hxp ⊢
      rcases hxp with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hxs hnb
      · exact Or.inr ⟨hxs, Or.inl rfl⟩
      · exact Or.inr ⟨hxs, Or.inr rfl⟩
      · exact absurd hxs hne
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 := card_inter_pair_le_one hs hcd
    omega
  · have hsub : s ∩ {a, b, c, d, e} ⊆ (s ∩ {b, c}) ∪ (s ∩ {d, e}) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_inter] at hxp ⊢
      rcases hxp with rfl | rfl | rfl | rfl | rfl
      · exact absurd hxs ha
      · exact Or.inl ⟨hxs, Or.inl rfl⟩
      · exact Or.inl ⟨hxs, Or.inr rfl⟩
      · exact Or.inr ⟨hxs, Or.inl rfl⟩
      · exact Or.inr ⟨hxs, Or.inr rfl⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := card_inter_pair_le_one hs hbc
    have h3 := card_inter_pair_le_one hs hde
    omega

/-- Unconditional bound `R(3, 2) ≥ 3`, i.e., `H 2 ≤ 1` (witness: `K_2`). -/
theorem H_two_le_one : H 2 ≤ 1 := by
  apply H_le_of_witness (⊤ : SimpleGraph (Fin 2))
  · intro s hs
    have h1 : s.card ≤ 2 := by simpa using Finset.card_le_univ s
    have h2 := hs.card_eq
    omega
  · intro s hs
    have hall : ∀ x : Fin 2, x ∈ ({0, 1} : Finset (Fin 2)) := by decide
    have hsub : s ⊆ s ∩ {0, 1} := fun x hx ↦ Finset.mem_inter.mpr ⟨hx, hall x⟩
    exact (Finset.card_le_card hsub).trans
      (card_inter_pair_le_one hs (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))

/-- Unconditional bound `R(3, 3) ≥ 6`, i.e., `H 5 ≤ 2` (witness: `C_5`). -/
theorem H_five_le_two : H 5 ≤ 2 := by
  let G : SimpleGraph (Fin 5) := {
    Adj := fun u v ↦ (u - v : Fin 5) = 1 ∨ (u - v : Fin 5) = 4
    symm := ⟨fun u v h ↦ by
      rcases h with h | h
      · right; rw [← neg_sub, h]; decide
      · left; rw [← neg_sub, h]; decide⟩
    loopless := ⟨fun u h ↦ by simp at h⟩
  }
  apply H_le_of_witness G
  · intro s hs
    rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 := hs.isClique (by simp) (by simp) hab
    have h2 := hs.isClique (by simp) (by simp) hac
    have h3 := hs.isClique (by simp) (by simp) hbc
    have hsum : (a - b) + (b - c) = a - c := sub_add_sub_cancel a b c
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> rcases h2 with h2 | h2 <;>
      rw [h1, h3, h2] at hsum <;> contradiction
  · intro s hs
    have hall : ∀ x : Fin 5, x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have hsub : s ⊆ s ∩ {0, 1, 2, 3, 4} := fun x hx ↦ Finset.mem_inter.mpr ⟨hx, hall x⟩
    exact (Finset.card_le_card hsub).trans
      (card_inter_c5_le_two hs (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))

/-- Unconditional bound `R(3, 4) ≥ 9`, i.e., `H 8 ≤ 3`
(witness: Wagner graph `Cay(Z_8, {1, 4, 7})`). -/
theorem H_eight_le_three : H 8 ≤ 3 := by
  let G : SimpleGraph (Fin 8) := {
    Adj := fun u v ↦ (u - v : Fin 8) = 1 ∨ (u - v : Fin 8) = 4 ∨ (u - v : Fin 8) = 7
    symm := ⟨fun u v h ↦ by
      rcases h with h | h | h
      · right; right; rw [← neg_sub, h]; decide
      · right; left; rw [← neg_sub, h]; decide
      · left; rw [← neg_sub, h]; decide⟩
    loopless := ⟨fun u h ↦ by simp at h⟩
  }
  apply H_le_of_witness G
  · intro s hs
    rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 := hs.isClique (by simp) (by simp) hab
    have h2 := hs.isClique (by simp) (by simp) hac
    have h3 := hs.isClique (by simp) (by simp) hbc
    have hsum : (a - b) + (b - c) = a - c := sub_add_sub_cancel a b c
    rcases h1 with h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3 <;>
      rcases h2 with h2 | h2 | h2 <;> rw [h1, h3, h2] at hsum <;> contradiction
  · intro s hs
    by_contra hgt
    push Not at hgt
    have h04 : (s ∩ {0, 4}).card ≤ 1 := card_inter_pair_le_one hs (Or.inr (Or.inl rfl))
    have h15 : (s ∩ {1, 5}).card ≤ 1 := card_inter_pair_le_one hs (Or.inr (Or.inl rfl))
    have h26 : (s ∩ {2, 6}).card ≤ 1 := card_inter_pair_le_one hs (Or.inr (Or.inl rfl))
    have h37 : (s ∩ {3, 7}).card ≤ 1 := card_inter_pair_le_one hs (Or.inr (Or.inl rfl))
    have hall : ∀ x : Fin 8,
        x ∈ ({0, 4} : Finset (Fin 8)) ∨ x ∈ ({1, 5} : Finset (Fin 8)) ∨
        x ∈ ({2, 6} : Finset (Fin 8)) ∨ x ∈ ({3, 7} : Finset (Fin 8)) := by decide
    have hcov : s ⊆ (s ∩ {0, 4}) ∪ (s ∩ {1, 5}) ∪ (s ∩ {2, 6}) ∪ (s ∩ {3, 7}) := by
      intro x hx
      rcases hall x with h | h | h | h <;> simp [hx, h]
    have hsum := (Finset.card_le_card hcov).trans
      (((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          (Finset.card_union_le _ _) _)) _)))
    have hp04 : 0 ∈ s ∨ 4 ∈ s := by
      have hne : (s ∩ {0, 4}).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl <;> [exact Or.inl hxs; exact Or.inr hxs]
    have hp15 : 1 ∈ s ∨ 5 ∈ s := by
      have hne : (s ∩ {1, 5}).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl <;> [exact Or.inl hxs; exact Or.inr hxs]
    have hp26 : 2 ∈ s ∨ 6 ∈ s := by
      have hne : (s ∩ {2, 6}).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl <;> [exact Or.inl hxs; exact Or.inr hxs]
    have hp37 : 3 ∈ s ∨ 7 ∈ s := by
      have hne : (s ∩ {3, 7}).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl <;> [exact Or.inl hxs; exact Or.inr hxs]
    rcases hp04 with h0 | h4 <;> rcases hp15 with h1 | h5 <;>
      rcases hp26 with h2 | h6 <;> rcases hp37 with h3 | h7
    · exact hs h0 h1 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h0 h1 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h0 h1 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h0 h1 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h2 h3 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h7 h0 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h5 h6 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h5 h6 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h1 h2 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h1 h2 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h3 h4 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h6 h7 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h4 h5 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h4 h5 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h4 h5 (by decide) (Or.inr (Or.inr rfl))
    · exact hs h4 h5 (by decide) (Or.inr (Or.inr rfl))

/-- Unconditional bound `R(3, 5) ≥ 14`, i.e., `H 13 ≤ 4`
(witness: Greenwood–Gleason circulant `Cay(Z_13, {1, 5, 8, 12})`). -/
theorem H_thirteen_le_four : H 13 ≤ 4 := by
  let G : SimpleGraph (Fin 13) := {
    Adj := fun u v ↦ (u - v : Fin 13) = 1 ∨ (u - v : Fin 13) = 5 ∨
      (u - v : Fin 13) = 8 ∨ (u - v : Fin 13) = 12
    symm := ⟨fun u v h ↦ by
      rcases h with h | h | h | h
      · right; right; right; rw [← neg_sub, h]; decide
      · right; right; left; rw [← neg_sub, h]; decide
      · right; left; rw [← neg_sub, h]; decide
      · left; rw [← neg_sub, h]; decide⟩
    loopless := ⟨fun u h ↦ by simp at h⟩
  }
  apply H_le_of_witness G
  · intro s hs
    rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 := hs.isClique (by simp) (by simp) hab
    have h2 := hs.isClique (by simp) (by simp) hac
    have h3 := hs.isClique (by simp) (by simp) hbc
    have hsum : (a - b) + (b - c) = a - c := sub_add_sub_cancel a b c
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3 | h3 <;>
      rcases h2 with h2 | h2 | h2 | h2 <;> rw [h1, h3, h2] at hsum <;> contradiction
  · intro s hs
    by_cases hemp : s = ∅
    · simp [hemp]
    rcases Finset.ne_empty_iff_nonempty.mp hemp with ⟨v0, hv0⟩
    let shift : Fin 13 ↪ Fin 13 := ⟨fun x ↦ x - v0, fun a b h ↦ by simpa using congrArg (· + v0) h⟩
    let s' : Finset (Fin 13) := s.map shift
    have hs'_card : s'.card = s.card := Finset.card_map shift
    have hs'_ind : G.IsIndepSet (s' : Set (Fin 13)) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h ↦ hxy (congrArg shift h)
      have hdiff : (a - v0) - (b - v0) = a - b := sub_sub_sub_cancel_right a b v0
      change (a - v0) - (b - v0) = 1 ∨ (a - v0) - (b - v0) = 5 ∨
        (a - v0) - (b - v0) = 8 ∨ (a - v0) - (b - v0) = 12 at hadj
      rw [hdiff] at hadj
      exact hs ha hb hab hadj
    have h0 : (0 : Fin 13) ∈ s' := Finset.mem_map.mpr ⟨v0, hv0, sub_self v0⟩
    have h1n : (1 : Fin 13) ∉ s' := fun h ↦ hs'_ind h0 h (by decide) (by right; right; right; rfl)
    have h5n : (5 : Fin 13) ∉ s' := fun h ↦ hs'_ind h0 h (by decide) (by right; right; left; rfl)
    have h8n : (8 : Fin 13) ∉ s' := fun h ↦ hs'_ind h0 h (by decide) (by right; left; rfl)
    have h12n : (12 : Fin 13) ∉ s' := fun h ↦ hs'_ind h0 h (by decide) (by left; rfl)
    rw [← hs'_card]
    by_cases h711 : (7 : Fin 13) ∈ s' ∧ (11 : Fin 13) ∈ s'
    · rcases h711 with ⟨h7, h11⟩
      have h2n : (2 : Fin 13) ∉ s' := fun h ↦ hs'_ind h h7 (by decide) (by right; right; left; rfl)
      have h3n : (3 : Fin 13) ∉ s' := fun h ↦ hs'_ind h h11 (by decide) (by right; left; rfl)
      have h6n : (6 : Fin 13) ∉ s' := fun h ↦ hs'_ind h h7 (by decide) (by right; right; right; rfl)
      have h10n : (10 : Fin 13) ∉ s' := fun h ↦ hs'_ind h h11 (by decide) (by right; right; right; rfl)
      have hall13 : ∀ x : Fin 13, x ∈ ({0, 7, 11} : Finset (Fin 13)) ∨
          x ∈ ({4, 9} : Finset (Fin 13)) ∨
          x ∈ ({1, 2, 3, 5, 6, 8, 10, 12} : Finset (Fin 13)) := by decide
      have hsub : s' ⊆ ({0, 7, 11} : Finset (Fin 13)) ∪ (s' ∩ {4, 9}) := by
        intro x hx
        rcases hall13 x with h | h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({0, 7, 11} : Finset (Fin 13)).card ≤ 3 := by decide
      have h3 := card_inter_pair_le_one hs'_ind (show G.Adj 4 9 from Or.inr (Or.inr (Or.inl rfl)))
      omega
    · have h6711 : (s' ∩ {6, 7, 11}).card ≤ 1 := by
        by_cases h6 : (6 : Fin 13) ∈ s'
        · have h7n : (7 : Fin 13) ∉ s' := fun h ↦ hs'_ind h6 h (by decide) (by right; right; right; rfl)
          have h11n : (11 : Fin 13) ∉ s' := fun h ↦ hs'_ind h6 h (by decide) (by right; right; left; rfl)
          have hsub : s' ∩ {6, 7, 11} ⊆ {6} := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxp ⊢
            rcases hxp with rfl | rfl | rfl <;> [rfl; exact absurd hxs h7n; exact absurd hxs h11n]
          exact (Finset.card_le_card hsub).trans (by simp)
        · by_cases h7 : (7 : Fin 13) ∈ s'
          · have h11n : (11 : Fin 13) ∉ s' := fun h11 ↦ h711 ⟨h7, h11⟩
            have hsub : s' ∩ {6, 7, 11} ⊆ {7} := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxp ⊢
              rcases hxp with rfl | rfl | rfl <;> [exact absurd hxs h6; rfl; exact absurd hxs h11n]
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hsub : s' ∩ {6, 7, 11} ⊆ {11} := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxs, hxp⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxp ⊢
              rcases hxp with rfl | rfl | rfl <;> [exact absurd hxs h6; exact absurd hxs h7; rfl]
            exact (Finset.card_le_card hsub).trans (by simp)
      have hc5 : (s' ∩ {2, 3, 4, 9, 10}).card ≤ 2 :=
        card_inter_c5_le_two hs'_ind
          (Or.inr (Or.inr (Or.inr rfl)))
          (Or.inr (Or.inr (Or.inr rfl)))
          (Or.inr (Or.inr (Or.inl rfl)))
          (Or.inr (Or.inr (Or.inr rfl)))
          (Or.inr (Or.inr (Or.inl rfl)))
      have hall13' : ∀ x : Fin 13, x = 0 ∨ x ∈ ({6, 7, 11} : Finset (Fin 13)) ∨
          x ∈ ({2, 3, 4, 9, 10} : Finset (Fin 13)) ∨
          x ∈ ({1, 5, 8, 12} : Finset (Fin 13)) := by decide
      have hsub : s' ⊆ ({0} : Finset (Fin 13)) ∪ (s' ∩ {6, 7, 11}) ∪ (s' ∩ {2, 3, 4, 9, 10}) := by
        intro x hx
        rcases hall13' x with rfl | h | h | h
        · simp
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl <;> contradiction
      have h1 := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have h0c : ({0} : Finset (Fin 13)).card = 1 := rfl
      omega

/-- Explicit `Z_4`-symmetric triangle-free witness graph on `Fin 17` with `α ≤ 5`,
proving `R(3, 6) ≥ 18` (`H 17 ≤ 5`).
Orbits: `{0}`, `A = {1,2,3,4}`, `B = {5,6,7,8}`, `C = {9,10,11,12}`, `D = {13,14,15,16}`. -/
private def r36Adj (u v : Fin 17) : Bool :=
  let a := u.val
  let b := v.val
  (a == 0 && 9 ≤ b && b ≤ 12) || (b == 0 && 9 ≤ a && a ≤ 12) ||
  (1 ≤ a && a ≤ 4 && 5 ≤ b && b ≤ 8 && (b - 5) != (a % 4)) ||
  (1 ≤ b && b ≤ 4 && 5 ≤ a && a ≤ 8 && (a - 5) != (b % 4)) ||
  (13 ≤ a && a ≤ 16 && 13 ≤ b && b ≤ 16 && (a + 2 == b || b + 2 == a)) ||
  (a == 16 && (b == 1 || b == 6)) || (b == 16 && (a == 1 || a == 6)) ||
  (a == 13 && (b == 2 || b == 7)) || (b == 13 && (a == 2 || a == 7)) ||
  (a == 14 && (b == 3 || b == 8)) || (b == 14 && (a == 3 || a == 8)) ||
  (a == 15 && (b == 4 || b == 5)) || (b == 15 && (a == 4 || a == 5)) ||
  (a == 9 && (b == 2 || b == 7 || b == 15 || b == 16)) ||
  (b == 9 && (a == 2 || a == 7 || a == 15 || a == 16)) ||
  (a == 10 && (b == 3 || b == 8 || b == 13 || b == 16)) ||
  (b == 10 && (a == 3 || a == 8 || a == 13 || a == 16)) ||
  (a == 11 && (b == 4 || b == 5 || b == 13 || b == 14)) ||
  (b == 11 && (a == 4 || a == 5 || a == 13 || a == 14)) ||
  (a == 12 && (b == 1 || b == 6 || b == 14 || b == 15)) ||
  (b == 12 && (a == 1 || a == 6 || a == 14 || a == 15))

/-- Unconditional bound `R(3, 6) ≥ 18`, i.e., `H 17 ≤ 5`
(witness: `Z_4`-symmetric 17-vertex graph `r36Adj`, zero `native_decide`). -/
theorem H_seventeen_le_five : H 17 ≤ 5 := by
  let G : SimpleGraph (Fin 17) := {
    Adj := fun u v ↦ r36Adj u v = true
    symm := ⟨by decide⟩
    loopless := ⟨by decide⟩
  }
  have htri : G.CliqueFree 3 := by
    have hall : ∀ u v w : Fin 17, ¬ (r36Adj u v = true ∧ r36Adj u w = true ∧ r36Adj v w = true) :=
      by decide
    intro s hs
    rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact hall a b c ⟨hs.isClique (by simp) (by simp) hab,
      hs.isClique (by simp) (by simp) hac, hs.isClique (by simp) (by simp) hbc⟩
  apply H_le_of_witness G htri
  intro s hs
  let A : Finset (Fin 17) := {1, 2, 3, 4}
  let B : Finset (Fin 17) := {5, 6, 7, 8}
  let C : Finset (Fin 17) := {9, 10, 11, 12}
  let D : Finset (Fin 17) := {13, 14, 15, 16}
  have hAB_excl : ¬ (2 ≤ (s ∩ A).card ∧ 1 ≤ (s ∩ B).card) := by
    rintro ⟨hA2, hB1⟩
    rcases Finset.card_pos.mp hB1 with ⟨b, hb⟩
    rcases Finset.mem_inter.mp hb with ⟨hbs, hbB⟩
    rcases Finset.one_lt_card.mp (by omega : 1 < (s ∩ A).card) with ⟨a1, ha1, a2, ha2, hne⟩
    rcases Finset.mem_inter.mp ha1 with ⟨ha1s, ha1A⟩
    rcases Finset.mem_inter.mp ha2 with ⟨ha2s, ha2A⟩
    have hcheck : ∀ b ∈ B, ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 →
        r36Adj a1 b = true ∨ r36Adj a2 b = true := by decide
    rcases hcheck b hbB a1 ha1A a2 ha2A hne with h | h
    · exact hs ha1s hbs (by rintro rfl; exact G.loopless.irrefl _ h) h
    · exact hs ha2s hbs (by rintro rfl; exact G.loopless.irrefl _ h) h
  have hBA_excl : ¬ (1 ≤ (s ∩ A).card ∧ 2 ≤ (s ∩ B).card) := by
    rintro ⟨hA1, hB2⟩
    rcases Finset.card_pos.mp hA1 with ⟨a, ha⟩
    rcases Finset.mem_inter.mp ha with ⟨has, haA⟩
    rcases Finset.one_lt_card.mp (by omega : 1 < (s ∩ B).card) with ⟨b1, hb1, b2, hb2, hne⟩
    rcases Finset.mem_inter.mp hb1 with ⟨hb1s, hb1B⟩
    rcases Finset.mem_inter.mp hb2 with ⟨hb2s, hb2B⟩
    have hcheck : ∀ a ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
        r36Adj a b1 = true ∨ r36Adj a b2 = true := by decide
    rcases hcheck a haA b1 hb1B b2 hb2B hne with h | h
    · exact hs has hb1s (by rintro rfl; exact G.loopless.irrefl _ h) h
    · exact hs has hb2s (by rintro rfl; exact G.loopless.irrefl _ h) h
  let pairHit : Fin 4 → Bool := fun i ↦
    match i with
    | 0 => decide ((1 : Fin 17) ∈ s) || decide ((6 : Fin 17) ∈ s)
    | 1 => decide ((2 : Fin 17) ∈ s) || decide ((7 : Fin 17) ∈ s)
    | 2 => decide ((3 : Fin 17) ∈ s) || decide ((8 : Fin 17) ∈ s)
    | 3 => decide ((4 : Fin 17) ∈ s) || decide ((5 : Fin 17) ∈ s)
  let livePairs : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 ↦ pairHit i = true)
  have hA_le_live : (s ∩ A).card ≤ livePairs.card := by
    let fA : Fin 17 → Fin 4 := fun x ↦
      if x = 1 then 0 else if x = 2 then 1 else if x = 3 then 2 else 3
    have hinj : Set.InjOn fA ((s ∩ A : Finset (Fin 17)) : Set (Fin 17)) := by
      intro x hx y hy hxy
      have hxA := (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).2
      have hyA := (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA hyA
      rcases hxA with rfl | rfl | rfl | rfl <;> rcases hyA with rfl | rfl | rfl | rfl <;>
        simp_all [fA]
    refine Finset.card_le_card_of_injOn fA ?_ hinj
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxs, hxA⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl | rfl | rfl <;> simp [livePairs, pairHit, fA, hxs]
  have hB_le_live : (s ∩ B).card ≤ livePairs.card := by
    let fB : Fin 17 → Fin 4 := fun x ↦
      if x = 6 then 0 else if x = 7 then 1 else if x = 8 then 2 else 3
    have hinj : Set.InjOn fB ((s ∩ B : Finset (Fin 17)) : Set (Fin 17)) := by
      intro x hx y hy hxy
      have hxB := (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).2
      have hyB := (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB hyB
      rcases hxB with rfl | rfl | rfl | rfl <;> rcases hyB with rfl | rfl | rfl | rfl <;>
        simp_all [fB]
    refine Finset.card_le_card_of_injOn fB ?_ hinj
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxs, hxB⟩
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    rcases hxB with rfl | rfl | rfl | rfl <;> simp [livePairs, pairHit, fB, hxs]
  have hkill0 : (12 : Fin 17) ∈ s ∨ (16 : Fin 17) ∈ s → (0 : Fin 4) ∉ livePairs := by
    intro hk h0
    have h0' : (1 : Fin 17) ∈ s ∨ (6 : Fin 17) ∈ s := by
      simpa [livePairs, pairHit] using h0
    rcases hk with h12 | h16 <;> rcases h0' with h1 | h6
    · exact hs h12 h1 (by decide) (by decide)
    · exact hs h12 h6 (by decide) (by decide)
    · exact hs h16 h1 (by decide) (by decide)
    · exact hs h16 h6 (by decide) (by decide)
  have hkill1 : (9 : Fin 17) ∈ s ∨ (13 : Fin 17) ∈ s → (1 : Fin 4) ∉ livePairs := by
    intro hk h1
    have h1' : (2 : Fin 17) ∈ s ∨ (7 : Fin 17) ∈ s := by
      simpa [livePairs, pairHit] using h1
    rcases hk with h9 | h13 <;> rcases h1' with h2 | h7
    · exact hs h9 h2 (by decide) (by decide)
    · exact hs h9 h7 (by decide) (by decide)
    · exact hs h13 h2 (by decide) (by decide)
    · exact hs h13 h7 (by decide) (by decide)
  have hkill2 : (10 : Fin 17) ∈ s ∨ (14 : Fin 17) ∈ s → (2 : Fin 4) ∉ livePairs := by
    intro hk h2
    have h2' : (3 : Fin 17) ∈ s ∨ (8 : Fin 17) ∈ s := by
      simpa [livePairs, pairHit] using h2
    rcases hk with h10 | h14 <;> rcases h2' with h3 | h8
    · exact hs h10 h3 (by decide) (by decide)
    · exact hs h10 h8 (by decide) (by decide)
    · exact hs h14 h3 (by decide) (by decide)
    · exact hs h14 h8 (by decide) (by decide)
  have hkill3 : (11 : Fin 17) ∈ s ∨ (15 : Fin 17) ∈ s → (3 : Fin 4) ∉ livePairs := by
    intro hk h3
    have h3' : (4 : Fin 17) ∈ s ∨ (5 : Fin 17) ∈ s := by
      simpa [livePairs, pairHit] using h3
    rcases hk with h11 | h15 <;> rcases h3' with h4 | h5
    · exact hs h11 h4 (by decide) (by decide)
    · exact hs h11 h5 (by decide) (by decide)
    · exact hs h15 h4 (by decide) (by decide)
    · exact hs h15 h5 (by decide) (by decide)
  have hAB_sum : (s ∩ A).card + (s ∩ B).card ≤
      if livePairs.card = 0 then 0 else max livePairs.card 2 := by
    split_ifs with h0
    · omega
    · omega
  have hcov_all : s.card ≤ (if (0 : Fin 17) ∈ s then 1 else 0) +
      (s ∩ A).card + (s ∩ B).card + (s ∩ C).card + (s ∩ D).card := by
    have hall17 : ∀ x : Fin 17, x = 0 ∨ x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by decide
    have hsub : s ⊆ (s ∩ {0}) ∪ (s ∩ A) ∪ (s ∩ B) ∪ (s ∩ C) ∪ (s ∩ D) := by
      intro x hx
      rcases hall17 x with rfl | h | h | h | h
      · simp [hx]
      · simp [hx, h]
      · simp [hx, h]
      · simp [hx, h]
      · simp [hx, h]
    have h1 := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _)) _))
    have h0c : (s ∩ {0}).card = if (0 : Fin 17) ∈ s then 1 else 0 := by
      split_ifs with h0
      · have : s ∩ {0} = {0} := by ext x; simp [h0]
        rw [this]; simp
      · have : s ∩ {0} = ∅ := by ext x; simp [h0]
        rw [this]; simp
    omega
  -- Check the 9 Boolean variables for {0} ∪ C ∪ D (512 cases, instant in kernel via decide)
  have hbool : ∀ (b0 c9 c10 c11 c12 d13 d14 d15 d16 : Bool),
      (b0 → !c9 && !c10 && !c11 && !c12) →
      (d13 → !d15) → (d14 → !d16) →
      (c9 → !d15 && !d16) → (c10 → !d13 && !d16) →
      (c11 → !d13 && !d14) → (c12 → !d14 && !d15) →
      let k0 := c12 || d16
      let k1 := c9 || d13
      let k2 := c10 || d14
      let k3 := c11 || d15
      let live := (if k0 then 0 else 1) + (if k1 then 0 else 1) +
        (if k2 then 0 else 1) + (if k3 then 0 else 1)
      let ab := if live = 0 then 0 else max live 2
      let tot := (if b0 then 1 else 0) +
        (if c9 then 1 else 0) + (if c10 then 1 else 0) +
        (if c11 then 1 else 0) + (if c12 then 1 else 0) +
        (if d13 then 1 else 0) + (if d14 then 1 else 0) +
        (if d15 then 1 else 0) + (if d16 then 1 else 0) + ab
      tot ≤ 5 := by decide
  have hb := hbool (decide ((0 : Fin 17) ∈ s))
    (decide ((9 : Fin 17) ∈ s)) (decide ((10 : Fin 17) ∈ s))
    (decide ((11 : Fin 17) ∈ s)) (decide ((12 : Fin 17) ∈ s))
    (decide ((13 : Fin 17) ∈ s)) (decide ((14 : Fin 17) ∈ s))
    (decide ((15 : Fin 17) ∈ s)) (decide ((16 : Fin 17) ∈ s))
    (by
      intro h0; simp only [decide_eq_true_eq] at h0
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨⟨⟨fun h9 ↦ hs h0 h9 (by decide) (by decide),
        fun h10 ↦ hs h0 h10 (by decide) (by decide)⟩,
        fun h11 ↦ hs h0 h11 (by decide) (by decide)⟩,
        fun h12 ↦ hs h0 h12 (by decide) (by decide)⟩)
    (by intro h; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
        exact fun h' ↦ hs h h' (by decide) (by decide))
    (by intro h; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
        exact fun h' ↦ hs h h' (by decide) (by decide))
    (by intro h; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at h ⊢
        exact ⟨fun h' ↦ hs h h' (by decide) (by decide), fun h' ↦ hs h h' (by decide) (by decide)⟩)
    (by intro h; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at h ⊢
        exact ⟨fun h' ↦ hs h h' (by decide) (by decide), fun h' ↦ hs h h' (by decide) (by decide)⟩)
    (by intro h; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at h ⊢
        exact ⟨fun h' ↦ hs h h' (by decide) (by decide), fun h' ↦ hs h h' (by decide) (by decide)⟩)
    (by intro h; simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at h ⊢
        exact ⟨fun h' ↦ hs h h' (by decide) (by decide), fun h' ↦ hs h h' (by decide) (by decide)⟩)
  have hlive_le : livePairs.card ≤
      (if decide ((12 : Fin 17) ∈ s) || decide ((16 : Fin 17) ∈ s) then 0 else 1) +
      (if decide ((9 : Fin 17) ∈ s) || decide ((13 : Fin 17) ∈ s) then 0 else 1) +
      (if decide ((10 : Fin 17) ∈ s) || decide ((14 : Fin 17) ∈ s) then 0 else 1) +
      (if decide ((11 : Fin 17) ∈ s) || decide ((15 : Fin 17) ∈ s) then 0 else 1) := by
    have hsum4 : livePairs.card =
        ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), if i ∈ livePairs then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext i
      have hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 4)) := by
        have h : ∀ j : Fin 4, j ∈ ({0, 1, 2, 3} : Finset (Fin 4)) := by decide
        exact h i
      simp [hi]
    rw [hsum4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hl0 : (if (0 : Fin 4) ∈ livePairs then 1 else 0) ≤
        if decide ((12 : Fin 17) ∈ s) || decide ((16 : Fin 17) ∈ s) then 0 else 1 := by
      by_cases hk : (12 : Fin 17) ∈ s ∨ (16 : Fin 17) ∈ s
      · have hnot := hkill0 hk
        simp [hnot]
      · push Not at hk; simp [hk.1, hk.2]; split_ifs <;> omega
    have hl1 : (if (1 : Fin 4) ∈ livePairs then 1 else 0) ≤
        if decide ((9 : Fin 17) ∈ s) || decide ((13 : Fin 17) ∈ s) then 0 else 1 := by
      by_cases hk : (9 : Fin 17) ∈ s ∨ (13 : Fin 17) ∈ s
      · have hnot := hkill1 hk
        simp [hnot]
      · push Not at hk; simp [hk.1, hk.2]; split_ifs <;> omega
    have hl2 : (if (2 : Fin 4) ∈ livePairs then 1 else 0) ≤
        if decide ((10 : Fin 17) ∈ s) || decide ((14 : Fin 17) ∈ s) then 0 else 1 := by
      by_cases hk : (10 : Fin 17) ∈ s ∨ (14 : Fin 17) ∈ s
      · have hnot := hkill2 hk
        simp [hnot]
      · push Not at hk; simp [hk.1, hk.2]; split_ifs <;> omega
    have hl3 : (if (3 : Fin 4) ∈ livePairs then 1 else 0) ≤
        if decide ((11 : Fin 17) ∈ s) || decide ((15 : Fin 17) ∈ s) then 0 else 1 := by
      by_cases hk : (11 : Fin 17) ∈ s ∨ (15 : Fin 17) ∈ s
      · have hnot := hkill3 hk
        simp [hnot]
      · push Not at hk; simp [hk.1, hk.2]; split_ifs <;> omega
    omega
  have hC_eq : (s ∩ C).card =
      (if decide ((9 : Fin 17) ∈ s) then 1 else 0) +
      (if decide ((10 : Fin 17) ∈ s) then 1 else 0) +
      (if decide ((11 : Fin 17) ∈ s) then 1 else 0) +
      (if decide ((12 : Fin 17) ∈ s) then 1 else 0) := by
    have h1 : (s ∩ C).card = ∑ x ∈ ({9, 10, 11, 12} : Finset (Fin 17)), if x ∈ s then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [decide_eq_true_eq]
    omega
  have hD_eq : (s ∩ D).card =
      (if decide ((13 : Fin 17) ∈ s) then 1 else 0) +
      (if decide ((14 : Fin 17) ∈ s) then 1 else 0) +
      (if decide ((15 : Fin 17) ∈ s) then 1 else 0) +
      (if decide ((16 : Fin 17) ∈ s) then 1 else 0) := by
    have h1 : (s ∩ D).card = ∑ x ∈ ({13, 14, 15, 16} : Finset (Fin 17)), if x ∈ s then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [decide_eq_true_eq]
    omega
  dsimp only at hb
  have h0_eq : (if (0 : Fin 17) ∈ s then 1 else 0) = if decide ((0 : Fin 17) ∈ s) then 1 else 0 := by
    simp
  have hmono_ab : ∀ x y : ℕ, x ≤ y →
      (if x = 0 then 0 else max x 2) ≤ (if y = 0 then 0 else max y 2) := by
    intro x y hxy
    split_ifs <;> omega
  have hab_le := hmono_ab livePairs.card _ hlive_le
  omega

/-- **Unconditional formal theorem for Erdős Problem #151 up to `n ≤ 17`**
(zero custom axioms, zero Ramsey hypotheses, zero `native_decide`):
every simple graph `G` on `n ≤ 17` vertices satisfies `τ(G) ≤ n - H(n)`. -/
theorem erdos_151_le_17 :
    ∀ n ≤ 17, ∀ G : SimpleGraph (Fin n), cliqueTransversalNumber G ≤ n - H n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn G
    have stepPred : 1 ≤ n → H (n - 1) = H n → cliqueTransversalNumber G ≤ n - H n := fun h1 heq ↦
      erdos_151_of_H_eq_pred h1 heq (fun G' ↦ ih (n - 1) (by omega) (by omega) G') G
    by_cases h02 : n ≤ 2
    · apply erdos_151_of_triangleFree n G
      intro s hs
      have hcard : s.card ≤ n := by simpa using Finset.card_le_univ s
      have := hs.card_eq
      omega
    by_cases h3 : n = 3
    · subst h3
      have hH3 : H 3 = 2 :=
        le_antisymm ((H_mono (by omega : 3 ≤ 5)).trans H_five_le_two) two_le_H_three
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 1 < 3)
        (by have := one_le_H_one; omega) (by omega) G
    by_cases h45 : n ≤ 5
    · have h1 : H (n - 1) = 2 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 5)).trans H_five_le_two)
          (two_le_H_three.trans (H_mono (by omega : 3 ≤ n - 1)))
      have h2 : H n = 2 :=
        le_antisymm ((H_mono h45).trans H_five_le_two)
          (two_le_H_three.trans (H_mono (by omega : 3 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h6 : n = 6
    · subst h6
      have hH6 : H 6 = 3 :=
        le_antisymm ((H_mono (by omega : 6 ≤ 8)).trans H_eight_le_three) three_le_H_six
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 3 < 6)
        (by have := two_le_H_three; omega) (by omega) G
    by_cases h78 : n ≤ 8
    · have h1 : H (n - 1) = 3 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 8)).trans H_eight_le_three)
          (three_le_H_six.trans (H_mono (by omega : 6 ≤ n - 1)))
      have h2 : H n = 3 :=
        le_antisymm ((H_mono h78).trans H_eight_le_three)
          (three_le_H_six.trans (H_mono (by omega : 6 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h9 : n = 9
    · subst h9
      have hH9 : H 9 = 4 :=
        le_antisymm ((H_mono (by omega : 9 ≤ 13)).trans H_thirteen_le_four) four_le_H_nine
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 6 < 9)
        (by have := three_le_H_six; omega) (by omega) G
    by_cases h10_13 : n ≤ 13
    · have h1 : H (n - 1) = 4 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 13)).trans H_thirteen_le_four)
          (four_le_H_nine.trans (H_mono (by omega : 9 ≤ n - 1)))
      have h2 : H n = 4 :=
        le_antisymm ((H_mono h10_13).trans H_thirteen_le_four)
          (four_le_H_nine.trans (H_mono (by omega : 9 ≤ n)))
      exact stepPred (by omega) (by omega)
    by_cases h14 : n = 14
    · subst h14
      have hH14 : H 14 = 5 :=
        le_antisymm ((H_mono (by omega : 14 ≤ 17)).trans H_seventeen_le_five) five_le_H_fourteen
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 9 < 14)
        (by have := four_le_H_nine; omega) (by omega) G
    · have h1 : H (n - 1) = 5 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 17)).trans H_seventeen_le_five)
          (five_le_H_fourteen.trans (H_mono (by omega : 14 ≤ n - 1)))
      have h2 : H n = 5 :=
        le_antisymm ((H_mono hn).trans H_seventeen_le_five)
          (five_le_H_fourteen.trans (H_mono (by omega : 14 ≤ n)))
      exact stepPred (by omega) (by omega)

end SmallRamseyBounds


/-! ### Unconditional Ramsey Bounds `R(3, 6) ≤ 18` and `R(3, 7) ≥ 23`, and `erdos_151_le_22` -/

section Ramsey36And37

/-- Helper: if a triangle-free graph `G` on `Fin n` has an independent set of size `k`
whenever `k ≤ H m` and `U` is a subset of size `≥ m`, then `G` has an independent set of
size `k` inside `U`. -/
private lemma exists_indep_in_finset {n m k : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) (hHm : k ≤ H m) {U : Finset (Fin n)} (hU : m ≤ U.card) :
    ∃ s : Finset (Fin n), s ⊆ U ∧ G.IsNIndepSet k s := by
  let GU : SimpleGraph (Fin U.card) := inducedFinGraph G U
  let emb : Fin U.card ↪ Fin n :=
    ⟨fun i ↦ ((U.equivFin.symm i) : Fin n),
      fun i j hij ↦ U.equivFin.symm.injective (Subtype.ext hij)⟩
  have hGU : GU.CliqueFree 3 := by
    intro t ht
    apply hG (t.map emb)
    refine ⟨?_, by simp [ht.card_eq]⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    exact ht.isClique hi hj (fun h ↦ hxy (congrArg emb h))
  rcases H_spec U.card GU hGU with ⟨t, ht⟩
  have hk_le : k ≤ t.card := by
    rw [ht.card_eq]
    exact hHm.trans (H_mono hU)
  rcases Finset.exists_subset_card_eq hk_le with ⟨t', ht'_sub, ht'_card⟩
  refine ⟨t'.map emb, ?_, ?_, by rw [Finset.card_map, ht'_card]⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (U.equivFin.symm i).property
  · intro x hx y hy hxy hadj
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    exact ht.isIndepSet (ht'_sub hi) (ht'_sub hj) (fun h ↦ hxy (congrArg emb h)) hadj

/-- **Unconditional bound `R(3, 6) ≤ 18`**, i.e., `6 ≤ H 18`, via the Red-Edge Matching
proof (5-regularity → codegree `∈ {1, 2}` → non-edge with codegree 1 → 3-matching between
`N(u) \ {v}` and `N(v) \ {u}` → 6-independent set). Zero `native_decide`. -/
theorem six_le_H_eighteen : 6 ≤ H 18 := by
  classical
  unfold H
  apply le_csSup (bddAbove_H_set 18)
  intro G hG
  by_contra hno6
  have hle5 : ∀ s : Finset (Fin 18), G.IsIndepSet (s : Set (Fin 18)) → s.card ≤ 5 := by
    intro s hs
    by_contra hgt
    push Not at hgt
    rcases Finset.exists_subset_card_eq hgt with ⟨s', hs'_sub, hs'_card⟩
    exact hno6 ⟨s', fun x hx y hy hxy ↦ hs (hs'_sub hx) (hs'_sub hy) hxy, hs'_card⟩
  let N : Fin 18 → Finset (Fin 18) := fun v ↦ Finset.univ.filter (G.Adj v)
  have hN_ind : ∀ v : Fin 18, G.IsIndepSet (N v : Set (Fin 18)) := by
    intro v x hx y hy hxy hadj
    have hxv : G.Adj v x := (Finset.mem_filter.mp hx).2
    have hyv : G.Adj v y := (Finset.mem_filter.mp hy).2
    apply hG {v, x, y}
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hxv
      · exact hyv
      · exact hxv.symm
      · exact absurd rfl hab
      · exact hadj
      · exact hyv.symm
      · exact hadj.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem (by simp [hxv.ne, hyv.ne]),
          Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  -- L2a: 4 ≤ deg(v) ≤ 5 for all v
  have hdeg_le5 : ∀ v : Fin 18, (N v).card ≤ 5 := fun v ↦ hle5 (N v) (hN_ind v)
  have hdeg_ge4 : ∀ v : Fin 18, 4 ≤ (N v).card := by
    intro v
    by_contra hlt
    push Not at hlt
    let M : Finset (Fin 18) := Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w)
    have hM_card : 14 ≤ M.card := by
      have hpart : (Finset.univ : Finset (Fin 18)) = insert v (N v ∪ M) := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, N, M, Finset.mem_filter,
          true_and, true_iff]
        by_cases hw : w = v
        · exact Or.inl hw
        · by_cases ha : G.Adj v w
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr ⟨hw, ha⟩)
      have h1 : (Finset.univ : Finset (Fin 18)).card = 18 := by simp
      rw [hpart] at h1
      have h2 := (Finset.card_insert_le v (N v ∪ M)).trans
        (Nat.add_le_add_right (Finset.card_union_le (N v) M) 1)
      omega
    rcases exists_indep_in_finset G hG five_le_H_fourteen hM_card with ⟨s, hs_sub, hs_ind, hs_card⟩
    have hv_not : v ∉ s := fun hv ↦ (Finset.mem_filter.mp (hs_sub hv)).2.1 rfl
    have h6 : G.IsIndepSet ((insert v s : Finset (Fin 18)) : Set (Fin 18)) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp (hs_sub hy)).2.2 hadj
      · exact (Finset.mem_filter.mp (hs_sub hx)).2.2 hadj.symm
      · exact hs_ind hx hy hxy hadj
    have hle := hle5 (insert v s) h6
    rw [Finset.card_insert_of_notMem hv_not, hs_card] at hle
    omega
  -- L2b: 5-regularity (no vertex has degree 4)
  have hreg5 : ∀ v : Fin 18, (N v).card = 5 := by
    intro v
    have h4 := hdeg_ge4 v
    have h5 := hdeg_le5 v
    by_contra hne
    have hdeg4 : (N v).card = 4 := by omega
    let S : Finset (Fin 18) := N v
    have hS_card : S.card = 4 := hdeg4
    let M : Finset (Fin 18) := Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w)
    have hM_card : M.card = 13 := by
      have hdisj1 : v ∉ S ∪ M := by
        simp [S, M, N, G.loopless.irrefl]
      have hdisj2 : Disjoint S M := by
        rw [Finset.disjoint_left]
        intro w hwS hwM
        exact (Finset.mem_filter.mp hwM).2.2 (Finset.mem_filter.mp hwS).2
      have hpart : (Finset.univ : Finset (Fin 18)) = insert v (S ∪ M) := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S, M, N,
          Finset.mem_filter, true_and, true_iff]
        by_cases hw : w = v
        · exact Or.inl hw
        · by_cases ha : G.Adj v w
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr ⟨hw, ha⟩)
      have h1 : (Finset.univ : Finset (Fin 18)).card = 18 := by simp
      rw [hpart, Finset.card_insert_of_notMem hdisj1, Finset.card_union_of_disjoint hdisj2] at h1
      omega
    have hM_deg4 : ∀ x ∈ M, (N x ∩ M).card = 4 := by
      intro x hxM
      have hxv : x ≠ v ∧ ¬ G.Adj v x := (Finset.mem_filter.mp hxM).2
      have hle4 : (N x ∩ M).card ≤ 4 := by
        have hv_not : v ∉ N x ∩ M := fun h ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2.1 rfl
        have hind : G.IsIndepSet ((insert v (N x ∩ M) : Finset (Fin 18)) : Set (Fin 18)) := by
          intro a ha b hb hab hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2.2 hadj
          · exact (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2.2 hadj.symm
          · exact hN_ind x (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab hadj
        have h := hle5 (insert v (N x ∩ M)) hind
        rw [Finset.card_insert_of_notMem hv_not] at h
        omega
      have hge4 : 4 ≤ (N x ∩ M).card := by
        by_contra hlt
        push Not at hlt
        let R : Finset (Fin 18) := M.filter (fun w ↦ w ≠ x ∧ ¬ G.Adj x w)
        have hR_card : 9 ≤ R.card := by
          have hsub : M ⊆ insert x ((N x ∩ M) ∪ R) := by
            intro w hwM
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, N, R,
              Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hwx : w = x
            · exact Or.inl hwx
            · by_cases ha : G.Adj x w
              · exact Or.inr (Or.inl ⟨ha, hwM⟩)
              · exact Or.inr (Or.inr ⟨hwM, hwx, ha⟩)
          have h1 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le x _).trans
            (Nat.add_le_add_right (Finset.card_union_le (N x ∩ M) R) 1))
          omega
        rcases exists_indep_in_finset G hG four_le_H_nine hR_card with ⟨t, ht_sub, ht_ind, ht_card⟩
        have hv_not : v ∉ t := fun hv ↦
          (Finset.mem_filter.mp (Finset.mem_filter.mp (ht_sub hv)).1).2.1 rfl
        have hx_not : x ∉ t := fun hx ↦ (Finset.mem_filter.mp (ht_sub hx)).2.1 rfl
        have hind : G.IsIndepSet ((insert v (insert x t) : Finset (Fin 18)) : Set (Fin 18)) := by
          intro a ha b hb hab hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
          · exact absurd rfl hab
          · exact hxv.2 hadj
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (ht_sub hb)).1).2.2 hadj
          · exact hxv.2 hadj.symm
          · exact absurd rfl hab
          · exact (Finset.mem_filter.mp (ht_sub hb)).2.2 hadj
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (ht_sub ha)).1).2.2 hadj.symm
          · exact (Finset.mem_filter.mp (ht_sub ha)).2.2 hadj.symm
          · exact ht_ind ha hb hab hadj
        have h := hle5 (insert v (insert x t)) hind
        rw [Finset.card_insert_of_notMem (by simp [hxv.1.symm, hv_not]),
            Finset.card_insert_of_notMem hx_not, ht_card] at h
        omega
      omega
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨b, hbS⟩
    have hbv : G.Adj v b := (Finset.mem_filter.mp hbS).2
    have hbM_ge3 : 3 ≤ (N b ∩ M).card := by
      have hsub : N b ⊆ insert v (N b ∩ M) := by
        intro w hwb
        have hbw : G.Adj b w := (Finset.mem_filter.mp hwb).2
        simp only [Finset.mem_insert, Finset.mem_inter, M, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases hwv : w = v
        · exact Or.inl hwv
        · refine Or.inr ⟨hwb, hwv, fun hvw ↦ ?_⟩
          exact hN_ind v hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩) hbw.ne hbw
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le v (N b ∩ M))
      have h2 := hdeg_ge4 b
      omega
    rcases Finset.exists_subset_card_eq hbM_ge3 with ⟨T, hT_sub, hT_card⟩
    have hT_no_S : ∀ x ∈ T, ∀ y ∈ S.erase b, ¬ G.Adj x y := by
      intro x hxT y hyS hxy
      have hxNb : x ∈ N b := (Finset.mem_inter.mp (hT_sub hxT)).1
      have hxM : x ∈ M := (Finset.mem_inter.mp (hT_sub hxT)).2
      have hxb : G.Adj x b := (Finset.mem_filter.mp hxNb).2.symm
      have hyb : y ≠ b := (Finset.mem_erase.mp hyS).1
      have hyS' : y ∈ S := (Finset.mem_erase.mp hyS).2
      have hb_not_M : b ∉ M := fun h ↦ (Finset.mem_filter.mp h).2.2 hbv
      have hy_not_M : y ∉ M := fun h ↦ (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hyS').2
      have hsub : insert y (insert b (N x ∩ M)) ⊆ N x := by
        intro w hw
        simp only [Finset.mem_insert] at hw
        rcases hw with rfl | rfl | hw
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
        · exact (Finset.mem_inter.mp hw).1
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hyb, hy_not_M]),
          Finset.card_insert_of_notMem (by simp [hb_not_M]), hM_deg4 x hxM] at h1
      have h2 := hdeg_le5 x
      omega
    have hdisj_TS : Disjoint T (S.erase b) := by
      rw [Finset.disjoint_left]
      intro w hwT hwS
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hT_sub hwT)).2).2.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hwS).2).2
    have hind6 : G.IsIndepSet ((T ∪ S.erase b : Finset (Fin 18)) : Set (Fin 18)) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hN_ind b (Finset.mem_inter.mp (hT_sub hx)).1
          (Finset.mem_inter.mp (hT_sub hy)).1 hxy hadj
      · exact hT_no_S x hx y hy hadj
      · exact hT_no_S y hy x hx hadj.symm
      · exact hN_ind v (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 hxy hadj
    have h6 := hle5 (T ∪ S.erase b) hind6
    rw [Finset.card_union_of_disjoint hdisj_TS, hT_card, Finset.card_erase_of_mem hbS] at h6
    omega
  -- L3: For every non-edge xy (x ≠ y, ¬ G.Adj x y), 1 ≤ |N x ∩ N y| ≤ 2
  have hcodeg : ∀ x y : Fin 18, x ≠ y → ¬ G.Adj x y →
      1 ≤ (N x ∩ N y).card ∧ (N x ∩ N y).card ≤ 2 := by
    intro x y hxy hna
    constructor
    · by_contra h0
      push Not at h0
      have hzero : N x ∩ N y = ∅ := Finset.card_eq_zero.mp (by omega)
      have hy_not : y ∉ N x := fun hy ↦ hna (Finset.mem_filter.mp hy).2
      have hind6 : G.IsIndepSet ((insert y (N x) : Finset (Fin 18)) : Set (Fin 18)) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · have : b ∈ N x ∩ N a := Finset.mem_inter.mpr
            ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
          rw [hzero] at this; exact Finset.notMem_empty _ this
        · have : a ∈ N x ∩ N b := Finset.mem_inter.mpr
            ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩⟩
          rw [hzero] at this; exact Finset.notMem_empty _ this
        · exact hN_ind x ha hb hab hadj
      have h6 := hle5 (insert y (N x)) hind6
      rw [Finset.card_insert_of_notMem hy_not, hreg5 x] at h6
      omega
    · by_contra hge3
      push Not at hge3
      let R : Finset (Fin 18) := Finset.univ.filter
        (fun w ↦ w ≠ x ∧ w ≠ y ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w)
      have hR_card : 9 ≤ R.card := by
        have hpart : (Finset.univ : Finset (Fin 18)) ⊆ insert x (insert y ((N x ∪ N y) ∪ R)) := by
          intro w _
          simp only [Finset.mem_insert, Finset.mem_union, N, R, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases hwx : w = x
          · exact Or.inl hwx
          · by_cases hwy : w = y
            · exact Or.inr (Or.inl hwy)
            · by_cases hax : G.Adj x w
              · exact Or.inr (Or.inr (Or.inl (Or.inl hax)))
              · by_cases hay : G.Adj y w
                · exact Or.inr (Or.inr (Or.inl (Or.inr hay)))
                · exact Or.inr (Or.inr (Or.inr ⟨hwx, hwy, hax, hay⟩))
        have h1 : 18 ≤ 1 + (1 + ((N x ∪ N y).card + R.card)) := by
          have hu : (Finset.univ : Finset (Fin 18)).card = 18 := by simp
          have hle := Finset.card_le_card hpart
          rw [hu] at hle
          have h2 := hle.trans ((Finset.card_insert_le x _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le y _).trans (Nat.add_le_add_right
              (Finset.card_union_le (N x ∪ N y) R) 1)) 1))
          omega
        have hunion := Finset.card_union_add_card_inter (N x) (N y)
        have hx5 := hreg5 x
        have hy5 := hreg5 y
        omega
      rcases exists_indep_in_finset G hG four_le_H_nine hR_card with ⟨t, ht_sub, ht_ind, ht_card⟩
      have hx_not : x ∉ t := fun hx ↦ (Finset.mem_filter.mp (ht_sub hx)).2.1 rfl
      have hy_not : y ∉ t := fun hy ↦ (Finset.mem_filter.mp (ht_sub hy)).2.2.1 rfl
      have hind6 : G.IsIndepSet ((insert x (insert y t) : Finset (Fin 18)) : Set (Fin 18)) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
        · exact absurd rfl hab
        · exact hna hadj
        · exact (Finset.mem_filter.mp (ht_sub hb)).2.2.2.1 hadj
        · exact hna hadj.symm
        · exact absurd rfl hab
        · exact (Finset.mem_filter.mp (ht_sub hb)).2.2.2.2 hadj
        · exact (Finset.mem_filter.mp (ht_sub ha)).2.2.2.1 hadj.symm
        · exact (Finset.mem_filter.mp (ht_sub ha)).2.2.2.2 hadj.symm
        · exact ht_ind ha hb hab hadj
      have h6 := hle5 (insert x (insert y t)) hind6
      rw [Finset.card_insert_of_notMem (by simp [hxy, hx_not]),
          Finset.card_insert_of_notMem hy_not, ht_card] at h6
      omega
  -- L4: Fix u = 0; there exists z ∈ M(u) with |N(u) ∩ N(z)| = 1
  let u : Fin 18 := 0
  let Mu : Finset (Fin 18) := Finset.univ.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)
  have hMu_card : Mu.card = 12 := by
    have hdisj1 : u ∉ N u ∪ Mu := by simp [N, Mu, G.loopless.irrefl]
    have hdisj2 : Disjoint (N u) Mu := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    have hpart : (Finset.univ : Finset (Fin 18)) = insert u (N u ∪ Mu) := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, N, Mu, Finset.mem_filter,
        true_and, true_iff]
      by_cases hw : w = u
      · exact Or.inl hw
      · by_cases ha : G.Adj u w
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr ⟨hw, ha⟩)
    have h1 : (Finset.univ : Finset (Fin 18)).card = 18 := by simp
    rw [hpart, Finset.card_insert_of_notMem hdisj1, Finset.card_union_of_disjoint hdisj2, hreg5 u] at h1
    omega
  have hex_z : ∃ z ∈ Mu, (N u ∩ N z).card = 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ z ∈ Mu, 2 ≤ (N u ∩ N z).card := by
      intro z hz
      have hzu := (Finset.mem_filter.mp hz).2
      have hc := (hcodeg u z hzu.1.symm hzu.2).1
      have hne := hall z hz
      omega
    have hsum_ge24 : 24 ≤ ∑ z ∈ Mu, (N u ∩ N z).card := by
      have hgen : ∀ s : Finset (Fin 18), (∀ z ∈ s, 2 ≤ (N u ∩ N z).card) →
          2 * s.card ≤ ∑ z ∈ s, (N u ∩ N z).card := by
        intro s
        refine Finset.induction_on s (by simp) ?_
        intro x s hx ih hs
        rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
        have hx2 := hs x (Finset.mem_insert_self x s)
        have ih' := ih (fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))
        omega
      have h1 := hgen Mu hge2
      omega
    have hsum_eq20 : ∑ z ∈ Mu, (N u ∩ N z).card = 20 := by
      have hswap : ∑ z ∈ Mu, (N u ∩ N z).card = ∑ w ∈ N u, (N w ∩ Mu).card := by
        calc ∑ z ∈ Mu, (N u ∩ N z).card
            = ∑ z ∈ Mu, ∑ w ∈ N u, if G.Adj w z then 1 else 0 := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [← Finset.card_filter]
              congr 1; ext w
              simp only [Finset.mem_inter, Finset.mem_filter, N, Finset.mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
          _ = ∑ w ∈ N u, ∑ z ∈ Mu, if G.Adj w z then 1 else 0 := Finset.sum_comm
          _ = ∑ w ∈ N u, (N w ∩ Mu).card := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [← Finset.card_filter]
              congr 1; ext z
              simp only [Finset.mem_inter, Finset.mem_filter, N, Finset.mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
      rw [hswap]
      have h4 : ∀ w ∈ N u, (N w ∩ Mu).card = 4 := by
        intro w hwNu
        have huw : G.Adj u w := (Finset.mem_filter.mp hwNu).2
        have heq : N w ∩ Mu = (N w).erase u := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase, N, Mu, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hwx, hxu, _⟩; exact ⟨hxu, hwx⟩
          · rintro ⟨hxu, hwx⟩
            refine ⟨hwx, hxu, fun hux ↦ ?_⟩
            exact hN_ind u hwNu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩) hwx.ne hwx
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw.symm⟩),
            hreg5 w]
      rw [Finset.sum_congr rfl h4]
      simp [hreg5 u]
    omega
  rcases hex_z with ⟨z, hzMu, hz_codeg⟩
  have hzu : z ≠ u ∧ ¬ G.Adj u z := (Finset.mem_filter.mp hzMu).2
  rcases Finset.card_eq_one.mp hz_codeg with ⟨v, hv_eq⟩
  have hv_mem : v ∈ N u ∩ N z := by rw [hv_eq]; exact Finset.mem_singleton_self v
  have huv : G.Adj u v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv_mem).1).2
  have hzv : G.Adj z v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv_mem).2).2
  -- M1: Partition around red edge uv: C = N u  {v}, D = N v  {u}
  let C : Finset (Fin 18) := (N u).erase v
  let D : Finset (Fin 18) := (N v).erase u
  have hC_card : C.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩), hreg5 u]
  have hD_card : D.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩), hreg5 v]
  have hCD_disj : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro x hxC hxD
    have hux : G.Adj u x := (Finset.mem_filter.mp (Finset.mem_erase.mp hxC).2).2
    have hvx : G.Adj v x := (Finset.mem_filter.mp (Finset.mem_erase.mp hxD).2).2
    exact hN_ind u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩) hvx.ne hvx
  have hzD : z ∈ D := Finset.mem_erase.mpr
    ⟨hzu.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv.symm⟩⟩
  have hz_no_C : ∀ c ∈ C, ¬ G.Adj z c := by
    intro c hcC hzc
    have hc_in : c ∈ N u ∩ N z := Finset.mem_inter.mpr
      ⟨(Finset.mem_erase.mp hcC).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc⟩⟩
    rw [hv_eq, Finset.mem_singleton] at hc_in
    exact (Finset.mem_erase.mp hcC).1 hc_in
  -- Matching property: each d ∈ D has ≤ 1 neighbor in C, each c ∈ C has ≤ 1 neighbor in D
  have hD_le1 : ∀ d ∈ D, (C ∩ N d).card ≤ 1 := by
    intro d hdD
    have hdu : d ≠ u := (Finset.mem_erase.mp hdD).1
    have hvd : G.Adj v d := (Finset.mem_filter.mp (Finset.mem_erase.mp hdD).2).2
    have hud_na : ¬ G.Adj u d := fun hud ↦
      hN_ind u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hud⟩) hvd.ne hvd
    have hc2 := (hcodeg u d hdu.symm hud_na).2
    have hv_in : v ∈ N u ∩ N d := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvd.symm⟩⟩
    have hsub : insert v (C ∩ N d) ⊆ N u ∩ N d := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv_in
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).2, (Finset.mem_inter.mp hx).2⟩
    have hv_not : v ∉ C ∩ N d := fun h ↦ (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not] at h1
    omega
  have hC_le1 : ∀ c ∈ C, (D ∩ N c).card ≤ 1 := by
    intro c hcC
    have hcv : c ≠ v := (Finset.mem_erase.mp hcC).1
    have huc : G.Adj u c := (Finset.mem_filter.mp (Finset.mem_erase.mp hcC).2).2
    have hvc_na : ¬ G.Adj v c := fun hvc ↦
      hN_ind u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩) hvc.ne hvc
    have hc2 := (hcodeg v c hcv.symm hvc_na).2
    have hu_in : u ∈ N v ∩ N c := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc.symm⟩⟩
    have hsub : insert u (D ∩ N c) ⊆ N v ∩ N c := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu_in
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).2, (Finset.mem_inter.mp hx).2⟩
    have hu_not : u ∉ D ∩ N c := fun h ↦ (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not] at h1
    omega
  -- Every d ∈ D  {z} MUST have a neighbor in C (otherwise {z, d} ∪ C is an indep 6-set!)
  have hD_matched : ∀ d ∈ D.erase z, (C ∩ N d).card = 1 := by
    intro d hd
    have hdz : d ≠ z := (Finset.mem_erase.mp hd).1
    have hdD : d ∈ D := (Finset.mem_erase.mp hd).2
    have hle1 := hD_le1 d hdD
    by_contra hne1
    have h0 : C ∩ N d = ∅ := Finset.card_eq_zero.mp (by omega)
    have hd_no_C : ∀ c ∈ C, ¬ G.Adj d c := by
      intro c hcC hdc
      have : c ∈ C ∩ N d := Finset.mem_inter.mpr
        ⟨hcC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdc⟩⟩
      rw [h0] at this; exact Finset.notMem_empty _ this
    have hz_not_C : z ∉ C := Finset.disjoint_right.mp hCD_disj hzD
    have hd_not_C : d ∉ C := Finset.disjoint_right.mp hCD_disj hdD
    have hind6 : G.IsIndepSet ((insert z (insert d C) : Finset (Fin 18)) : Set (Fin 18)) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact absurd rfl hxy
      · exact hN_ind v (Finset.mem_erase.mp hzD).2 (Finset.mem_erase.mp hdD).2 hxy hadj
      · exact hz_no_C y hy hadj
      · exact hN_ind v (Finset.mem_erase.mp hdD).2 (Finset.mem_erase.mp hzD).2 hxy hadj
      · exact absurd rfl hxy
      · exact hd_no_C y hy hadj
      · exact hz_no_C x hx hadj.symm
      · exact hd_no_C x hx hadj.symm
      · exact hN_ind u (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 hxy hadj
    have h6 := hle5 (insert z (insert d C)) hind6
    rw [Finset.card_insert_of_notMem (by simp [hdz.symm, hz_not_C]),
        Finset.card_insert_of_notMem hd_not_C, hC_card] at h6
    omega
  -- Extract the 3 matched vertices in D  {z} and their unique partners in C, plus unmatched a ∈ C
  have hDz_card : (D.erase z).card = 3 := by
    rw [Finset.card_erase_of_mem hzD, hD_card]
  rcases Finset.card_eq_three.mp hDz_card with ⟨d1, d2, d3, hd12, hd13, hd23, hDz_eq⟩
  have hd1 : d1 ∈ D.erase z := by rw [hDz_eq]; simp
  have hd2 : d2 ∈ D.erase z := by rw [hDz_eq]; simp
  have hd3 : d3 ∈ D.erase z := by rw [hDz_eq]; simp
  rcases Finset.card_eq_one.mp (hD_matched d1 hd1) with ⟨c1, hc1_eq⟩
  rcases Finset.card_eq_one.mp (hD_matched d2 hd2) with ⟨c2, hc2_eq⟩
  rcases Finset.card_eq_one.mp (hD_matched d3 hd3) with ⟨c3, hc3_eq⟩
  have hc1_mem : c1 ∈ C ∩ N d1 := by rw [hc1_eq]; exact Finset.mem_singleton_self c1
  have hc2_mem : c2 ∈ C ∩ N d2 := by rw [hc2_eq]; exact Finset.mem_singleton_self c2
  have hc3_mem : c3 ∈ C ∩ N d3 := by rw [hc3_eq]; exact Finset.mem_singleton_self c3
  have hc1C : c1 ∈ C := (Finset.mem_inter.mp hc1_mem).1
  have hc2C : c2 ∈ C := (Finset.mem_inter.mp hc2_mem).1
  have hc3C : c3 ∈ C := (Finset.mem_inter.mp hc3_mem).1
  have hadj1 : G.Adj d1 c1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc1_mem).2).2
  have hadj2 : G.Adj d2 c2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc2_mem).2).2
  have hadj3 : G.Adj d3 c3 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc3_mem).2).2
  have huniqD : ∀ c ∈ C, ∀ x ∈ D, ∀ y ∈ D, G.Adj c x → G.Adj c y → x = y := by
    intro c hcC x hxD y hyD hcx hcy
    by_contra hne
    have hsub : ({x, y} : Finset (Fin 18)) ⊆ D ∩ N c := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩⟩
      · exact Finset.mem_inter.mpr ⟨hyD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩⟩
    have h2 : 2 ≤ (D ∩ N c).card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this; exact this
    have := hC_le1 c hcC; omega
  have hc12 : c1 ≠ c2 := fun h ↦ hd12 (huniqD c1 hc1C d1 (Finset.mem_erase.mp hd1).2
    d2 (Finset.mem_erase.mp hd2).2 hadj1.symm (h ▸ hadj2.symm))
  have hc13 : c1 ≠ c3 := fun h ↦ hd13 (huniqD c1 hc1C d1 (Finset.mem_erase.mp hd1).2
    d3 (Finset.mem_erase.mp hd3).2 hadj1.symm (h ▸ hadj3.symm))
  have hc23 : c2 ≠ c3 := fun h ↦ hd23 (huniqD c2 hc2C d2 (Finset.mem_erase.mp hd2).2
    d3 (Finset.mem_erase.mp hd3).2 hadj2.symm (h ▸ hadj3.symm))
  have hC_rem_card : (C \ {c1, c2, c3}).card = 1 := by
    have hsub : ({c1, c2, c3} : Finset (Fin 18)) ⊆ C := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hC_card,
        Finset.card_insert_of_notMem (by simp [hc12, hc13]),
        Finset.card_insert_of_notMem (by simp [hc23]), Finset.card_singleton]
  rcases Finset.card_eq_one.mp hC_rem_card with ⟨a, ha_eq⟩
  have ha_mem : a ∈ C \ {c1, c2, c3} := by rw [ha_eq]; exact Finset.mem_singleton_self a
  have haC : a ∈ C := (Finset.mem_sdiff.mp ha_mem).1
  have ha_not3 : a ∉ ({c1, c2, c3} : Finset (Fin 18)) := (Finset.mem_sdiff.mp ha_mem).2
  have ha_no_D : ∀ d ∈ D, ¬ G.Adj a d := by
    intro d hdD had
    by_cases hdz : d = z
    · subst hdz; exact hz_no_C a haC had.symm
    · have hd' : d ∈ D.erase z := Finset.mem_erase.mpr ⟨hdz, hdD⟩
      rw [hDz_eq] at hd'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
      have ha_in : a ∈ C ∩ N d := Finset.mem_inter.mpr
        ⟨haC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, had.symm⟩⟩
      rcases hd' with rfl | rfl | rfl
      · rw [hc1_eq, Finset.mem_singleton] at ha_in; exact ha_not3 (by simp [ha_in])
      · rw [hc2_eq, Finset.mem_singleton] at ha_in; exact ha_not3 (by simp [ha_in])
      · rw [hc3_eq, Finset.mem_singleton] at ha_in; exact ha_not3 (by simp [ha_in])
  -- M2: Let W = V  ({u, v} ∪ C ∪ D) (size 8), T = {w ∈ W | ¬ G.Adj a w} (size 4)
  let Top : Finset (Fin 18) := insert u (insert v (C ∪ D))
  let W : Finset (Fin 18) := Finset.univ \ Top
  have hTop_card : Top.card = 10 := by
    have hu_not_CD : u ∉ C ∪ D := by
      simp only [Finset.mem_union, C, D, Finset.mem_erase, N, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_and]
      exact ⟨fun _ h ↦ G.loopless.irrefl u h, fun h _ ↦ h rfl⟩
    have hv_not_CD : v ∉ C ∪ D := by
      simp only [Finset.mem_union, C, D, Finset.mem_erase, N, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_and]
      exact ⟨fun h _ ↦ h rfl, fun _ h ↦ G.loopless.irrefl v h⟩
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, hu_not_CD]),
        Finset.card_insert_of_notMem hv_not_CD,
        Finset.card_union_of_disjoint hCD_disj, hC_card, hD_card]
  have hW_card : W.card = 8 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Top)]
    have : (Finset.univ : Finset (Fin 18)).card = 18 := by simp
    omega
  have hua : G.Adj u a := (Finset.mem_filter.mp (Finset.mem_erase.mp haC).2).2
  have haW_card : (N a ∩ W).card = 4 := by
    have heq : N a ∩ W = (N a).erase u := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase, W, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Top, Finset.mem_insert, Finset.mem_union, not_or]
      constructor
      · rintro ⟨hax, hxu, _, _, _⟩; exact ⟨hxu, hax⟩
      · rintro ⟨hxu, hax⟩
        have hax' : G.Adj a x := (Finset.mem_filter.mp hax).2
        refine ⟨hax, hxu, ?_, ?_, ?_⟩
        · rintro rfl
          exact hN_ind u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
            (Finset.mem_erase.mp haC).2 hax'.ne.symm hax'.symm
        · intro hxC
          exact hN_ind u (Finset.mem_erase.mp haC).2 (Finset.mem_erase.mp hxC).2 hax'.ne hax'
        · intro hxD; exact ha_no_D x hxD hax'
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua.symm⟩),
        hreg5 a]
  let T : Finset (Fin 18) := W.filter (fun w ↦ ¬ G.Adj a w)
  have hT_card : T.card = 4 := by
    have hdisj : Disjoint (N a ∩ W) T := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
    have hunion : (N a ∩ W) ∪ T = W := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, N, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases h : G.Adj a w <;> simp [h]
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hW_card, haW_card] at this
    omega
  by_cases hex_w : ∃ w ∈ T, ¬ G.Adj z w
  · rcases hex_w with ⟨w, hwT, hzw_na⟩
    have hwW : w ∈ W := (Finset.mem_filter.mp hwT).1
    have haw_na : ¬ G.Adj a w := (Finset.mem_filter.mp hwT).2
    have hpick : ∀ c d : Fin 18, G.Adj d c → ∃ x : Fin 18, (x = c ∨ x = d) ∧ ¬ G.Adj w x := by
      intro c d hdc
      by_cases hwc : G.Adj w c
      · refine ⟨d, Or.inr rfl, fun hwd ↦ ?_⟩
        exact hN_ind w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwd⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩) hdc.ne hdc
      · exact ⟨c, Or.inl rfl, hwc⟩
    rcases hpick c1 d1 hadj1 with ⟨x1, hx1, hwx1⟩
    rcases hpick c2 d2 hadj2 with ⟨x2, hx2, hwx2⟩
    rcases hpick c3 d3 hadj3 with ⟨x3, hx3, hwx3⟩
    have hTop_not_w : ∀ t ∈ Top, w ≠ t := by
      intro t ht hwt; subst hwt; exact (Finset.mem_sdiff.mp hwW).2 ht
    have haTop : a ∈ Top := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left D haC))
    have hzTop : z ∈ Top := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right C hzD))
    have hx_in_CD : ∀ {x c d : Fin 18}, c ∈ C → d ∈ D → (x = c ∨ x = d) → x ∈ C ∪ D := by
      intro x c d hc hd h
      rcases h with rfl | rfl
      · exact Finset.mem_union_left D hc
      · exact Finset.mem_union_right C hd
    have hx1CD := hx_in_CD hc1C (Finset.mem_erase.mp hd1).2 hx1
    have hx2CD := hx_in_CD hc2C (Finset.mem_erase.mp hd2).2 hx2
    have hx3CD := hx_in_CD hc3C (Finset.mem_erase.mp hd3).2 hx3
    have hne_CD : ∀ x ∈ C, ∀ y ∈ D, x ≠ y := fun x hx y hy h ↦
      Finset.disjoint_left.mp hCD_disj hx (h ▸ hy)
    have hno_cross : ∀ {i j : Fin 18},
        ((i = c1 ∨ i = d1) ∧ (j = c2 ∨ j = d2)) ∨
        ((i = c1 ∨ i = d1) ∧ (j = c3 ∨ j = d3)) ∨
        ((i = c2 ∨ i = d2) ∧ (j = c3 ∨ j = d3)) → i ≠ j ∧ ¬ G.Adj i j := by
      have hpair : ∀ {ci di cj dj : Fin 18}, ci ∈ C → cj ∈ C → di ∈ D → dj ∈ D →
          ci ≠ cj → di ≠ dj → G.Adj di ci → G.Adj dj cj →
          ∀ {i j}, (i = ci ∨ i = di) → (j = cj ∨ j = dj) → i ≠ j ∧ ¬ G.Adj i j := by
        intro ci di cj dj hci hcj hdi hdj hcc hdd haci hacj i j hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact ⟨hcc, fun h ↦ hN_ind u (Finset.mem_erase.mp hci).2
            (Finset.mem_erase.mp hcj).2 hcc h⟩
        · exact ⟨hne_CD _ hci _ hdj, fun h ↦ hdd (huniqD _ hci _ hdi _ hdj haci.symm h)⟩
        · exact ⟨(hne_CD _ hcj _ hdi).symm, fun h ↦
            hdd (huniqD _ hcj _ hdi _ hdj h.symm hacj.symm)⟩
        · exact ⟨hdd, fun h ↦ hN_ind v (Finset.mem_erase.mp hdi).2
            (Finset.mem_erase.mp hdj).2 hdd h⟩
      intro i j h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair hc1C hc2C (Finset.mem_erase.mp hd1).2 (Finset.mem_erase.mp hd2).2
          hc12 hd12 hadj1 hadj2 h1 h2
      · exact hpair hc1C hc3C (Finset.mem_erase.mp hd1).2 (Finset.mem_erase.mp hd3).2
          hc13 hd13 hadj1 hadj3 h1 h2
      · exact hpair hc2C hc3C (Finset.mem_erase.mp hd2).2 (Finset.mem_erase.mp hd3).2
          hc23 hd23 hadj2 hadj3 h1 h2
    have h12 := hno_cross (Or.inl ⟨hx1, hx2⟩)
    have h13 := hno_cross (Or.inr (Or.inl ⟨hx1, hx3⟩))
    have h23 := hno_cross (Or.inr (Or.inr ⟨hx2, hx3⟩))
    have ha_x : ∀ {x c d : Fin 18}, c ∈ ({c1, c2, c3} : Finset (Fin 18)) → d ∈ D →
        (x = c ∨ x = d) → a ≠ x ∧ ¬ G.Adj a x := by
      intro x c d hc hd hx
      rcases hx with rfl | rfl
      · have hac : a ≠ x := fun h ↦ ha_not3 (h ▸ hc)
        have hcC' : x ∈ C := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · exact hc1C
          · exact hc2C
          · exact hc3C
        exact ⟨hac, fun h ↦ hN_ind u (Finset.mem_erase.mp haC).2
          (Finset.mem_erase.mp hcC').2 hac h⟩
      · exact ⟨hne_CD a haC x hd, ha_no_D x hd⟩
    have hz_x : ∀ {x c d : Fin 18}, c ∈ C → d ∈ D.erase z →
        (x = c ∨ x = d) → z ≠ x ∧ ¬ G.Adj z x := by
      intro x c d hc hd hx
      rcases hx with rfl | rfl
      · exact ⟨(hne_CD x hc z hzD).symm, hz_no_C x hc⟩
      · have hzd : z ≠ x := (Finset.mem_erase.mp hd).1.symm
        exact ⟨hzd, fun h ↦ hN_ind v (Finset.mem_erase.mp hzD).2
          (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2 hzd h⟩
    have hax1 := ha_x (by simp) (Finset.mem_erase.mp hd1).2 hx1
    have hax2 := ha_x (by simp) (Finset.mem_erase.mp hd2).2 hx2
    have hax3 := ha_x (by simp) (Finset.mem_erase.mp hd3).2 hx3
    have hzx1 := hz_x hc1C hd1 hx1
    have hzx2 := hz_x hc2C hd2 hx2
    have hzx3 := hz_x hc3C hd3 hx3
    have haz : a ≠ z := hne_CD a haC z hzD
    have hwa : w ≠ a := hTop_not_w a haTop
    have hwz : w ≠ z := hTop_not_w z hzTop
    have hwx1_ne : w ≠ x1 := hTop_not_w x1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx1CD))
    have hwx2_ne : w ≠ x2 := hTop_not_w x2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx2CD))
    have hwx3_ne : w ≠ x3 := hTop_not_w x3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx3CD))
    let S6 : Finset (Fin 18) := {a, z, w, x1, x2, x3}
    have hS6_ind : G.IsIndepSet (S6 : Set (Fin 18)) := by
      intro p hp q hq hpq hadj
      simp only [S6, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact ha_no_D _ hzD hadj
      · exact haw_na hadj
      · exact hax1.2 hadj
      · exact hax2.2 hadj
      · exact hax3.2 hadj
      · exact ha_no_D _ hzD hadj.symm
      · exact absurd rfl hpq
      · exact hzw_na hadj
      · exact hzx1.2 hadj
      · exact hzx2.2 hadj
      · exact hzx3.2 hadj
      · exact haw_na hadj.symm
      · exact hzw_na hadj.symm
      · exact absurd rfl hpq
      · exact hwx1 hadj
      · exact hwx2 hadj
      · exact hwx3 hadj
      · exact hax1.2 hadj.symm
      · exact hzx1.2 hadj.symm
      · exact hwx1 hadj.symm
      · exact absurd rfl hpq
      · exact h12.2 hadj
      · exact h13.2 hadj
      · exact hax2.2 hadj.symm
      · exact hzx2.2 hadj.symm
      · exact hwx2 hadj.symm
      · exact h12.2 hadj.symm
      · exact absurd rfl hpq
      · exact h23.2 hadj
      · exact hax3.2 hadj.symm
      · exact hzx3.2 hadj.symm
      · exact hwx3 hadj.symm
      · exact h13.2 hadj.symm
      · exact h23.2 hadj.symm
      · exact absurd rfl hpq
    have hS6_card : S6.card = 6 := by
      simp only [S6]
      rw [Finset.card_insert_of_notMem (by simp [haz, hwa.symm, hax1.1, hax2.1, hax3.1]),
          Finset.card_insert_of_notMem (by simp [hwz.symm, hzx1.1, hzx2.1, hzx3.1]),
          Finset.card_insert_of_notMem (by simp [hwx1_ne, hwx2_ne, hwx3_ne]),
          Finset.card_insert_of_notMem (by simp [h12.1, h13.1]),
          Finset.card_insert_of_notMem (by simp [h23.1]),
          Finset.card_singleton]
    have h6 := hle5 S6 hS6_ind
    omega
  · push Not at hex_w
    -- Every w ∈ T is adjacent to z, so T ∪ {v} ⊆ N z is independent; adding a gives size 6!
    have hv_not_T : v ∉ T := fun hvT ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvT).1).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
    have ha_not_T : a ∉ T := fun haT ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp haT).1).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left D haC)))
    have hav_ne : a ≠ v := (Finset.mem_erase.mp haC).1
    have hav_na : ¬ G.Adj a v := fun hav ↦
      hN_ind u (Finset.mem_erase.mp haC).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
        hav_ne hav
    have hind6 : G.IsIndepSet ((insert a (insert v T) : Finset (Fin 18)) : Set (Fin 18)) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact absurd rfl hxy
      · exact hav_na hadj
      · exact (Finset.mem_filter.mp hy).2 hadj
      · exact hav_na hadj.symm
      · exact absurd rfl hxy
      · exact hN_ind z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_w y hy⟩) hxy hadj
      · exact (Finset.mem_filter.mp hx).2 hadj.symm
      · exact hN_ind z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_w x hx⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv⟩) hxy hadj
      · exact hN_ind z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_w x hx⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_w y hy⟩) hxy hadj
    have h6 := hle5 (insert a (insert v T)) hind6
    rw [Finset.card_insert_of_notMem (by simp [hav_ne, ha_not_T]),
        Finset.card_insert_of_notMem hv_not_T, hT_card] at h6
    omega

/-- Explicit `Z_11`-symmetric triangle-free witness graph on `Fin 22` with `α ≤ 6`,
proving `R(3, 7) ≥ 23` (`H 22 ≤ 6`).
Orbits: `A = {0..10}` (`Cay(Z_11, {1,3,8,10})`), `B = {11..21}` (`Cay(Z_11, {2,3,8,9})`),
cross edges `(u ∈ A, v ∈ B)` iff `(v - u) mod 11 ∈ {0, 4}`. -/
private def r37Adj (u v : Fin 22) : Bool :=
  let a := u.val
  let b := v.val
  if a < 11 && b < 11 then
    let d := (a + 11 - b) % 11
    d == 1 || d == 3 || d == 8 || d == 10
  else if 11 ≤ a && 11 ≤ b then
    let d := (a + 11 - b) % 11
    d == 2 || d == 3 || d == 8 || d == 9
  else if a < 11 && 11 ≤ b then
    let d := (b - a) % 11
    d == 0 || d == 4
  else
    let d := (a - b) % 11
    d == 0 || d == 4

/-- `Z_11` shift automorphism on `Fin 22` preserving `A = {0..10}` and `B = {11..21}`. -/
private def shift22 (k : Fin 11) (x : Fin 22) : Fin 22 :=
  if h : x.val < 11 then
    ⟨(x.val + k.val) % 11, by omega⟩
  else
    ⟨11 + ((x.val - 11 + k.val) % 11), by omega⟩

private lemma shift22_inj (k : Fin 11) : Function.Injective (shift22 k) := by
  have hall : ∀ k : Fin 11, ∀ x y : Fin 22, shift22 k x = shift22 k y → x = y := by decide
  exact hall k

private lemma r37Adj_shift22 (k : Fin 11) (x y : Fin 22) :
    r37Adj (shift22 k x) (shift22 k y) = r37Adj x y := by
  have hall : ∀ k : Fin 11, ∀ x y : Fin 22,
      r37Adj (shift22 k x) (shift22 k y) = r37Adj x y := by decide
  exact hall k x y

private lemma hclassB_aux : ∀ (b12 b15 b16 b17 b18 b21 : Bool),
    ((b12 && b15) = false) → ((b12 && b21) = false) → ((b15 && b17) = false) →
    ((b15 && b18) = false) → ((b16 && b18) = false) → ((b18 && b21) = false) →
    4 ≤ 1 + (if b12 then 1 else 0) + (if b15 then 1 else 0) + (if b16 then 1 else 0) +
      (if b17 then 1 else 0) + (if b18 then 1 else 0) + (if b21 then 1 else 0) →
    (1 + (if b12 then 1 else 0) + (if b15 then 1 else 0) + (if b16 then 1 else 0) +
      (if b17 then 1 else 0) + (if b18 then 1 else 0) + (if b21 then 1 else 0) = 4) ∧
    ((b12 && b16 && b17) = true ∨ (b12 && b17 && b18) = true ∨
     (b15 && b16 && b21) = true ∨ (b16 && b17 && b21) = true) := by
  intro b12 b15 b16 b17 b18 b21
  cases b12 <;> cases b15 <;> cases b16 <;> cases b17 <;> cases b18 <;> cases b21 <;> decide

/-- Unconditional bound `R(3, 7) ≥ 23`, i.e., `H 22 ≤ 6`
(witness: `Z_11`-symmetric 22-vertex graph `r37Adj`, zero `native_decide`). -/
theorem H_twentyTwo_le_six : H 22 ≤ 6 := by
  let G : SimpleGraph (Fin 22) := {
    Adj := fun u v ↦ r37Adj u v = true
    symm := ⟨by decide⟩
    loopless := ⟨by decide⟩
  }
  have htri : G.CliqueFree 3 := by
    have h0 : ∀ v w : Fin 22, ¬ (r37Adj 0 v = true ∧ r37Adj 0 w = true ∧ r37Adj v w = true) :=
      by decide
    have h11 : ∀ v w : Fin 22, ¬ (r37Adj 11 v = true ∧ r37Adj 11 w = true ∧ r37Adj v w = true) :=
      by decide
    intro s hs
    rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 : r37Adj a b = true := hs.isClique (by simp) (by simp) hab
    have h2 : r37Adj a c = true := hs.isClique (by simp) (by simp) hac
    have h3 : r37Adj b c = true := hs.isClique (by simp) (by simp) hbc
    let k : Fin 11 := ⟨(11 - a.val % 11) % 11, by omega⟩
    have h1' : r37Adj (shift22 k a) (shift22 k b) = true := by rw [r37Adj_shift22]; exact h1
    have h2' : r37Adj (shift22 k a) (shift22 k c) = true := by rw [r37Adj_shift22]; exact h2
    have h3' : r37Adj (shift22 k b) (shift22 k c) = true := by rw [r37Adj_shift22]; exact h3
    by_cases ha : a.val < 11
    · have ha0 : shift22 k a = 0 := by
        ext; simp [shift22, k, ha]; omega
      rw [ha0] at h1' h2'
      exact h0 _ _ ⟨h1', h2', h3'⟩
    · have ha11 : shift22 k a = 11 := by
        ext; simp [shift22, k, ha]; omega
      rw [ha11] at h1' h2'
      exact h11 _ _ ⟨h1', h2', h3'⟩
  apply H_le_of_witness G htri
  intro s hs
  let A : Finset (Fin 22) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
  let B : Finset (Fin 22) := {11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21}
  have hcov : ∀ t : Finset (Fin 22), t.card ≤ (t ∩ A).card + (t ∩ B).card := by
    intro t
    have hall : ∀ x : Fin 22, x ∈ A ∨ x ∈ B := by decide
    have hsub : t ⊆ (t ∩ A) ∪ (t ∩ B) := by
      intro x hx
      rcases hall x with h | h <;> simp [hx, h]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_cases hA4 : 4 ≤ (s ∩ A).card
  · rcases Finset.card_pos.mp (by omega : 0 < (s ∩ A).card) with ⟨v0, hv0⟩
    have hv0s : v0 ∈ s := (Finset.mem_inter.mp hv0).1
    have hv0A : v0 ∈ A := (Finset.mem_inter.mp hv0).2
    have hv0_lt : v0.val < 11 := by
      have h : ∀ x ∈ A, x.val < 11 := by decide
      exact h v0 hv0A
    let k : Fin 11 := ⟨(11 - v0.val) % 11, by omega⟩
    let emb : Fin 22 ↪ Fin 22 := ⟨shift22 k, shift22_inj k⟩
    let s' : Finset (Fin 22) := s.map emb
    have hs'_card : s'.card = s.card := Finset.card_map emb
    have hs'_ind : G.IsIndepSet (s' : Set (Fin 22)) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h ↦ hxy (congrArg emb h)
      have hadj' : G.Adj a b := by
        change r37Adj a b = true
        rw [← r37Adj_shift22 k a b]
        exact hadj
      exact hs ha hb hab hadj'
    have h0_in : (0 : Fin 22) ∈ s' := by
      refine Finset.mem_map.mpr ⟨v0, hv0s, ?_⟩
      ext; simp [emb, shift22, k, hv0_lt]; omega
    have hA_card : 4 ≤ (s' ∩ A).card := by
      have hmap_sub : (s ∩ A).map emb ⊆ s' ∩ A := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_inter.mp hy with ⟨hys, hyA⟩
        refine Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨y, hys, rfl⟩, ?_⟩
        have hpres : ∀ k : Fin 11, ∀ y ∈ A, shift22 k y ∈ A := by decide
        exact hpres k y hyA
      have := Finset.card_le_card hmap_sub
      rw [Finset.card_map] at this
      omega
    -- Since 0 ∈ s', {1, 3, 8, 10} ∩ s' = ∅, leaving only {2, 4, 5, 6, 7, 9} in A  {0}
    have h1n : (1 : Fin 22) ∉ s' := fun h ↦ hs'_ind h0_in h (by decide) (by decide)
    have h3n : (3 : Fin 22) ∉ s' := fun h ↦ hs'_ind h0_in h (by decide) (by decide)
    have h8n : (8 : Fin 22) ∉ s' := fun h ↦ hs'_ind h0_in h (by decide) (by decide)
    have h10n : (10 : Fin 22) ∉ s' := fun h ↦ hs'_ind h0_in h (by decide) (by decide)
    -- 6-bit Boolean classification (64 cases, instant in kernel):
    -- any independent subset of {0,2,4,5,6,7,9} containing 0 of size ≥ 4 has size = 4
    -- and is one of {0,2,4,6}, {0,2,4,9}, {0,2,7,9}, {0,5,7,9}.
    have hclassA : ∀ (b2 b4 b5 b6 b7 b9 : Bool),
        ((b2 && b5) = false) → ((b4 && b5) = false) → ((b5 && b6) = false) →
        ((b6 && b7) = false) → ((b6 && b9) = false) → ((b4 && b7) = false) →
        4 ≤ 1 + (if b2 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
          (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b9 then 1 else 0) →
        (1 + (if b2 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
          (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b9 then 1 else 0) = 4) ∧
        ((b2 && b4 && b6) = true ∨ (b2 && b4 && b9) = true ∨
         (b2 && b7 && b9) = true ∨ (b5 && b7 && b9) = true) := by decide
    have hA_eq : (s' ∩ A).card = 1 +
        (if decide ((2 : Fin 22) ∈ s') then 1 else 0) +
        (if decide ((4 : Fin 22) ∈ s') then 1 else 0) +
        (if decide ((5 : Fin 22) ∈ s') then 1 else 0) +
        (if decide ((6 : Fin 22) ∈ s') then 1 else 0) +
        (if decide ((7 : Fin 22) ∈ s') then 1 else 0) +
        (if decide ((9 : Fin 22) ∈ s') then 1 else 0) := by
      have h1 : (s' ∩ A).card = ∑ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 22)),
          if x ∈ s' then 1 else 0 := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [h0_in, h1n, h3n, h8n, h10n, ↓reduceIte, decide_eq_true_eq]
      omega
    have hpair_f : ∀ x y : Fin 22, x ≠ y → G.Adj x y →
        ((decide (x ∈ s') && decide (y ∈ s')) = false) := by
      intro x y hne hadj
      by_cases hx : x ∈ s'
      · have hy : y ∉ s' := fun hy ↦ hs'_ind hx hy hne hadj
        simp [hx, hy]
      · simp [hx]
    have hcl := hclassA
      (decide ((2 : Fin 22) ∈ s')) (decide ((4 : Fin 22) ∈ s')) (decide ((5 : Fin 22) ∈ s'))
      (decide ((6 : Fin 22) ∈ s')) (decide ((7 : Fin 22) ∈ s')) (decide ((9 : Fin 22) ∈ s'))
      (hpair_f 2 5 (by decide) (by decide)) (hpair_f 4 5 (by decide) (by decide))
      (hpair_f 5 6 (by decide) (by decide)) (hpair_f 6 7 (by decide) (by decide))
      (hpair_f 6 9 (by decide) (by decide)) (hpair_f 4 7 (by decide) (by decide)) (by omega)
    have hA_eq4 : (s' ∩ A).card = 4 := by omega
    have hB_le2 : (s' ∩ B).card ≤ 2 := by
      have hkill : ∀ a ∈ s', ∀ b ∈ B, G.Adj a b → b ∉ s' := fun a ha b _ hab hb ↦
        hs'_ind ha hb hab.ne hab
      rcases hcl.2 with hcase | hcase | hcase | hcase
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
        rcases hcase with ⟨⟨h2, h4⟩, h6⟩
        have hsub : s' ∩ B ⊆ s' ∩ {12, 14, 16, 18, 20} := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxs, hxB⟩
          have : x ∈ ({12, 14, 16, 18, 20} : Finset (Fin 22)) ∨
              x ∈ ({11, 13, 15, 17, 19, 21} : Finset (Fin 22)) := by
            have h : ∀ y ∈ B, y ∈ ({12, 14, 16, 18, 20} : Finset (Fin 22)) ∨
                y ∈ ({11, 13, 15, 17, 19, 21} : Finset (Fin 22)) := by decide
            exact h x hxB
          rcases this with h | h
          · exact Finset.mem_inter.mpr ⟨hxs, h⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hxs (hkill 0 h0_in 11 hxB (by decide))
            · exact absurd hxs (hkill 2 h2 13 hxB (by decide))
            · exact absurd hxs (hkill 0 h0_in 15 hxB (by decide))
            · exact absurd hxs (hkill 2 h2 17 hxB (by decide))
            · exact absurd hxs (hkill 4 h4 19 hxB (by decide))
            · exact absurd hxs (hkill 6 h6 21 hxB (by decide))
        exact (Finset.card_le_card hsub).trans (card_inter_c5_le_two hs'_ind
          (by decide) (by decide) (by decide) (by decide) (by decide))
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
        rcases hcase with ⟨⟨h2, h4⟩, h9⟩
        have hsub : s' ∩ B ⊆ s' ∩ {12, 14, 16, 18, 21} := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxs, hxB⟩
          have : x ∈ ({12, 14, 16, 18, 21} : Finset (Fin 22)) ∨
              x ∈ ({11, 13, 15, 17, 19, 20} : Finset (Fin 22)) := by
            have h : ∀ y ∈ B, y ∈ ({12, 14, 16, 18, 21} : Finset (Fin 22)) ∨
                y ∈ ({11, 13, 15, 17, 19, 20} : Finset (Fin 22)) := by decide
            exact h x hxB
          rcases this with h | h
          · exact Finset.mem_inter.mpr ⟨hxs, h⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hxs (hkill 0 h0_in 11 hxB (by decide))
            · exact absurd hxs (hkill 2 h2 13 hxB (by decide))
            · exact absurd hxs (hkill 0 h0_in 15 hxB (by decide))
            · exact absurd hxs (hkill 2 h2 17 hxB (by decide))
            · exact absurd hxs (hkill 4 h4 19 hxB (by decide))
            · exact absurd hxs (hkill 9 h9 20 hxB (by decide))
        exact (Finset.card_le_card hsub).trans (card_inter_c5_le_two hs'_ind
          (by decide) (by decide) (by decide) (by decide) (by decide))
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
        rcases hcase with ⟨⟨h2, h7⟩, h9⟩
        have hsub : s' ∩ B ⊆ s' ∩ {12, 14, 16, 19, 21} := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxs, hxB⟩
          have : x ∈ ({12, 14, 16, 19, 21} : Finset (Fin 22)) ∨
              x ∈ ({11, 13, 15, 17, 18, 20} : Finset (Fin 22)) := by
            have h : ∀ y ∈ B, y ∈ ({12, 14, 16, 19, 21} : Finset (Fin 22)) ∨
                y ∈ ({11, 13, 15, 17, 18, 20} : Finset (Fin 22)) := by decide
            exact h x hxB
          rcases this with h | h
          · exact Finset.mem_inter.mpr ⟨hxs, h⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hxs (hkill 0 h0_in 11 hxB (by decide))
            · exact absurd hxs (hkill 2 h2 13 hxB (by decide))
            · exact absurd hxs (hkill 0 h0_in 15 hxB (by decide))
            · exact absurd hxs (hkill 2 h2 17 hxB (by decide))
            · exact absurd hxs (hkill 7 h7 18 hxB (by decide))
            · exact absurd hxs (hkill 9 h9 20 hxB (by decide))
        exact (Finset.card_le_card hsub).trans (card_inter_c5_le_two hs'_ind
          (by decide) (by decide) (by decide) (by decide) (by decide))
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
        rcases hcase with ⟨⟨h5, h7⟩, h9⟩
        have hsub : s' ∩ B ⊆ s' ∩ {12, 14, 17, 19, 21} := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxs, hxB⟩
          have : x ∈ ({12, 14, 17, 19, 21} : Finset (Fin 22)) ∨
              x ∈ ({11, 13, 15, 16, 18, 20} : Finset (Fin 22)) := by
            have h : ∀ y ∈ B, y ∈ ({12, 14, 17, 19, 21} : Finset (Fin 22)) ∨
                y ∈ ({11, 13, 15, 16, 18, 20} : Finset (Fin 22)) := by decide
            exact h x hxB
          rcases this with h | h
          · exact Finset.mem_inter.mpr ⟨hxs, h⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hxs (hkill 0 h0_in 11 hxB (by decide))
            · exact absurd hxs (hkill 9 h9 13 hxB (by decide))
            · exact absurd hxs (hkill 0 h0_in 15 hxB (by decide))
            · exact absurd hxs (hkill 5 h5 16 hxB (by decide))
            · exact absurd hxs (hkill 7 h7 18 hxB (by decide))
            · exact absurd hxs (hkill 9 h9 20 hxB (by decide))
        exact (Finset.card_le_card hsub).trans (card_inter_c5_le_two hs'_ind
          (by decide) (by decide) (by decide) (by decide) (by decide))
    have hc := hcov s'
    omega
  · by_cases hB4 : 4 ≤ (s ∩ B).card
    · rcases Finset.card_pos.mp (by omega : 0 < (s ∩ B).card) with ⟨v0, hv0⟩
      have hv0s : v0 ∈ s := (Finset.mem_inter.mp hv0).1
      have hv0B : v0 ∈ B := (Finset.mem_inter.mp hv0).2
      have hv0_ge : 11 ≤ v0.val := by
        have h : ∀ x ∈ B, 11 ≤ x.val := by decide
        exact h v0 hv0B
      let k : Fin 11 := ⟨(11 - (v0.val - 11)) % 11, by omega⟩
      let emb : Fin 22 ↪ Fin 22 := ⟨shift22 k, shift22_inj k⟩
      let s' : Finset (Fin 22) := s.map emb
      have hs'_card : s'.card = s.card := Finset.card_map emb
      have hs'_ind : G.IsIndepSet (s' : Set (Fin 22)) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h ↦ hxy (congrArg emb h)
        have hadj' : G.Adj a b := by
          change r37Adj a b = true
          rw [← r37Adj_shift22 k a b]
          exact hadj
        exact hs ha hb hab hadj'
      have h11_in : (11 : Fin 22) ∈ s' := by
        refine Finset.mem_map.mpr ⟨v0, hv0s, ?_⟩
        ext; simp [emb, shift22, k, show ¬ v0.val < 11 by omega]
      have hB_card : 4 ≤ (s' ∩ B).card := by
        have hmap_sub : (s ∩ B).map emb ⊆ s' ∩ B := by
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          rcases Finset.mem_inter.mp hy with ⟨hys, hyB⟩
          refine Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨y, hys, rfl⟩, ?_⟩
          have hpres : ∀ k : Fin 11, ∀ y ∈ B, shift22 k y ∈ B := by decide
          exact hpres k y hyB
        have := Finset.card_le_card hmap_sub
        rw [Finset.card_map] at this
        omega
      -- Since 11 ∈ s', {13, 14, 19, 20} ∩ s' = ∅, leaving {12, 15, 16, 17, 18, 21} in B  {11}
      have h13n : (13 : Fin 22) ∉ s' := fun h ↦ hs'_ind h11_in h (by decide) (by decide)
      have h14n : (14 : Fin 22) ∉ s' := fun h ↦ hs'_ind h11_in h (by decide) (by decide)
      have h19n : (19 : Fin 22) ∉ s' := fun h ↦ hs'_ind h11_in h (by decide) (by decide)
      have h20n : (20 : Fin 22) ∉ s' := fun h ↦ hs'_ind h11_in h (by decide) (by decide)
      have hclassB := hclassB_aux
      have hB_eq : (s' ∩ B).card = 1 +
          (if decide ((12 : Fin 22) ∈ s') then 1 else 0) +
          (if decide ((15 : Fin 22) ∈ s') then 1 else 0) +
          (if decide ((16 : Fin 22) ∈ s') then 1 else 0) +
          (if decide ((17 : Fin 22) ∈ s') then 1 else 0) +
          (if decide ((18 : Fin 22) ∈ s') then 1 else 0) +
          (if decide ((21 : Fin 22) ∈ s') then 1 else 0) := by
        have h1 : (s' ∩ B).card = ∑ x ∈ ({11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} : Finset (Fin 22)),
            if x ∈ s' then 1 else 0 := by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
        rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [h11_in, h13n, h14n, h19n, h20n, ↓reduceIte, decide_eq_true_eq]
        omega
      have hpair_f : ∀ x y : Fin 22, x ≠ y → G.Adj x y →
          ((decide (x ∈ s') && decide (y ∈ s')) = false) := by
        intro x y hne hadj
        by_cases hx : x ∈ s'
        · have hy : y ∉ s' := fun hy ↦ hs'_ind hx hy hne hadj
          simp [hx, hy]
        · simp [hx]
      have hcl := hclassB
        (decide ((12 : Fin 22) ∈ s')) (decide ((15 : Fin 22) ∈ s')) (decide ((16 : Fin 22) ∈ s'))
        (decide ((17 : Fin 22) ∈ s')) (decide ((18 : Fin 22) ∈ s')) (decide ((21 : Fin 22) ∈ s'))
        (hpair_f 12 15 (by decide) (by decide)) (hpair_f 12 21 (by decide) (by decide))
        (hpair_f 15 17 (by decide) (by decide)) (hpair_f 15 18 (by decide) (by decide))
        (hpair_f 16 18 (by decide) (by decide)) (hpair_f 18 21 (by decide) (by decide)) (by omega)
      have hB_eq4 : (s' ∩ B).card = 4 := by omega
      have hA_le2 : (s' ∩ A).card ≤ 2 := by
        have hkill : ∀ b ∈ s', ∀ a ∈ A, G.Adj b a → a ∉ s' := fun b hb a _ hba ha ↦
          hs'_ind hb ha hba.ne hba
        rcases hcl.2 with hcase | hcase | hcase | hcase
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
          rcases hcase with ⟨⟨h12, h16⟩, h17⟩
          have hsub : s' ∩ A ⊆ (s' ∩ {3, 4}) ∪ (s' ∩ {9, 10}) := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxs, hxA⟩
            have : x ∈ ({3, 4} : Finset (Fin 22)) ∨ x ∈ ({9, 10} : Finset (Fin 22)) ∨
                x ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset (Fin 22)) := by
              have h : ∀ y ∈ A, y ∈ ({3, 4} : Finset (Fin 22)) ∨
                  y ∈ ({9, 10} : Finset (Fin 22)) ∨
                  y ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset (Fin 22)) := by decide
              exact h x hxA
            rcases this with h | h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxs, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxs, h⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxs (hkill 11 h11_in 0 hxA (by decide))
              · exact absurd hxs (hkill 12 h12 1 hxA (by decide))
              · exact absurd hxs (hkill 17 h17 2 hxA (by decide))
              · exact absurd hxs (hkill 16 h16 5 hxA (by decide))
              · exact absurd hxs (hkill 17 h17 6 hxA (by decide))
              · exact absurd hxs (hkill 11 h11_in 7 hxA (by decide))
              · exact absurd hxs (hkill 12 h12 8 hxA (by decide))
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 := card_inter_pair_le_one hs'_ind (by decide : G.Adj 3 4)
          have h3 := card_inter_pair_le_one hs'_ind (by decide : G.Adj 9 10)
          omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
          rcases hcase with ⟨⟨h12, h17⟩, h18⟩
          have hsub : s' ∩ A ⊆ (s' ∩ {4, 5}) ∪ (s' ∩ {9, 10}) := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxs, hxA⟩
            have : x ∈ ({4, 5} : Finset (Fin 22)) ∨ x ∈ ({9, 10} : Finset (Fin 22)) ∨
                x ∈ ({0, 1, 2, 3, 6, 7, 8} : Finset (Fin 22)) := by
              have h : ∀ y ∈ A, y ∈ ({4, 5} : Finset (Fin 22)) ∨
                  y ∈ ({9, 10} : Finset (Fin 22)) ∨
                  y ∈ ({0, 1, 2, 3, 6, 7, 8} : Finset (Fin 22)) := by decide
              exact h x hxA
            rcases this with h | h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxs, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxs, h⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxs (hkill 11 h11_in 0 hxA (by decide))
              · exact absurd hxs (hkill 12 h12 1 hxA (by decide))
              · exact absurd hxs (hkill 17 h17 2 hxA (by decide))
              · exact absurd hxs (hkill 18 h18 3 hxA (by decide))
              · exact absurd hxs (hkill 17 h17 6 hxA (by decide))
              · exact absurd hxs (hkill 11 h11_in 7 hxA (by decide))
              · exact absurd hxs (hkill 12 h12 8 hxA (by decide))
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 := card_inter_pair_le_one hs'_ind (by decide : G.Adj 4 5)
          have h3 := card_inter_pair_le_one hs'_ind (by decide : G.Adj 9 10)
          omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
          rcases hcase with ⟨⟨h15, h16⟩, h21⟩
          have hsub : s' ∩ A ⊆ (s' ∩ {2, 3}) ∪ (s' ∩ {8, 9}) := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxs, hxA⟩
            have : x ∈ ({2, 3} : Finset (Fin 22)) ∨ x ∈ ({8, 9} : Finset (Fin 22)) ∨
                x ∈ ({0, 1, 4, 5, 6, 7, 10} : Finset (Fin 22)) := by
              have h : ∀ y ∈ A, y ∈ ({2, 3} : Finset (Fin 22)) ∨
                  y ∈ ({8, 9} : Finset (Fin 22)) ∨
                  y ∈ ({0, 1, 4, 5, 6, 7, 10} : Finset (Fin 22)) := by decide
              exact h x hxA
            rcases this with h | h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxs, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxs, h⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxs (hkill 11 h11_in 0 hxA (by decide))
              · exact absurd hxs (hkill 16 h16 1 hxA (by decide))
              · exact absurd hxs (hkill 15 h15 4 hxA (by decide))
              · exact absurd hxs (hkill 16 h16 5 hxA (by decide))
              · exact absurd hxs (hkill 21 h21 6 hxA (by decide))
              · exact absurd hxs (hkill 11 h11_in 7 hxA (by decide))
              · exact absurd hxs (hkill 21 h21 10 hxA (by decide))
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 := card_inter_pair_le_one hs'_ind (by decide : G.Adj 2 3)
          have h3 := card_inter_pair_le_one hs'_ind (by decide : G.Adj 8 9)
          omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
          rcases hcase with ⟨⟨h16, h17⟩, h21⟩
          have hsub : s' ∩ A ⊆ (s' ∩ {3, 4}) ∪ (s' ∩ {8, 9}) := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxs, hxA⟩
            have : x ∈ ({3, 4} : Finset (Fin 22)) ∨ x ∈ ({8, 9} : Finset (Fin 22)) ∨
                x ∈ ({0, 1, 2, 5, 6, 7, 10} : Finset (Fin 22)) := by
              have h : ∀ y ∈ A, y ∈ ({3, 4} : Finset (Fin 22)) ∨
                  y ∈ ({8, 9} : Finset (Fin 22)) ∨
                  y ∈ ({0, 1, 2, 5, 6, 7, 10} : Finset (Fin 22)) := by decide
              exact h x hxA
            rcases this with h | h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxs, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxs, h⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxs (hkill 11 h11_in 0 hxA (by decide))
              · exact absurd hxs (hkill 16 h16 1 hxA (by decide))
              · exact absurd hxs (hkill 17 h17 2 hxA (by decide))
              · exact absurd hxs (hkill 16 h16 5 hxA (by decide))
              · exact absurd hxs (hkill 17 h17 6 hxA (by decide))
              · exact absurd hxs (hkill 11 h11_in 7 hxA (by decide))
              · exact absurd hxs (hkill 21 h21 10 hxA (by decide))
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 := card_inter_pair_le_one hs'_ind (by decide : G.Adj 3 4)
          have h3 := card_inter_pair_le_one hs'_ind (by decide : G.Adj 8 9)
          omega
      have hc := hcov s'
      omega
    · have hc := hcov s
      omega

/-- **Unconditional formal theorem for Erdős Problem #151 up to `n ≤ 22`**
(zero custom axioms, zero Ramsey hypotheses, zero `native_decide`):
every simple graph `G` on `n ≤ 22` vertices satisfies `τ(G) ≤ n - H(n)`. -/
theorem erdos_151_le_22 :
    ∀ n ≤ 22, ∀ G : SimpleGraph (Fin n), cliqueTransversalNumber G ≤ n - H n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn G
    by_cases h17 : n ≤ 17
    · exact erdos_151_le_17 n h17 G
    by_cases h18 : n = 18
    · subst h18
      have hH18 : H 18 = 6 :=
        le_antisymm ((H_mono (by omega : 18 ≤ 22)).trans H_twentyTwo_le_six) six_le_H_eighteen
      exact erdos_151_of_step_gap (fun m hm ↦ ih m hm (by omega)) (by omega : 14 < 18)
        (by have := five_le_H_fourteen; omega) (by omega) G
    · have h1 : H (n - 1) = 6 :=
        le_antisymm ((H_mono (by omega : n - 1 ≤ 22)).trans H_twentyTwo_le_six)
          (six_le_H_eighteen.trans (H_mono (by omega : 18 ≤ n - 1)))
      have h2 : H n = 6 :=
        le_antisymm ((H_mono hn).trans H_twentyTwo_le_six)
          (six_le_H_eighteen.trans (H_mono (by omega : 18 ≤ n)))
      exact erdos_151_of_H_eq_pred (by omega) (by omega)
        (fun G' ↦ ih (n - 1) (by omega) (by omega) G') G

end Ramsey36And37


/-! ### Independent-Set Deletion Reduction & Conditional `n = 40` Case (`R(3, 10) ≥ 41`) -/

section OpenFrontierReductions

/-- **General Independent-Set Deletion Reduction for Erdős #151:**
Suppose Erdős #151 holds for all orders `m < n`, `A` is a nonempty independent set of `G`,
and for each `v ∈ A`, `D v ⊆ N(v)` hits every maximal clique of `G` (size `≥ 2`) containing `v`.
If the remaining set `R = V \ (A ∪ ⋃_{v ∈ A} D v)` has size `≥ r` with `H n ≤ H r + |A|`,
then `τ(G) ≤ n - H(n)`.

For `|A| = 2` (non-adjacent pair `u, v`) at `n = 41` (`r = 36` single-vertex, `r = 28` two-vertex),
this eliminates every hypothetical counterexample with `|D u ∪ D v| ≤ 11`, forcing every
vertex with `|D v| = 5` (including every vertex with `β(G[P_v]) = 4`) to lie in a clique. -/
theorem erdos_151_of_indep_deletion {n r : ℕ}
    (ih : ∀ m < n, ∀ G' : SimpleGraph (Fin m), cliqueTransversalNumber G' ≤ m - H m)
    (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (hAne : A.Nonempty) (hAind : G.IsIndepSet (A : Set (Fin n)))
    (D : Fin n → Finset (Fin n))
    (hD_adj : ∀ v ∈ A, ∀ x ∈ D v, G.Adj v x)
    (hD_hit : ∀ v ∈ A, ∀ c : Finset (Fin n),
      IsMaximalClique G c → 2 ≤ c.card → v ∈ c → ∃ x ∈ D v, x ∈ c)
    (hR_card : r ≤ (Finset.univ \ (A ∪ A.biUnion D)).card)
    (hHr : H n ≤ H r + A.card) :
    cliqueTransversalNumber G ≤ n - H n := by
  classical
  let R : Finset (Fin n) := Finset.univ \ (A ∪ A.biUnion D)
  have hR_lt : R.card < n := by
    rcases hAne with ⟨v0, hv0⟩
    have hv0_not : v0 ∉ R := by
      simp [R, hv0]
    have hss : R ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ R, fun h ↦ hv0_not (h ▸ Finset.mem_univ v0)⟩
    have := Finset.card_lt_card hss
    simpa using this
  let GR : SimpleGraph (Fin R.card) := inducedFinGraph G R
  have hGR : cliqueTransversalNumber GR ≤ R.card - H R.card := ih R.card hR_lt GR
  rcases (erdos_151_complement_iff R.card GR).mp hGR with ⟨S0, hS0_card, hS0_avoid⟩
  let embR : Fin R.card ↪ Fin n :=
    ⟨fun i ↦ ((R.equivFin.symm i) : Fin n),
      fun i j hij ↦ R.equivFin.symm.injective (Subtype.ext hij)⟩
  let S' : Finset (Fin n) := S0.map embR
  have hS'_sub_R : S' ⊆ R := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (R.equivFin.symm i).property
  have hdisj : Disjoint A S' := by
    rw [Finset.disjoint_left]
    intro x hxA hxS'
    have hxR : x ∈ R := hS'_sub_R hxS'
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left _ hxA)
  refine (erdos_151_complement_iff n G).mpr ⟨A ∪ S', ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    have hHm : H r ≤ H R.card := H_mono hR_card
    omega
  · intro c hc hc2 hc_sub
    by_cases hhitA : ∃ v ∈ A, v ∈ c
    · rcases hhitA with ⟨v, hvA, hvc⟩
      rcases hD_hit v hvA c hc hc2 hvc with ⟨x, hxDv, hxc⟩
      have hx_in_union : x ∈ A ∪ S' := hc_sub hxc
      rcases Finset.mem_union.mp hx_in_union with hxA | hxS'
      · have hvx : G.Adj v x := hD_adj v hvA x hxDv
        exact hAind hvA hxA hvx.ne hvx
      · have hxR : x ∈ R := hS'_sub_R hxS'
        exact (Finset.mem_sdiff.mp hxR).2
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvA, hxDv⟩))
    · push Not at hhitA
      have hc_sub_S' : c ⊆ S' := by
        intro x hxc
        rcases Finset.mem_union.mp (hc_sub hxc) with hxA | hxS'
        · exact absurd hxc (hhitA x hxA)
        · exact hxS'
      let c0 : Finset (Fin R.card) := S0.filter (fun i ↦ embR i ∈ c)
      have hc0_map : c0.map embR = c := by
        ext x
        simp only [c0, Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨_, hix⟩, rfl⟩; exact hix
        · intro hxc
          rcases Finset.mem_map.mp (hc_sub_S' hxc) with ⟨i, hiS0, rfl⟩
          exact ⟨i, ⟨hiS0, hxc⟩, rfl⟩
      have hc0_card : c0.card = c.card := by
        simpa [hc0_map] using (Finset.card_map embR (s := c0)).symm
      have hc0_max : IsMaximalClique GR c0 := by
        refine ⟨?_, ?_⟩
        · intro i hi j hj hij
          have hi' : embR i ∈ c := (Finset.mem_filter.mp hi).2
          have hj' : embR j ∈ c := (Finset.mem_filter.mp hj).2
          exact hc.1 hi' hj' (fun h ↦ hij (embR.injective h))
        · intro d hd hc0d
          have hd_clique : G.IsClique ((d.map embR : Finset (Fin n)) : Set (Fin n)) := by
            intro x hx y hy hxy
            rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
            rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
            exact hd hi hj (fun h ↦ hxy (congrArg embR h))
          have hc_sub_d : c ⊆ d.map embR := by
            rw [← hc0_map]
            exact Finset.map_subset_map.mpr hc0d
          have heq : d.map embR = c := hc.2 (d.map embR) hd_clique hc_sub_d
          have hcard : d.card = c0.card := by
            rw [← Finset.card_map embR (s := d), heq, hc0_card]
          exact (Finset.eq_of_subset_of_card_le hc0d (by omega)).symm
      exact hS0_avoid c0 hc0_max (by omega) (Finset.filter_subset _ S0)

/-- Conditional closure of `n = 40` under `KnownRamsey3BoundsUpTo39` plus `H 40 ≤ 9`
(i.e. `R(3, 10) = 41`). Note: if `R(3, 10) = 40` (`H 40 = 10`), `n = 40` remains open. -/
theorem erdos_151_le_40_of_ramsey_bounds_and_H40_le_9
    (hR : KnownRamsey3BoundsUpTo39) (h40 : H 40 ≤ 9) :
    ∀ n ≤ 40, ∀ G : SimpleGraph (Fin n), cliqueTransversalNumber G ≤ n - H n := by
  intro n hn G
  by_cases h39 : n ≤ 39
  · exact erdos_151_le_39_of_ramsey_bounds hR n h39 G
  · have hn40 : n = 40 := by omega
    subst hn40
    have hH39 : H 39 = 9 :=
      le_antisymm hR.h_R3_10_lb (hR.h_R3_9.trans (H_mono (by omega : 36 ≤ 39)))
    have hH40 : H 40 = 9 :=
      le_antisymm h40 (hR.h_R3_9.trans (H_mono (by omega : 36 ≤ 40)))
    exact erdos_151_of_H_eq_pred (by omega) (show H (40 - 1) = H 40 from hH39.trans hH40.symm)
      (fun G' ↦ erdos_151_le_39_of_ramsey_bounds hR 39 (by omega) G') G

end OpenFrontierReductions


/-! ### Linear Maximal-Clique Case (Arbitrary Clique Sizes, Unique Maximal Clique per Edge) -/

section LinearMaximalCliques

/-- Every clique `t` of a finite simple graph `G` on `Fin n` is contained in some maximal clique
of `G`. -/
private lemma exists_maximalClique_superset {n : ℕ} (G : SimpleGraph (Fin n))
    {t : Finset (Fin n)} (ht : G.IsClique (t : Set (Fin n))) :
    ∃ c : Finset (Fin n), IsMaximalClique G c ∧ t ⊆ c := by
  classical
  let S : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun c : Finset (Fin n) ↦ G.IsClique (c : Set (Fin n)) ∧ t ⊆ c)
  have hSne : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, Finset.Subset.refl t⟩⟩
  rcases Finset.exists_max_image S Finset.card hSne with ⟨c, hcS, hcmax⟩
  rcases (Finset.mem_filter.mp hcS).2 with ⟨hc_clq, htc⟩
  refine ⟨c, ⟨hc_clq, ?_⟩, htc⟩
  intro d hd hcd
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd, htc.trans hcd⟩
  have hle : d.card ≤ c.card := hcmax d hdS
  exact (Finset.eq_of_subset_of_card_le hcd hle).symm

/-- **Linear Maximal-Clique Theorem for Erdős Problem #151:**
If any two distinct nontrivial maximal cliques of `G` intersect in at most `1` vertex
(equivalently, every edge of `G` belongs to a unique maximal clique — covering block graphs
and all edge-disjoint unions of cliques of arbitrary size `K_m`), then
`cliqueTransversalNumber G ≤ n - H n`.

Proof: pick one representative edge `e_c` from each nontrivial maximal clique `c`; the spanning
subgraph `F` of chosen edges hits every nontrivial maximal clique and is triangle-free, because
any triangle `{x, y, z}` in `F` lies in some maximal clique `M` of `G`, and linearity forces all
three edges `xy, yz, xz` to have been chosen from the *same* clique `M`, contradicting uniqueness
of `e_M`. -/
theorem erdos_151_of_linear_maximal_cliques (n : ℕ) (G : SimpleGraph (Fin n))
    (hlin : ∀ c₁ c₂ : Finset (Fin n),
      IsMaximalClique G c₁ → 2 ≤ c₁.card →
      IsMaximalClique G c₂ → 2 ≤ c₂.card →
      c₁ ≠ c₂ → (c₁ ∩ c₂).card ≤ 1) :
    cliqueTransversalNumber G ≤ n - H n := by
  classical
  -- For each nontrivial maximal clique c, pick a canonical unordered pair (rep c) ⊆ c
  have hpick : ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card →
      ∃ p : Fin n × Fin n, p.1 ∈ c ∧ p.2 ∈ c ∧ p.1 ≠ p.2 := by
    intro c _ hc2
    rcases Finset.one_lt_card.mp (by omega : 1 < c.card) with ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), ha, hb, hab⟩
  let rep : Finset (Fin n) → Option (Fin n × Fin n) := fun c ↦
    if h : IsMaximalClique G c ∧ 2 ≤ c.card then
      some (Classical.choose (hpick c h.1 h.2))
    else
      none
  let F : SimpleGraph (Fin n) := {
    Adj := fun u v ↦ ∃ c : Finset (Fin n), ∃ p : Fin n × Fin n,
      rep c = some p ∧ ((u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1))
    symm := ⟨fun u v ⟨c, p, hrep, h⟩ ↦ ⟨c, p, hrep, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩]⟩⟩
    loopless := ⟨fun u ⟨c, p, hrep, h⟩ ↦ by
      simp only [rep] at hrep
      split_ifs at hrep with hc
      have hp : p = Classical.choose (hpick c hc.1 hc.2) := Option.some.inj hrep.symm
      have hne : p.1 ≠ p.2 := hp ▸ (Classical.choose_spec (hpick c hc.1 hc.2)).2.2
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.symm.trans h2)
      · exact hne (h2.symm.trans h1)⟩
  }
  have hF_le : F ≤ G := by
    intro u v ⟨c, p, hrep, huv⟩
    simp only [rep] at hrep
    split_ifs at hrep with hc
    have hp : p = Classical.choose (hpick c hc.1 hc.2) := Option.some.inj hrep.symm
    have hspec := Classical.choose_spec (hpick c hc.1 hc.2)
    rw [← hp] at hspec
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc.1.1 hspec.1 hspec.2.1 hspec.2.2
    · exact hc.1.1 hspec.2.1 hspec.1 hspec.2.2.symm
  have hF_hit : ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card →
      ∃ u ∈ c, ∃ v ∈ c, F.Adj u v := by
    intro c hc hc2
    let p := Classical.choose (hpick c hc hc2)
    have hspec := Classical.choose_spec (hpick c hc hc2)
    refine ⟨p.1, hspec.1, p.2, hspec.2.1, c, p, ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp [rep, hc, hc2, p]
  have hF_tf : F.CliqueFree 3 := by
    intro t ht
    rcases Finset.card_eq_three.mp ht.card_eq with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have hFxy : F.Adj x y := ht.isClique (by simp) (by simp) hxy
    have hFxz : F.Adj x z := ht.isClique (by simp) (by simp) hxz
    have hFyz : F.Adj y z := ht.isClique (by simp) (by simp) hyz
    have htG : G.IsClique (({x, y, z} : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      exact hF_le (ht.isClique ha hb hab)
    rcases exists_maximalClique_superset G htG with ⟨M, hM, hsubM⟩
    have hM2 : 2 ≤ M.card := by
      have h3 : ({x, y, z} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
      have := Finset.card_le_card hsubM
      omega
    have hunique : ∀ {a b : Fin n}, a ∈ M → b ∈ M → a ≠ b → F.Adj a b →
        ∃ p : Fin n × Fin n, rep M = some p ∧ ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by
      intro a b haM hbM hab ⟨c, p, hrep, hpab⟩
      have hc_cond : IsMaximalClique G c ∧ 2 ≤ c.card := by
        simp only [rep] at hrep
        split_ifs at hrep with hc
        exact hc
      have hspec : p.1 ∈ c ∧ p.2 ∈ c ∧ p.1 ≠ p.2 := by
        simp only [rep, hc_cond, and_self, ↓reduceDIte] at hrep
        have hp : p = Classical.choose (hpick c hc_cond.1 hc_cond.2) := Option.some.inj hrep.symm
        simpa [hp] using Classical.choose_spec (hpick c hc_cond.1 hc_cond.2)
      have ha_c : a ∈ c := by rcases hpab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hspec.1; exact hspec.2.1]
      have hb_c : b ∈ c := by rcases hpab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hspec.2.1; exact hspec.1]
      have hcM : c = M := by
        by_contra hne
        have h2 : 2 ≤ (c ∩ M).card := by
          have hsub : ({a, b} : Finset (Fin n)) ⊆ c ∩ M := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨ha_c, haM⟩
            · exact Finset.mem_inter.mpr ⟨hb_c, hbM⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hab] at this
          exact this
        have hle1 := hlin c M hc_cond.1 hc_cond.2 hM hM2 hne
        omega
      subst hcM
      exact ⟨p, hrep, hpab⟩
    have hxM : x ∈ M := hsubM (by simp)
    have hyM : y ∈ M := hsubM (by simp)
    have hzM : z ∈ M := hsubM (by simp)
    rcases hunique hxM hyM hxy hFxy with ⟨p1, hp1, h1⟩
    rcases hunique hxM hzM hxz hFxz with ⟨p2, hp2, h2⟩
    rcases hunique hyM hzM hyz hFyz with ⟨p3, hp3, h3⟩
    have hp12 : p1 = p2 := Option.some.inj (hp1.symm.trans hp2)
    have hp13 : p1 = p3 := Option.some.inj (hp1.symm.trans hp3)
    subst hp12; subst hp13
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact hyz (h1b.trans h2b.symm)
    · exact hxz (h1a.trans h2b.symm)
    · exact hxz (h1a.trans h2b.symm)
    · exact hyz (h1b.trans h2b.symm)
  exact erdos_151_of_triangleFree_hitting_subgraph G F hF_tf hF_hit

end LinearMaximalCliques


/-! ### Fase A: `TriangleTwoColorableLe3`, Exact Clique-Core Dichotomy for `n = 40, 41`,
and Formal Elimination of `|S| ∈ {0, 1, 6}` at `n = 41` and `|S| ∈ {0, 1, 7}` at `n = 40` -/

section FaseAN41

/-- Explicit hypothesis (NOT an axiom) stating Theorem 1 of the `≤ 3` triangles-per-edge
result (Zenodo 24752395): every finite simple graph in which every edge lies in at most `3`
triangles admits a red–blue edge-2-coloring with no monochromatic triangle. -/
def TriangleTwoColorableLe3 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
    (∀ u v : Fin m, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 3) →
    ∃ F : SimpleGraph (Fin m), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ a b c : Fin m, G.Adj a b → G.Adj a c → G.Adj b c →
        F.Adj a b ∨ F.Adj a c ∨ F.Adj b c

/-- Conditional corollary of `TriangleTwoColorableLe3`: if every edge of `G` lies in at most `3`
triangles, then `τ(G) ≤ n - H(n)`. -/
theorem erdos_151_of_edge_in_at_most_three_triangles (h3 : TriangleTwoColorableLe3)
    (n : ℕ) (G : SimpleGraph (Fin n))
    (hdeg3 : ∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 3) :
    cliqueTransversalNumber G ≤ n - H n := by
  classical
  rcases h3 n G hdeg3 with ⟨F, hFle, hFtf, hFhit⟩
  let F' : SimpleGraph (Fin n) := {
    Adj := fun u v ↦ F.Adj u v ∨ (G.Adj u v ∧ (commonNeighborsFinset G u v).card = 0)
    symm := ⟨fun u v h ↦ by
      rcases h with h | ⟨huv, h0⟩
      · exact Or.inl h.symm
      · refine Or.inr ⟨huv.symm, ?_⟩
        have heq : commonNeighborsFinset G v u = commonNeighborsFinset G u v := by
          ext w; simp [mem_commonNeighborsFinset, and_comm]
        rw [heq, h0]⟩
    loopless := ⟨fun u h ↦ by
      rcases h with h | ⟨h, _⟩
      · exact F.loopless.irrefl u h
      · exact G.loopless.irrefl u h⟩
  }
  have hF'_le : F' ≤ G := fun u v h ↦ by
    rcases h with h | ⟨h, _⟩
    · exact hFle h
    · exact h
  have hF'_tf : F'.CliqueFree 3 := by
    intro t ht
    rcases Finset.card_eq_three.mp ht.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 := ht.isClique (by simp) (by simp) hab
    have h2 := ht.isClique (by simp) (by simp) hac
    have h3' := ht.isClique (by simp) (by simp) hbc
    have hGab : G.Adj a b := hF'_le h1
    have hGac : G.Adj a c := hF'_le h2
    have hGbc : G.Adj b c := hF'_le h3'
    have hFab : F.Adj a b := by
      rcases h1 with h | ⟨_, h0⟩
      · exact h
      · exfalso
        have := Finset.card_pos.mpr ⟨c, (mem_commonNeighborsFinset G).mpr ⟨hGac, hGbc⟩⟩
        omega
    have hFac : F.Adj a c := by
      rcases h2 with h | ⟨_, h0⟩
      · exact h
      · exfalso
        have := Finset.card_pos.mpr ⟨b, (mem_commonNeighborsFinset G).mpr ⟨hGab, hGbc.symm⟩⟩
        omega
    have hFbc : F.Adj b c := by
      rcases h3' with h | ⟨_, h0⟩
      · exact h
      · exfalso
        have := Finset.card_pos.mpr ⟨a, (mem_commonNeighborsFinset G).mpr ⟨hGab.symm, hGac.symm⟩⟩
        omega
    apply hFtf {a, b, c}
    refine ⟨?_, ht.card_eq⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hFab
    · exact hFac
    · exact hFab.symm
    · exact absurd rfl hxy
    · exact hFbc
    · exact hFac.symm
    · exact hFbc.symm
    · exact absurd rfl hxy
  have hF'_hit : ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card →
      ∃ u ∈ c, ∃ v ∈ c, F'.Adj u v := by
    intro c hc hc2
    by_cases hc3 : 3 ≤ c.card
    · rcases Finset.exists_subset_card_eq hc3 with ⟨t, ht_sub, ht_card⟩
      rcases Finset.card_eq_three.mp ht_card with ⟨a, b, d, hab, had, hbd, rfl⟩
      have ha : a ∈ c := ht_sub (by simp)
      have hb : b ∈ c := ht_sub (by simp)
      have hd : d ∈ c := ht_sub (by simp)
      rcases hFhit a b d (hc.1 ha hb hab) (hc.1 ha hd had) (hc.1 hb hd hbd) with h | h | h
      · exact ⟨a, ha, b, hb, Or.inl h⟩
      · exact ⟨a, ha, d, hd, Or.inl h⟩
      · exact ⟨b, hb, d, hd, Or.inl h⟩
    · have hc_eq2 : c.card = 2 := by omega
      rcases Finset.card_eq_two.mp hc_eq2 with ⟨a, b, hab, rfl⟩
      have hGab : G.Adj a b := hc.1 (by simp) (by simp) hab
      have h0 : (commonNeighborsFinset G a b).card = 0 := by
        by_contra hne
        rcases Finset.card_pos.mp (by omega : 0 < (commonNeighborsFinset G a b).card) with ⟨w, hw⟩
        rcases (mem_commonNeighborsFinset G).mp hw with ⟨haw, hbw⟩
        have hclq : G.IsClique (({w, a, b} : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact haw.symm
          · exact hbw.symm
          · exact haw
          · exact absurd rfl hxy
          · exact hGab
          · exact hbw
          · exact hGab.symm
          · exact absurd rfl hxy
        have heq := hc.2 {w, a, b} hclq (by intro x hx; simp at hx ⊢; tauto)
        have : w ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self w {a, b}
        simp [haw.ne.symm, hbw.ne.symm] at this
      exact ⟨a, by simp, b, by simp, Or.inr ⟨hGab, h0⟩⟩
  exact erdos_151_of_triangleFree_hitting_subgraph G F' hF'_tf hF'_hit

/-- Sharper independent-set deletion: only requires Erdős #151 at the *single* order `r`
(by taking an `r`-element subset `R' ⊆ V \ (A ∪ ⋃_{v ∈ A} D v)`). -/
private lemma erdos_151_of_indep_deletion_at {n r : ℕ}
    (ihr : ∀ G' : SimpleGraph (Fin r), cliqueTransversalNumber G' ≤ r - H r)
    (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (hAind : G.IsIndepSet (A : Set (Fin n)))
    (D : Fin n → Finset (Fin n))
    (hD_adj : ∀ v ∈ A, ∀ x ∈ D v, G.Adj v x)
    (hD_hit : ∀ v ∈ A, ∀ c : Finset (Fin n),
      IsMaximalClique G c → 2 ≤ c.card → v ∈ c → ∃ x ∈ D v, x ∈ c)
    (hR_card : r ≤ (Finset.univ \ (A ∪ A.biUnion D)).card)
    (hHr : H n ≤ H r + A.card) :
    cliqueTransversalNumber G ≤ n - H n := by
  classical
  let R : Finset (Fin n) := Finset.univ \ (A ∪ A.biUnion D)
  rcases Finset.exists_subset_card_eq hR_card with ⟨R', hR'_sub, hR'_card⟩
  let GR' : SimpleGraph (Fin R'.card) := inducedFinGraph G R'
  have hGR' : cliqueTransversalNumber GR' ≤ R'.card - H R'.card := by
    have haux : ∀ (m : ℕ) (hm : m = r) (G' : SimpleGraph (Fin m)),
        cliqueTransversalNumber G' ≤ m - H m := by
      rintro _ rfl G'; exact ihr G'
    exact haux R'.card hR'_card GR'
  rcases (erdos_151_complement_iff R'.card GR').mp hGR' with ⟨S0, hS0_card, hS0_avoid⟩
  let embR : Fin R'.card ↪ Fin n :=
    ⟨fun i ↦ ((R'.equivFin.symm i) : Fin n),
      fun i j hij ↦ R'.equivFin.symm.injective (Subtype.ext hij)⟩
  let S' : Finset (Fin n) := S0.map embR
  have hS'_sub_R : S' ⊆ R := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact hR'_sub (R'.equivFin.symm i).property
  have hdisj : Disjoint A S' := by
    rw [Finset.disjoint_left]
    intro x hxA hxS'
    exact (Finset.mem_sdiff.mp (hS'_sub_R hxS')).2 (Finset.mem_union_left _ hxA)
  refine (erdos_151_complement_iff n G).mpr ⟨A ∪ S', ?_, ?_⟩
  · have hHR' : H R'.card = H r := congrArg H hR'_card
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    omega
  · intro c hc hc2 hc_sub
    by_cases hhitA : ∃ v ∈ A, v ∈ c
    · rcases hhitA with ⟨v, hvA, hvc⟩
      rcases hD_hit v hvA c hc hc2 hvc with ⟨x, hxDv, hxc⟩
      rcases Finset.mem_union.mp (hc_sub hxc) with hxA | hxS'
      · have hvx : G.Adj v x := hD_adj v hvA x hxDv
        exact hAind hvA hxA hvx.ne hvx
      · exact (Finset.mem_sdiff.mp (hS'_sub_R hxS')).2
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvA, hxDv⟩))
    · push Not at hhitA
      have hc_sub_S' : c ⊆ S' := by
        intro x hxc
        rcases Finset.mem_union.mp (hc_sub hxc) with hxA | hxS'
        · exact absurd hxc (hhitA x hxA)
        · exact hxS'
      let c0 : Finset (Fin R'.card) := S0.filter (fun i ↦ embR i ∈ c)
      have hc0_map : c0.map embR = c := by
        ext x
        simp only [c0, Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨_, hix⟩, rfl⟩; exact hix
        · intro hxc
          rcases Finset.mem_map.mp (hc_sub_S' hxc) with ⟨i, hiS0, rfl⟩
          exact ⟨i, ⟨hiS0, hxc⟩, rfl⟩
      have hc0_card : c0.card = c.card := by
        simpa [hc0_map] using (Finset.card_map embR (s := c0)).symm
      have hc0_max : IsMaximalClique GR' c0 := by
        refine ⟨?_, ?_⟩
        · intro i hi j hj hij
          exact hc.1 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            (fun h ↦ hij (embR.injective h))
        · intro d hd hc0d
          have hd_clique : G.IsClique ((d.map embR : Finset (Fin n)) : Set (Fin n)) := by
            intro x hx y hy hxy
            rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
            rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
            exact hd hi hj (fun h ↦ hxy (congrArg embR h))
          have hc_sub_d : c ⊆ d.map embR := by
            rw [← hc0_map]; exact Finset.map_subset_map.mpr hc0d
          have heq : d.map embR = c := hc.2 (d.map embR) hd_clique hc_sub_d
          have hcard : d.card = c0.card := by
            rw [← Finset.card_map embR (s := d), heq, hc0_card]
          exact (Finset.eq_of_subset_of_card_le hc0d (by omega)).symm
      exact hS0_avoid c0 hc0_max (by omega) (Finset.filter_subset _ S0)

/-- Helper: for any vertex `v` in `G`, there exists a deletion set `D ⊆ N(v)` hitting every
nontrivial maximal clique of `G` containing `v`, such that for every neighbor `u` of `v`,
`|D| + |N(v) ∩ N(u)| ≤ deg(v)`. -/
private lemma exists_vertex_deletion_set {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    ∃ D : Finset (Fin n),
      (∀ x ∈ D, G.Adj v x) ∧
      (∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card → v ∈ c → ∃ x ∈ D, x ∈ c) ∧
      (∀ u : Fin n, G.Adj v u → D.card + (commonNeighborsFinset G v u).card ≤
        (Finset.univ.filter (G.Adj v)).card) := by
  classical
  let Nv : Finset (Fin n) := Finset.univ.filter (G.Adj v)
  let Pv : Finset (Fin n) := Nv.filter (fun x ↦ ∃ y ∈ Nv, G.Adj x y)
  let Iv : Finset (Fin n) := Nv \ Pv
  let GP : SimpleGraph (Fin Pv.card) := inducedFinGraph G Pv
  rcases exists_min_cliqueTransversal GP with ⟨tp, htp, htp_card⟩
  let embP : Fin Pv.card ↪ Fin n :=
    ⟨fun i ↦ ((Pv.equivFin.symm i) : Fin n),
      fun i j hij ↦ Pv.equivFin.symm.injective (Subtype.ext hij)⟩
  let Tp : Finset (Fin n) := tp.map embP
  have hTp_sub : Tp ⊆ Pv := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact (Pv.equivFin.symm i).property
  have hTp_card : Tp.card = cliqueTransversalNumber GP := by rw [Finset.card_map, htp_card]
  let D : Finset (Fin n) := Iv ∪ Tp
  have hD_sub_Nv : D ⊆ Nv :=
    Finset.union_subset Finset.sdiff_subset (hTp_sub.trans (Finset.filter_subset _ Nv))
  have hIv_Tp_disj : Disjoint Iv Tp :=
    Finset.disjoint_left.mpr (fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 (hTp_sub hx2))
  have hD_card : D.card = Iv.card + cliqueTransversalNumber GP := by
    rw [Finset.card_union_of_disjoint hIv_Tp_disj, hTp_card]
  have hIv_Pv_card : Iv.card + Pv.card = Nv.card := by
    have hdisj : Disjoint Iv Pv :=
      Finset.disjoint_left.mpr (fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 hx2)
    have hunion : Iv ∪ Pv = Nv := Finset.sdiff_union_of_subset (Finset.filter_subset _ Nv)
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨D, fun x hx ↦ (Finset.mem_filter.mp (hD_sub_Nv hx)).2, ?_, ?_⟩
  · intro c hc hc2 hvc
    let c' : Finset (Fin n) := c.erase v
    have hc'_sub_Nv : c' ⊆ Nv := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxv, hxc⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc.1 hvc hxc hxv.symm⟩
    have hc'_card : 1 ≤ c'.card := by
      rw [Finset.card_erase_of_mem hvc]; omega
    by_cases h1 : c'.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨w, hw⟩
      have hwc' : w ∈ c' := by rw [hw]; exact Finset.mem_singleton_self w
      have hwNv : w ∈ Nv := hc'_sub_Nv hwc'
      have hwc : w ∈ c := (Finset.mem_erase.mp hwc').2
      have hw_not_Pv : w ∉ Pv := by
        intro hwPv
        rcases (Finset.mem_filter.mp hwPv).2 with ⟨y, hyNv, hwy⟩
        have hvy : G.Adj v y := (Finset.mem_filter.mp hyNv).2
        have hclq : G.IsClique ((insert y c : Finset (Fin n)) : Set (Fin n)) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · by_cases hbv : b = v
            · subst hbv; exact hvy.symm
            · have hb' : b ∈ c' := Finset.mem_erase.mpr ⟨hbv, hb⟩
              rw [hw, Finset.mem_singleton] at hb'; subst hb'; exact hwy.symm
          · by_cases hav : a = v
            · subst hav; exact hvy
            · have ha' : a ∈ c' := Finset.mem_erase.mpr ⟨hav, ha⟩
              rw [hw, Finset.mem_singleton] at ha'; subst ha'; exact hwy
          · exact hc.1 ha hb hab
        have heq := hc.2 (insert y c) hclq (Finset.subset_insert y c)
        have hyc : y ∈ c := heq ▸ Finset.mem_insert_self y c
        have hyc' : y ∈ c' := Finset.mem_erase.mpr ⟨hvy.ne.symm, hyc⟩
        rw [hw, Finset.mem_singleton] at hyc'
        exact hwy.ne hyc'.symm
      exact ⟨w, Finset.mem_union_left Tp (Finset.mem_sdiff.mpr ⟨hwNv, hw_not_Pv⟩), hwc⟩
    · have hc'_ge2 : 2 ≤ c'.card := by omega
      have hc'_sub_Pv : c' ⊆ Pv := by
        intro x hx
        rcases Finset.one_lt_card.mp (by omega : 1 < c'.card) with ⟨a, ha, b, hb, hab⟩
        by_cases hxa : x = a
        · subst hxa
          exact Finset.mem_filter.mpr ⟨hc'_sub_Nv hx, b, hc'_sub_Nv hb,
            hc.1 (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hb).2 hab⟩
        · exact Finset.mem_filter.mpr ⟨hc'_sub_Nv hx, a, hc'_sub_Nv ha,
            hc.1 (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp ha).2 hxa⟩
      let cP : Finset (Fin Pv.card) := Finset.univ.filter (fun i ↦ embP i ∈ c')
      have hcP_map : cP.map embP = c' := by
        ext x
        simp only [cP, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          refine ⟨Pv.equivFin ⟨x, hc'_sub_Pv hx⟩, ?_, ?_⟩
          · change ((Pv.equivFin.symm (Pv.equivFin ⟨x, hc'_sub_Pv hx⟩)) : Fin n) ∈ c'
            simpa using hx
          · change ((Pv.equivFin.symm (Pv.equivFin ⟨x, hc'_sub_Pv hx⟩)) : Fin n) = x
            simp
      have hcP_card : cP.card = c'.card := by
        simpa [hcP_map] using (Finset.card_map embP (s := cP)).symm
      have hcP_max : IsMaximalClique GP cP := by
        refine ⟨?_, ?_⟩
        · intro i hi j hj hij
          have hi' : embP i ∈ c' := (Finset.mem_filter.mp hi).2
          have hj' : embP j ∈ c' := (Finset.mem_filter.mp hj).2
          exact hc.1 (Finset.mem_erase.mp hi').2 (Finset.mem_erase.mp hj').2
            (fun h ↦ hij (embP.injective h))
        · intro d hd hcPd
          have hd_clq : G.IsClique ((insert v (d.map embP) : Finset (Fin n)) : Set (Fin n)) := by
            intro a ha b hb hab
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map] at ha hb
            rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
            · exact absurd rfl hab
            · exact (Finset.mem_filter.mp ((Finset.filter_subset _ Nv) (Pv.equivFin.symm j).property)).2
            · exact ((Finset.mem_filter.mp ((Finset.filter_subset _ Nv) (Pv.equivFin.symm i).property)).2).symm
            · exact hd hi hj (fun h ↦ hab (congrArg embP h))
          have hc_sub : c ⊆ insert v (d.map embP) := by
            intro x hxc
            by_cases hxv : x = v
            · subst hxv; exact Finset.mem_insert_self x _
            · have hx_c' : x ∈ c' := Finset.mem_erase.mpr ⟨hxv, hxc⟩
              have hx_cP : x ∈ cP.map embP := by rwa [hcP_map]
              exact Finset.mem_insert_of_mem (Finset.map_subset_map.mpr hcPd hx_cP)
          have heq := hc.2 (insert v (d.map embP)) hd_clq hc_sub
          have hv_not_d : v ∉ d.map embP := by
            intro hv_in
            rcases Finset.mem_map.mp hv_in with ⟨i, _, hi⟩
            have hvNv : v ∈ Nv := hi ▸ (Finset.filter_subset _ Nv) (Pv.equivFin.symm i).property
            exact G.loopless.irrefl v (Finset.mem_filter.mp hvNv).2
          have hcard : d.card = cP.card := by
            have h1 := congrArg Finset.card heq
            rw [Finset.card_insert_of_notMem hv_not_d, Finset.card_map] at h1
            have h2 : c.card = c'.card + 1 := (Finset.card_erase_add_one hvc).symm
            omega
          exact (Finset.eq_of_subset_of_card_le hcPd (by omega)).symm
      rcases htp cP hcP_max (by omega) with ⟨i, hi_tp, hi_cP⟩
      have hi_c' : embP i ∈ c' := (Finset.mem_filter.mp hi_cP).2
      exact ⟨embP i, Finset.mem_union_right Iv (Finset.mem_map.mpr ⟨i, hi_tp, rfl⟩),
        (Finset.mem_erase.mp hi_c').2⟩
  · intro u hvu
    have hNv_card : Nv.card = (Finset.univ.filter (G.Adj v)).card := by congr 1
    by_cases hcn0 : (commonNeighborsFinset G v u).card = 0
    · have hle : D.card ≤ Nv.card := Finset.card_le_card hD_sub_Nv
      omega
    · rcases Finset.card_pos.mp (by omega : 0 < (commonNeighborsFinset G v u).card) with ⟨w0, hw0⟩
      rcases (mem_commonNeighborsFinset G).mp hw0 with ⟨hvw0, huw0⟩
      have hu_Pv : u ∈ Pv := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩, w0,
         Finset.mem_filter.mpr ⟨Finset.mem_univ w0, hvw0⟩, huw0⟩
      have hcn_sub_Pv : commonNeighborsFinset G v u ⊆ Pv := by
        intro w hw
        rcases (mem_commonNeighborsFinset G).mp hw with ⟨hvw, huw⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩, u,
           Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩, huw.symm⟩
      let u' : Fin Pv.card := Pv.equivFin ⟨u, hu_Pv⟩
      let cnP : Finset (Fin Pv.card) := Finset.univ.filter (GP.Adj u')
      have hcnP_map : cnP.map embP = commonNeighborsFinset G v u := by
        ext w
        simp only [cnP, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_commonNeighborsFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hw_Nv : embP i ∈ Nv := (Finset.filter_subset _ Nv) (Pv.equivFin.symm i).property
          refine ⟨(Finset.mem_filter.mp hw_Nv).2, ?_⟩
          have hu_eq : embP u' = u := by
            change ((Pv.equivFin.symm (Pv.equivFin ⟨u, hu_Pv⟩)) : Fin n) = u; simp
          have hi' : G.Adj (embP u') (embP i) := hi
          rwa [hu_eq] at hi'
        · rintro ⟨hvw, huw⟩
          have hw_Pv : w ∈ Pv := hcn_sub_Pv ((mem_commonNeighborsFinset G).mpr ⟨hvw, huw⟩)
          have hu_eq : embP u' = u := by
            change ((Pv.equivFin.symm (Pv.equivFin ⟨u, hu_Pv⟩)) : Fin n) = u; simp
          have hw_eq : embP (Pv.equivFin ⟨w, hw_Pv⟩) = w := by
            change ((Pv.equivFin.symm (Pv.equivFin ⟨w, hw_Pv⟩)) : Fin n) = w; simp
          refine ⟨Pv.equivFin ⟨w, hw_Pv⟩, ?_, hw_eq⟩
          change G.Adj (embP u') (embP (Pv.equivFin ⟨w, hw_Pv⟩))
          rw [hu_eq, hw_eq]; exact huw
      have hcnP_card : cnP.card = (commonNeighborsFinset G v u).card := by
        simpa [hcnP_map] using (Finset.card_map embP (s := cnP)).symm
      have hcomp_trans : IsCliqueTransversal GP (Finset.univ \ cnP) := by
        intro c hc hc2
        by_contra hnone
        push Not at hnone
        apply neighborFinset_avoids_maximal_cliques GP u' c hc hc2
        intro x hxc
        by_contra hx_not
        exact hnone x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩) hxc
      have htrans_le := cliqueTransversalNumber_le GP hcomp_trans
      have hcomp_card : (Finset.univ \ cnP).card = Pv.card - cnP.card := by
        rw [Finset.card_sdiff]; simp
      have hcnP_le : cnP.card ≤ Pv.card := by simpa using Finset.card_le_univ cnP
      omega

/-- **General Two-Step Clique-Core Dichotomy for Erdős #151:**
Given Erdős #151 at orders `r₁` and `r₂` with `r₂ + 2 ≤ n`, `H n ≤ H r₁ + 1`, and
`H n ≤ H r₂ + 2`, for every graph `G` on `Fin n`, either `τ(G) ≤ n - H(n)`, or there exists a
**clique** `S : Finset (Fin n)` such that:
1. every edge of `G` lies in at most `H n - 1 - (n - r₁)` triangles,
2. every edge with at least one endpoint outside `S` lies in at most
   `H n - 1 - ((n - 2 - r₂) / 2 + 1)` triangles,
3. `S.card ≤ H n + 1 - (n - r₁)`. -/
theorem erdos_151_clique_core_of_two_step_gap {n r₁ r₂ : ℕ}
    (ih₁ : ∀ G' : SimpleGraph (Fin r₁), cliqueTransversalNumber G' ≤ r₁ - H r₁)
    (ih₂ : ∀ G' : SimpleGraph (Fin r₂), cliqueTransversalNumber G' ≤ r₂ - H r₂)
    (hr₂ : r₂ + 2 ≤ n)
    (hHr₁ : H n ≤ H r₁ + 1) (hHr₂ : H n ≤ H r₂ + 2)
    (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - H n ∨
      ∃ S : Finset (Fin n),
        G.IsClique (S : Set (Fin n)) ∧
        S.card ≤ H n + 1 - (n - r₁) ∧
        (∀ u v : Fin n, G.Adj u v → (commonNeighborsFinset G u v).card ≤ H n - 1 - (n - r₁)) ∧
        (∀ u v : Fin n, G.Adj u v → (u ∉ S ∨ v ∉ S) →
          (commonNeighborsFinset G u v).card ≤ H n - 1 - ((n - 2 - r₂) / 2 + 1)) := by
  classical
  by_cases hwin : cliqueTransversalNumber G ≤ n - H n
  · exact Or.inl hwin
  right
  have hno_big : ∀ A : Finset (Fin n),
      (∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card → ¬ (c ⊆ A)) →
      A.card + 1 ≤ H n := by
    intro A hA
    by_contra hge
    push Not at hge
    exact hwin ((erdos_151_complement_iff n G).mpr ⟨A, by omega, hA⟩)
  let D : Fin n → Finset (Fin n) := fun v ↦ Classical.choose (exists_vertex_deletion_set G v)
  have hD_adj : ∀ v : Fin n, ∀ x ∈ D v, G.Adj v x :=
    fun v ↦ (Classical.choose_spec (exists_vertex_deletion_set G v)).1
  have hD_hit : ∀ v : Fin n, ∀ c : Finset (Fin n),
      IsMaximalClique G c → 2 ≤ c.card → v ∈ c → ∃ x ∈ D v, x ∈ c :=
    fun v ↦ (Classical.choose_spec (exists_vertex_deletion_set G v)).2.1
  have hD_cn : ∀ v u : Fin n, G.Adj v u →
      (D v).card + (commonNeighborsFinset G v u).card ≤ (Finset.univ.filter (G.Adj v)).card :=
    fun v ↦ (Classical.choose_spec (exists_vertex_deletion_set G v)).2.2
  have hdeg_le : ∀ v : Fin n, (Finset.univ.filter (G.Adj v)).card + 1 ≤ H n :=
    fun v ↦ hno_big (Finset.univ.filter (G.Adj v)) (neighborFinset_avoids_maximal_cliques G v)
  have hD_ge1 : ∀ v : Fin n, n - r₁ ≤ (D v).card := by
    intro v
    by_contra hlt
    push Not at hlt
    apply hwin
    refine erdos_151_of_indep_deletion_at ih₁ G {v}
      (by simp [SimpleGraph.IsIndepSet]) D
      (fun w hw ↦ by simp at hw; subst hw; exact hD_adj w)
      (fun w hw ↦ by simp at hw; subst hw; exact hD_hit w) ?_ (by simpa using hHr₁)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    have hu : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hbi : ({v} : Finset (Fin n)).biUnion D = D v := Finset.singleton_biUnion
    rw [hu, hbi]
    have h1 := Finset.card_union_le ({v} : Finset (Fin n)) (D v)
    have h2 : ({v} : Finset (Fin n)).card = 1 := rfl
    omega
  have hD_ge2 : ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → n - 1 - r₂ ≤ (D u).card + (D v).card := by
    intro u v huv hna
    by_contra hlt
    push Not at hlt
    apply hwin
    have hind : G.IsIndepSet (({u, v} : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hna hadj
      · exact hna hadj.symm
      · exact absurd rfl hab
    refine erdos_151_of_indep_deletion_at ih₂ G {u, v} hind D
      (fun w _ ↦ hD_adj w) (fun w _ ↦ hD_hit w) ?_ (by rw [Finset.card_pair huv]; exact hHr₂)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    have hu : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hu]
    have hbi : ({u, v} : Finset (Fin n)).biUnion D = D u ∪ D v := by ext x; simp
    rw [hbi]
    have h1 := (Finset.card_union_le ({u, v} : Finset (Fin n)) (D u ∪ D v)).trans
      (Nat.add_le_add_left (Finset.card_union_le (D u) (D v)) _)
    rw [Finset.card_pair huv] at h1
    omega
  let thresh : ℕ := (n - 2 - r₂) / 2
  let S : Finset (Fin n) := Finset.univ.filter (fun v ↦ (D v).card ≤ thresh)
  have hS_clq : G.IsClique (S : Set (Fin n)) := by
    intro u hu v hv huv
    by_contra hna
    have hu' : (D u).card ≤ thresh := (Finset.mem_filter.mp hu).2
    have hv' : (D v).card ≤ thresh := (Finset.mem_filter.mp hv).2
    have hge := hD_ge2 u v huv hna
    omega
  have hall_cn : ∀ u v : Fin n, G.Adj u v →
      (commonNeighborsFinset G u v).card ≤ H n - 1 - (n - r₁) := by
    intro u v huv
    have h1 := hD_cn u v huv
    have h2 := hdeg_le u
    have h3 := hD_ge1 u
    omega
  have hS_card : S.card ≤ H n + 1 - (n - r₁) := by
    by_cases h2 : 2 ≤ S.card
    · rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨u, huS, v, hvS, huv⟩
      have hGuv : G.Adj u v := hS_clq huS hvS huv
      have hsub : (S.erase u).erase v ⊆ commonNeighborsFinset G u v := by
        intro w hw
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
        exact (mem_commonNeighborsFinset G).mpr ⟨hS_clq huS hwS hwu.symm, hS_clq hvS hwS hwv.symm⟩
      have hc := Finset.card_le_card hsub
      have hv_in : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huS] at hc
      have hcn := hall_cn u v hGuv
      have hdu := hdeg_le u
      have hge := hD_ge1 u
      have hle : (D u).card ≤ (Finset.univ.filter (G.Adj u)).card :=
        Finset.card_le_card (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hD_adj u x hx⟩)
      omega
    · by_cases h0 : S.card = 0
      · omega
      · rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨v, _⟩
        have hd := hdeg_le v
        have hge := hD_ge1 v
        have hle : (D v).card ≤ (Finset.univ.filter (G.Adj v)).card :=
          Finset.card_le_card (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hD_adj v x hx⟩)
        omega
  have hout_cn : ∀ u v : Fin n, G.Adj u v → (u ∉ S ∨ v ∉ S) →
      (commonNeighborsFinset G u v).card ≤ H n - 1 - (thresh + 1) := by
    intro u v huv hnot
    rcases hnot with hu | hv
    · have hge : thresh + 1 ≤ (D u).card := by
        have : ¬ (D u).card ≤ thresh := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        omega
      have h1 := hD_cn u v huv
      have h2 := hdeg_le u
      omega
    · have hge : thresh + 1 ≤ (D v).card := by
        have : ¬ (D v).card ≤ thresh := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        omega
      have h1 := hD_cn v u huv.symm
      have h2 := hdeg_le v
      have heq : commonNeighborsFinset G v u = commonNeighborsFinset G u v := by
        ext w; simp [mem_commonNeighborsFinset, and_comm]
      rw [heq] at h1
      omega
  exact ⟨S, hS_clq, hS_card, hall_cn, hout_cn⟩

/-- Helper: if a clique `S` of `G` has size `≥ 2`, every edge of `G` outside `E(S)` lies in
at most `3` triangles, and NO vertex outside `S` is adjacent to two vertices of `S`, then
`TriangleTwoColorableLe3` implies `τ(G) ≤ n - H(n)`. -/
private lemma erdos_151_of_isolated_clique_and_tri3 (h3 : TriangleTwoColorableLe3)
    {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS_clq : G.IsClique (S : Set (Fin n))) (hS2 : 2 ≤ S.card)
    (hno_ext : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ w : Fin n, G.Adj u w → G.Adj v w → w ∈ S)
    (hout3 : ∀ u v : Fin n, G.Adj u v → (u ∉ S ∨ v ∉ S) → (commonNeighborsFinset G u v).card ≤ 3) :
    cliqueTransversalNumber G ≤ n - H n := by
  classical
  let G' : SimpleGraph (Fin n) := {
    Adj := fun u v ↦ G.Adj u v ∧ (u ∉ S ∨ v ∉ S)
    symm := ⟨fun u v ⟨h, hnot⟩ ↦ ⟨h.symm, hnot.symm⟩⟩
    loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩
  }
  have hG'_tri3 : ∀ u v : Fin n, G'.Adj u v → (commonNeighborsFinset G' u v).card ≤ 3 := by
    intro u v ⟨hGuv, hnot⟩
    have hsub : commonNeighborsFinset G' u v ⊆ commonNeighborsFinset G u v := by
      intro w hw
      rcases (mem_commonNeighborsFinset G').mp hw with ⟨⟨huw, _⟩, ⟨hvw, _⟩⟩
      exact (mem_commonNeighborsFinset G).mpr ⟨huw, hvw⟩
    exact (Finset.card_le_card hsub).trans (hout3 u v hGuv hnot)
  rcases h3 n G' hG'_tri3 with ⟨F0, hF0_le, hF0_tf, hF0_hit⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨x0, hx0, y0, hy0, hxy0⟩
  let F : SimpleGraph (Fin n) := {
    Adj := fun u v ↦ F0.Adj u v ∨
      (G'.Adj u v ∧ (commonNeighborsFinset G' u v).card = 0) ∨
      ((u = x0 ∧ v = y0) ∨ (u = y0 ∧ v = x0))
    symm := ⟨fun u v h ↦ by
      rcases h with h | ⟨huv, h0⟩ | h
      · exact Or.inl h.symm
      · refine Or.inr (Or.inl ⟨huv.symm, ?_⟩)
        have heq : commonNeighborsFinset G' v u = commonNeighborsFinset G' u v := by
          ext w; simp [mem_commonNeighborsFinset, and_comm]
        rw [heq, h0]
      · exact Or.inr (Or.inr (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto))⟩
    loopless := ⟨fun u h ↦ by
      rcases h with h | ⟨h, _⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact F0.loopless.irrefl u h
      · exact G'.loopless.irrefl u h
      · exact hxy0 (h1.symm.trans h2)
      · exact hxy0 (h2.symm.trans h1)⟩
  }
  have hF_tf : F.CliqueFree 3 := by
    intro t ht
    rcases Finset.card_eq_three.mp ht.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 := ht.isClique (by simp) (by simp) hab
    have h2 := ht.isClique (by simp) (by simp) hac
    have h3' := ht.isClique (by simp) (by simp) hbc
    have hF_le_G : ∀ u v, F.Adj u v → G.Adj u v := fun u v h ↦ by
      rcases h with h | ⟨⟨h, _⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hF0_le h).1
      · exact h
      · exact hS_clq hx0 hy0 hxy0
      · exact hS_clq hy0 hx0 hxy0.symm
    have hno_in_S : ∀ u v, F.Adj u v → u ∈ S → v ∈ S →
        (u = x0 ∧ v = y0) ∨ (u = y0 ∧ v = x0) := fun u v h hu hv ↦ by
      rcases h with h | ⟨⟨_, hnot⟩, _⟩ | h
      · exfalso; rcases (hF0_le h).2 with h' | h' <;> contradiction
      · exfalso; rcases hnot with h' | h' <;> contradiction
      · exact h
    have hnot_xy : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
        F.Adj u v → F.Adj u w → F.Adj v w → ¬ ((u = x0 ∧ v = y0) ∨ (u = y0 ∧ v = x0)) := by
      intro u v w huv huw hvw _ hFuw hFvw hxy
      have huS : u ∈ S := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hvS : v ∈ S := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hwS : w ∈ S := hno_ext u huS v hvS huv w (hF_le_G u w hFuw) (hF_le_G v w hFvw)
      have h1' := hno_in_S u w hFuw huS hwS
      rcases hxy with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ <;> rcases h1' with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · exact hvw (hxb.trans h1b.symm)
      · exact huw (hxa.trans h1b.symm)
      · exact huw (hxa.trans h1b.symm)
      · exact hvw (hxb.trans h1b.symm)
    have h1' : F0.Adj a b ∨ (G'.Adj a b ∧ (commonNeighborsFinset G' a b).card = 0) := by
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hnot_xy a b c hab hac hbc (Or.inr (Or.inr h)) h2 h3')
    have h2' : F0.Adj a c ∨ (G'.Adj a c ∧ (commonNeighborsFinset G' a c).card = 0) := by
      rcases h2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hnot_xy a c b hac hab hbc.symm (Or.inr (Or.inr h)) h1 h3'.symm)
    have h3'' : F0.Adj b c ∨ (G'.Adj b c ∧ (commonNeighborsFinset G' b c).card = 0) := by
      rcases h3' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hnot_xy b c a hbc hab.symm hac.symm (Or.inr (Or.inr h)) h1.symm h2.symm)
    have hG'ab : G'.Adj a b := by rcases h1' with h | ⟨h, _⟩; exact hF0_le h; exact h
    have hG'ac : G'.Adj a c := by rcases h2' with h | ⟨h, _⟩; exact hF0_le h; exact h
    have hG'bc : G'.Adj b c := by rcases h3'' with h | ⟨h, _⟩; exact hF0_le h; exact h
    have hF0ab : F0.Adj a b := by
      rcases h1' with h | ⟨_, h0⟩; exact h
      exfalso; have := Finset.card_pos.mpr ⟨c, (mem_commonNeighborsFinset G').mpr ⟨hG'ac, hG'bc⟩⟩; omega
    have hF0ac : F0.Adj a c := by
      rcases h2' with h | ⟨_, h0⟩; exact h
      exfalso; have := Finset.card_pos.mpr ⟨b, (mem_commonNeighborsFinset G').mpr ⟨hG'ab, hG'bc.symm⟩⟩; omega
    have hF0bc : F0.Adj b c := by
      rcases h3'' with h | ⟨_, h0⟩; exact h
      exfalso; have := Finset.card_pos.mpr ⟨a, (mem_commonNeighborsFinset G').mpr ⟨hG'ab.symm, hG'ac.symm⟩⟩; omega
    apply hF0_tf {a, b, c}
    refine ⟨?_, ht.card_eq⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hF0ab
    · exact hF0ac
    · exact hF0ab.symm
    · exact absurd rfl hxy
    · exact hF0bc
    · exact hF0ac.symm
    · exact hF0bc.symm
    · exact absurd rfl hxy
  have hF_hit : ∀ c : Finset (Fin n), IsMaximalClique G c → 2 ≤ c.card →
      ∃ u ∈ c, ∃ v ∈ c, F.Adj u v := by
    intro c hc hc2
    by_cases hS_sub : 2 ≤ (c ∩ S).card
    · rcases Finset.one_lt_card.mp (by omega : 1 < (c ∩ S).card) with ⟨u, hu, v, hv, huv⟩
      have huC : u ∈ c := (Finset.mem_inter.mp hu).1
      have huS : u ∈ S := (Finset.mem_inter.mp hu).2
      have hvC : v ∈ c := (Finset.mem_inter.mp hv).1
      have hvS : v ∈ S := (Finset.mem_inter.mp hv).2
      have hc_sub_S : c ⊆ S := by
        intro w hw
        by_cases hwu : w = u
        · subst hwu; exact huS
        · by_cases hwv : w = v
          · subst hwv; exact hvS
          · exact hno_ext u huS v hvS huv w (hc.1 huC hw (Ne.symm hwu)) (hc.1 hvC hw (Ne.symm hwv))
      have hc_eq_S : S = c := hc.2 S hS_clq hc_sub_S
      exact ⟨x0, hc_eq_S ▸ hx0, y0, hc_eq_S ▸ hy0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · have hc_in_G' : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → G'.Adj a b := by
        intro a ha b hb hab
        refine ⟨hc.1 ha hb hab, ?_⟩
        by_contra hboth
        push Not at hboth
        have hsub : ({a, b} : Finset (Fin n)) ⊆ c ∩ S := by
          intro w hw; simp at hw; rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha, hboth.1⟩
          · exact Finset.mem_inter.mpr ⟨hb, hboth.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hab] at this
        omega
      by_cases hc3 : 3 ≤ c.card
      · rcases Finset.exists_subset_card_eq hc3 with ⟨t, ht_sub, ht_card⟩
        rcases Finset.card_eq_three.mp ht_card with ⟨a, b, d, hab, had, hbd, rfl⟩
        have ha : a ∈ c := ht_sub (by simp)
        have hb : b ∈ c := ht_sub (by simp)
        have hd : d ∈ c := ht_sub (by simp)
        rcases hF0_hit a b d (hc_in_G' a ha b hb hab) (hc_in_G' a ha d hd had)
            (hc_in_G' b hb d hd hbd) with h | h | h
        · exact ⟨a, ha, b, hb, Or.inl h⟩
        · exact ⟨a, ha, d, hd, Or.inl h⟩
        · exact ⟨b, hb, d, hd, Or.inl h⟩
      · have hc_eq2 : c.card = 2 := by omega
        rcases Finset.card_eq_two.mp hc_eq2 with ⟨a, b, hab, rfl⟩
        have hG'ab : G'.Adj a b := hc_in_G' a (by simp) b (by simp) hab
        have h0 : (commonNeighborsFinset G' a b).card = 0 := by
          by_contra hne
          rcases Finset.card_pos.mp (by omega : 0 < (commonNeighborsFinset G' a b).card) with ⟨w, hw⟩
          rcases (mem_commonNeighborsFinset G').mp hw with ⟨⟨haw, _⟩, ⟨hbw, _⟩⟩
          have hclq : G.IsClique (({w, a, b} : Finset (Fin n)) : Set (Fin n)) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact haw.symm
            · exact hbw.symm
            · exact haw
            · exact absurd rfl hxy
            · exact hG'ab.1
            · exact hbw
            · exact hG'ab.1.symm
            · exact absurd rfl hxy
          have heq := hc.2 {w, a, b} hclq (by intro x hx; simp at hx ⊢; tauto)
          have : w ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self w {a, b}
          simp [haw.ne.symm, hbw.ne.symm] at this
        exact ⟨a, by simp, b, by simp, Or.inr (Or.inl ⟨hG'ab, h0⟩)⟩
  exact erdos_151_of_triangleFree_hitting_subgraph G F hF_tf hF_hit

/-- **Fase A Main Theorem for `n = 41`:**
Under `KnownRamsey3BoundsUpTo39`, `H 41 ≤ 10`, and `TriangleTwoColorableLe3` (all explicit
hypotheses, zero custom axioms), every graph `G` on `Fin 41` either satisfies Erdős #151
(`τ(G) ≤ 41 - H 41`) or has a **clique core** `S` of size `2 ≤ S.card ≤ 5` such that every
edge outside `S` lies in at most `3` triangles and every edge inside `S` lies in at most `4`
triangles. (In particular, Regime 1 `|S| ≤ 1` AND the `K_6` case `|S| = 6` are formally closed.) -/
theorem erdos_151_n41_clique_core_2_to_5
    (hR : KnownRamsey3BoundsUpTo39) (h41 : H 41 ≤ 10) (h3 : TriangleTwoColorableLe3)
    (G : SimpleGraph (Fin 41)) :
    cliqueTransversalNumber G ≤ 41 - H 41 ∨
      ∃ S : Finset (Fin 41),
        G.IsClique (S : Set (Fin 41)) ∧
        2 ≤ S.card ∧ S.card ≤ 5 ∧
        (∀ u v : Fin 41, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 4) ∧
        (∀ u v : Fin 41, G.Adj u v → (u ∉ S ∨ v ∉ S) →
          (commonNeighborsFinset G u v).card ≤ 3) := by
  have ih36 : ∀ G' : SimpleGraph (Fin 36), cliqueTransversalNumber G' ≤ 36 - H 36 :=
    erdos_151_le_39_of_ramsey_bounds hR 36 (by omega)
  have ih28 : ∀ G' : SimpleGraph (Fin 28), cliqueTransversalNumber G' ≤ 28 - H 28 :=
    erdos_151_le_39_of_ramsey_bounds hR 28 (by omega)
  have hHr1 : H 41 ≤ H 36 + 1 := by have := hR.h_R3_9; omega
  have hHr2 : H 41 ≤ H 28 + 2 := by have := hR.h_R3_8; omega
  rcases erdos_151_clique_core_of_two_step_gap ih36 ih28 (by omega) hHr1 hHr2 G with
    hwin | ⟨S, hS_clq, hSc, hall, hout⟩
  · exact Or.inl hwin
  have hSc6 : S.card ≤ 6 := by omega
  have hall4 : ∀ u v : Fin 41, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 4 := by
    intro u v huv; have := hall u v huv; omega
  have hout3 : ∀ u v : Fin 41, G.Adj u v → (u ∉ S ∨ v ∉ S) → (commonNeighborsFinset G u v).card ≤ 3 := by
    intro u v huv hnot; have := hout u v huv hnot; omega
  by_cases hle1 : S.card ≤ 1
  · left
    apply erdos_151_of_edge_in_at_most_three_triangles h3 41 G
    intro u v huv
    apply hout3 u v huv
    by_contra hboth
    push Not at hboth
    have hsub : ({u, v} : Finset (Fin 41)) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hboth.1; exact hboth.2]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair huv.ne] at this
    omega
  by_cases heq6 : S.card = 6
  · left
    refine erdos_151_of_isolated_clique_and_tri3 h3 G S hS_clq (by omega) ?_ hout3
    intro u huS v hvS huv w huw hvw
    by_contra hw_not
    have hsub : insert w ((S.erase u).erase v) ⊆ commonNeighborsFinset G u v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (mem_commonNeighborsFinset G).mpr ⟨huw, hvw⟩
      · have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        exact (mem_commonNeighborsFinset G).mpr ⟨hS_clq huS hxS hxu.symm, hS_clq hvS hxS hxv.symm⟩
    have hw_not_er : w ∉ (S.erase u).erase v := fun h ↦ hw_not (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have hcard := Finset.card_le_card hsub
    have hv_in : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
    rw [Finset.card_insert_of_notMem hw_not_er, Finset.card_erase_of_mem hv_in,
        Finset.card_erase_of_mem huS, heq6] at hcard
    have h4 := hall4 u v (hS_clq huS hvS huv)
    omega
  exact Or.inr ⟨S, hS_clq, by omega, by omega, hall4, hout3⟩

/-- **Fase A Companion Theorem for `n = 40` (covering `H 40 = 10`, i.e. `R(3, 10) = 40`):**
Under `KnownRamsey3BoundsUpTo39`, `H 40 ≤ 10`, and `TriangleTwoColorableLe3`, every graph
`G` on `Fin 40` either satisfies Erdős #151 (`τ(G) ≤ 40 - H 40`) or has a clique core `S` of
size `2 ≤ S.card ≤ 6` such that every edge outside `S` lies in at most `3` triangles and every
edge inside `S` lies in at most `5` triangles. (The cases `|S| ≤ 1` and `|S| = 7` are closed.) -/
theorem erdos_151_n40_clique_core_2_to_6
    (hR : KnownRamsey3BoundsUpTo39) (h40 : H 40 ≤ 10) (h3 : TriangleTwoColorableLe3)
    (G : SimpleGraph (Fin 40)) :
    cliqueTransversalNumber G ≤ 40 - H 40 ∨
      ∃ S : Finset (Fin 40),
        G.IsClique (S : Set (Fin 40)) ∧
        2 ≤ S.card ∧ S.card ≤ 6 ∧
        (∀ u v : Fin 40, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 5) ∧
        (∀ u v : Fin 40, G.Adj u v → (u ∉ S ∨ v ∉ S) →
          (commonNeighborsFinset G u v).card ≤ 3) := by
  have ih36 : ∀ G' : SimpleGraph (Fin 36), cliqueTransversalNumber G' ≤ 36 - H 36 :=
    erdos_151_le_39_of_ramsey_bounds hR 36 (by omega)
  have ih28 : ∀ G' : SimpleGraph (Fin 28), cliqueTransversalNumber G' ≤ 28 - H 28 :=
    erdos_151_le_39_of_ramsey_bounds hR 28 (by omega)
  have hHr1 : H 40 ≤ H 36 + 1 := by have := hR.h_R3_9; omega
  have hHr2 : H 40 ≤ H 28 + 2 := by have := hR.h_R3_8; omega
  rcases erdos_151_clique_core_of_two_step_gap ih36 ih28 (by omega) hHr1 hHr2 G with
    hwin | ⟨S, hS_clq, hSc, hall, hout⟩
  · exact Or.inl hwin
  have hSc7 : S.card ≤ 7 := by omega
  have hall5 : ∀ u v : Fin 40, G.Adj u v → (commonNeighborsFinset G u v).card ≤ 5 := by
    intro u v huv; have := hall u v huv; omega
  have hout3 : ∀ u v : Fin 40, G.Adj u v → (u ∉ S ∨ v ∉ S) → (commonNeighborsFinset G u v).card ≤ 3 := by
    intro u v huv hnot; have := hout u v huv hnot; omega
  by_cases hle1 : S.card ≤ 1
  · left
    apply erdos_151_of_edge_in_at_most_three_triangles h3 40 G
    intro u v huv
    apply hout3 u v huv
    by_contra hboth
    push Not at hboth
    have hsub : ({u, v} : Finset (Fin 40)) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hboth.1; exact hboth.2]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair huv.ne] at this
    omega
  by_cases heq7 : S.card = 7
  · left
    refine erdos_151_of_isolated_clique_and_tri3 h3 G S hS_clq (by omega) ?_ hout3
    intro u huS v hvS huv w huw hvw
    by_contra hw_not
    have hsub : insert w ((S.erase u).erase v) ⊆ commonNeighborsFinset G u v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (mem_commonNeighborsFinset G).mpr ⟨huw, hvw⟩
      · have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        exact (mem_commonNeighborsFinset G).mpr ⟨hS_clq huS hxS hxu.symm, hS_clq hvS hxS hxv.symm⟩
    have hw_not_er : w ∉ (S.erase u).erase v := fun h ↦ hw_not (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have hcard := Finset.card_le_card hsub
    have hv_in : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
    rw [Finset.card_insert_of_notMem hw_not_er, Finset.card_erase_of_mem hv_in,
        Finset.card_erase_of_mem huS, heq7] at hcard
    have h5 := hall5 u v (hS_clq huS hvS huv)
    omega
  exact Or.inr ⟨S, hS_clq, by omega, by omega, hall5, hout3⟩

end FaseAN41


/-! ### Fase B: Complete Conditional Closure of `n = 41` when `H 40 = 10` and the
`n = 40 ∨ n = 41` Frontier Dichotomy -/

section FaseBN41

/-- **Fase B Theorem 1 (Complete Conditional Closure of `n = 41` when `H 40 = 10`):**
If `R(3, 10) = 40` (i.e. `10 ≤ H 40`) and `H 41 ≤ 10`, then under `KnownRamsey3BoundsUpTo39`
and `TriangleTwoColorableLe3` (all explicit hypotheses, zero custom axioms), **every** graph `G`
on `Fin 41` satisfies Erdős #151: `cliqueTransversalNumber G ≤ 41 - H 41`.

Proof: In the residual clique-core case `2 ≤ |S| ≤ 5` of `erdos_151_n41_clique_core_2_to_5`,
pick any `v ∈ S`. Deleting `v` removes a common neighbor from every internal edge of `S`, so
every edge of `G - v` (on `Fin 40`) lies in at most `3` triangles. Applying
`erdos_151_of_edge_in_at_most_three_triangles` to `G - v` yields an avoiding set of size
`≥ H 40 ≥ 10 ≥ H 41` in `G - v`, which also avoids every maximal clique of `G`. -/
theorem erdos_151_n41_of_H40_eq_10
    (hR : KnownRamsey3BoundsUpTo39) (h40 : 10 ≤ H 40) (h41 : H 41 ≤ 10)
    (h3 : TriangleTwoColorableLe3) (G : SimpleGraph (Fin 41)) :
    cliqueTransversalNumber G ≤ 41 - H 41 := by
  classical
  rcases erdos_151_n41_clique_core_2_to_5 hR h41 h3 G with
    hwin | ⟨S, hS_clq, hS2, _, hall4, hout3⟩
  · exact hwin
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨v, hvS⟩
  let R : Finset (Fin 41) := Finset.univ.erase v
  have hR_card : R.card = 40 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v)]; simp
  let GR : SimpleGraph (Fin R.card) := inducedFinGraph G R
  let embR : Fin R.card ↪ Fin 41 :=
    ⟨fun i ↦ ((R.equivFin.symm i) : Fin 41),
      fun i j hij ↦ R.equivFin.symm.injective (Subtype.ext hij)⟩
  have hGR_tri3 : ∀ x y : Fin R.card, GR.Adj x y → (commonNeighborsFinset GR x y).card ≤ 3 := by
    intro x y hxy
    have hx_ne : embR x ≠ v := (Finset.mem_erase.mp (R.equivFin.symm x).property).1
    have hy_ne : embR y ≠ v := (Finset.mem_erase.mp (R.equivFin.symm y).property).1
    have hGxy : G.Adj (embR x) (embR y) := hxy
    have hmap_sub : (commonNeighborsFinset GR x y).map embR ⊆
        (commonNeighborsFinset G (embR x) (embR y)).erase v := by
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨z, hz, rfl⟩
      rcases (mem_commonNeighborsFinset GR).mp hz with ⟨hxz, hyz⟩
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (R.equivFin.symm z).property).1,
         (mem_commonNeighborsFinset G).mpr ⟨hxz, hyz⟩⟩
    have hcard_le := Finset.card_le_card hmap_sub
    rw [Finset.card_map] at hcard_le
    by_cases hboth : embR x ∈ S ∧ embR y ∈ S
    · have hv_mem : v ∈ commonNeighborsFinset G (embR x) (embR y) :=
        (mem_commonNeighborsFinset G).mpr
          ⟨hS_clq hboth.1 hvS hx_ne, hS_clq hboth.2 hvS hy_ne⟩
      rw [Finset.card_erase_of_mem hv_mem] at hcard_le
      have h4 := hall4 (embR x) (embR y) hGxy
      omega
    · have hnot : embR x ∉ S ∨ embR y ∉ S := by tauto
      have h3' := hout3 (embR x) (embR y) hGxy hnot
      have her_le := Finset.card_erase_le (s := commonNeighborsFinset G (embR x) (embR y)) (a := v)
      omega
  have hGR : cliqueTransversalNumber GR ≤ R.card - H R.card :=
    erdos_151_of_edge_in_at_most_three_triangles h3 R.card GR hGR_tri3
  rcases (erdos_151_complement_iff R.card GR).mp hGR with ⟨A0, hA0_card, hA0_avoid⟩
  refine (erdos_151_complement_iff 41 G).mpr ⟨A0.map embR, ?_, ?_⟩
  · have hHR : H R.card = H 40 := congrArg H hR_card
    rw [Finset.card_map]
    omega
  · intro c hc hc2 hc_sub
    let c0 : Finset (Fin R.card) := A0.filter (fun i ↦ embR i ∈ c)
    have hc0_map : c0.map embR = c := by
      ext w
      simp only [c0, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hic⟩, rfl⟩; exact hic
      · intro hwc
        rcases Finset.mem_map.mp (hc_sub hwc) with ⟨i, hiA0, rfl⟩
        exact ⟨i, ⟨hiA0, hwc⟩, rfl⟩
    have hc0_card : c0.card = c.card := by
      simpa [hc0_map] using (Finset.card_map embR (s := c0)).symm
    have hc0_max : IsMaximalClique GR c0 := by
      refine ⟨?_, ?_⟩
      · intro i hi j hj hij
        exact hc.1 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
          (fun h ↦ hij (embR.injective h))
      · intro d hd hc0d
        have hd_clq : G.IsClique ((d.map embR : Finset (Fin 41)) : Set (Fin 41)) := by
          intro a ha b hb hab
          rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
          exact hd hi hj (fun h ↦ hab (congrArg embR h))
        have hc_sub_d : c ⊆ d.map embR := by
          rw [← hc0_map]; exact Finset.map_subset_map.mpr hc0d
        have heq := hc.2 (d.map embR) hd_clq hc_sub_d
        have hcard : d.card = c0.card := by
          rw [← Finset.card_map embR (s := d), heq, hc0_card]
        exact (Finset.eq_of_subset_of_card_le hc0d (by omega)).symm
    exact hA0_avoid c0 hc0_max (by omega) (Finset.filter_subset _ A0)

/-- **Fase B Theorem 2 (`n = 40 ∨ n = 41` Frontier Dichotomy):**
Under `KnownRamsey3BoundsUpTo39`, `H 41 ≤ 10`, and `TriangleTwoColorableLe3`, regardless of
whether `R(3, 10) = 40` or `R(3, 10) ≥ 41`, Erdős #151 holds for **all** graphs on `Fin 40`
**or** for **all** graphs on `Fin 41`. -/
theorem erdos_151_n40_or_n41_of_ramsey_and_tri3
    (hR : KnownRamsey3BoundsUpTo39) (h41 : H 41 ≤ 10) (h3 : TriangleTwoColorableLe3) :
    (∀ G : SimpleGraph (Fin 40), cliqueTransversalNumber G ≤ 40 - H 40) ∨
    (∀ G : SimpleGraph (Fin 41), cliqueTransversalNumber G ≤ 41 - H 41) := by
  by_cases h40 : H 40 ≤ 9
  · exact Or.inl (erdos_151_le_40_of_ramsey_bounds_and_H40_le_9 hR h40 40 (le_refl 40))
  · exact Or.inr (erdos_151_n41_of_H40_eq_10 hR (by omega) h41 h3)

end FaseBN41

end MathLean.Erdos151
