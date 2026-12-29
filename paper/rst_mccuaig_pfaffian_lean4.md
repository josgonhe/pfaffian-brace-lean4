# Formalizing the Pfaffian Brace Structure Theorem in Lean 4

**Josué González**  
*December 29, 2026*

## Abstract

We present a complete, machine-checked formalization in **Lean 4** and **Mathlib** of the **Robertson–Seymour–Thomas (1999)** and **McCuaig (2004)** structural characterization of Pfaffian bipartite braces. Every finite Pfaffian bipartite brace with no Heawood matching minor either admits a combinatorial genus-0 sphere embedding in which every non-facial 4-cycle is separating, or decomposes along a 4-vertex trisector into three matching-minor pieces; consequently, every Pfaffian brace of order `|U| ≥ 8` admits a 4-sum decomposition into planar leaves. The formalization spans `32` Lean 4 modules totaling `128,823` lines of code (`93,220` lines in the final lifting phase alone), compiles cleanly under Lean `4.37.1` with zero `sorry` or forbidden escape hatches, and depends strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]`.

As headline combinatorial corollaries, we formally close the triangle-2-colorability conjecture for graphs with at most 3 triangles per edge (`triangleTwoColorableLe3`) and obtain the corresponding **Erdős Problem #151** consequences: unconditional verification for all `n ≤ 22`, linear maximal-clique graphs, and graphs with at most 3 triangles per edge, together with the frontier dichotomy `erdos_151_n40_or_n41_of_ramsey` establishing Erdős #151 for `n = 40` or `n = 41` conditional solely on explicit Ramsey-number hypotheses `KnownRamsey3BoundsUpTo39` and `H 41 ≤ 10`. The general Erdős Problem #151 conjecture remains open.

**MSC 2020:** 05C70 (Factorization, matching, partitioning, covering and packing), 05C10 (Planar graphs; geometric and topological aspects of graph theory), 05C55 (Generalized Ramsey theory), 68V20 (Formalization of mathematics in connection with theorem provers).

**ACM CCS:** Theory of computation → Logic → Logic and verification; Mathematics of computing → Discrete mathematics → Graph theory.

**Keywords:** Formal verification, Lean 4, Mathlib, Pfaffian orientations, bipartite braces, matching minors, Robertson–Seymour–Thomas theorem, McCuaig's theorem, Erdős Problem #151.

---

## 1. Introduction

In 1913, Pólya asked when the permanent of a `(0, 1)`-matrix can be computed as the determinant of a sign matrix obtained by negating a subset of its `1`-entries. In graph-theoretic terms, this is the problem of recognizing *Pfaffian bipartite graphs*: bipartite graphs whose edges can be signed in `{±1}` so that every conformal cycle of length `2k` has sign parity `k + 1 (mod 2)` (equivalently, under any perfect matching `M`, the associated directed graph admits a signing with no evenly signed directed circuit). Little (1975) proved that a bipartite graph is Pfaffian if and only if it contains no even subdivision of `K_{3,3}` as a conformal subgraph, but this characterization did not yield a polynomial-time recognition algorithm.

A landmark breakthrough was achieved independently by Robertson, Seymour, and Thomas (1999) and McCuaig (2004): every Pfaffian bipartite *brace* (a 2-extendable bipartite graph) is either isomorphic to the Heawood graph (14 vertices, 21 edges) or can be constructed from planar braces by repeated 4-cycle sums (4-sums). This structural theorem simultaneously resolved Pólya's permanent problem, the even directed circuit problem for digraphs, and polynomial-time recognition of Pfaffian bipartite graphs.

Formalizing the Robertson–Seymour–Thomas / McCuaig theorem in an interactive theorem prover poses substantial challenges:

1. **Matching-minor induction and brace generation:** McCuaig's (2001) brace generation theorem reduces every non-primitive brace via edge deletion, single bicontraction, or double bicontraction, requiring tight-set uncrossing and rank augmentation over finite sets.
2. **Combinatorial surface topology without point-set overhead:** Lifting planarity across bicontractions demands a discrete rotation-system calculus (`SphereBipMap`), Euler's formula, face-boundary homology over `ZMod 2`, and a discrete Jordan curve theorem for 4-cycles.
3. **Deep structural case analysis:** Lifting the dichotomy across double bicontractions (`hbicBoth_strong`) branches into trisector lifting and three planar subcases (the non-cofacial, cofacial, and adjacent double-bicontraction planar subcases in McCuaig's structural induction (McCuaig, 2004), implemented as Cases 5, 6, and 7), where informal paper proofs frequently elide degenerate boundary interactions and component splits.

### 1.1 Contributions

- **Complete Pfaffian Brace Structure Theorem:** Unconditional machine-checked proofs of `strongPfaffianRetractLiftingStep`, `pfaffianBraceStructuralDichotomy`, `mcCuaigGeneralPfaffianDecomposition`, `mcCuaigPfaffianFourSumDecomposition`, and `rstCubicPfaffianBraceDichotomy`.
- **Reusable Combinatorial Infrastructure:** Self-contained Lean 4 libraries for bipartite braces (`D1`), planar 4-sums (`D2`), McCuaig brace generation (`D3`), the Heawood splitter theorem (`D4`), and genus-0 combinatorial rotation systems with discrete Jordan separation (`D5/Base`).
- **Exact Artifact Metrics:** `32` Lean 4 modules comprising `128,823` total lines (`93,220` lines across the `14` Phase D5 files), verified by `lake build MathLean.Erdos151.D5_PfaffianStructure` (exit code `0`, `4,000` build jobs), `0` forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `bv_decide`, `decide +native`, `debug.skipKernelTC`), and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all 8 headline theorems.
- **Applications to Erdős Problem #151:** Unconditional formal proof of `triangleTwoColorableLe3`, unconditional Erdős #151 for `n ≤ 22`, linear maximal-clique graphs, and `≤ 3` triangles per edge, plus the exact conditional frontier theorem `erdos_151_n40_or_n41_of_ramsey`.

---

## 2. Formal Definitions and Architecture

All definitions live under `MathLean.Erdos151` on Lean `4.37.1` and Mathlib `v4.37.1` (rev `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).

### 2.1 Core Graph-Theoretic and Topological Objects

- **Bipartite Graphs and Braces (`D1_GeneralBraces.lean`):** A finite simple bipartite graph is `BipGraph U W` with decidable adjacency `adj : U → W → Prop`. `BipGraph.IsBrace` requires `|U| = |W|` and `|N_G(S)| ≥ |S| + 2` for every nonempty `S ⊆ U` with `|S| + 2 ≤ |U|`. `D1` proves equivalence between `BipGraph.IsBrace` and Phase C's `IsCubicBrace` for cubic bipartite graphs admitting a strongly connected perfect matching (`isCubicBrace_of_isBrace`, `isBrace_of_isCubicBrace_of_stronglyConnected`), and `exists_pm_with_two_edges` (in `D5/BicBoth_Case7_Part2.lean`) proves that every brace with `4 ≤ |U|` is 2-extendable.
- **Matching-Independent Pfaffian Signings (`D1_GeneralBraces.lean`):** `IsBipartitePfaffianSigning G σ` requires every conformal `2k`-cycle (`k ≥ 2`) to have sign sum `≡ k + 1 (mod 2)`. `HasBipartitePfaffianSigning G` is proved equivalent (`hasBipartitePfaffianSigning_iff_hasPfaffianSigning`) to digraph Pfaffianity under any perfect matching `M : U ≃ W`.
- **Matching Minors (`D1_GeneralBraces.lean`):** `HasMatchingMinor H G` is an inductive relation with six constructors: bipartition-preserving isomorphism (`iso`), conformal subgraphs (`conformal`), atomic edge bisubdivision (`bisubdivide`), degree-2 bicontractions (`bicontractW`, `bicontractU`), and transitivity (`trans`). We prove Pfaffian monotonicity (`hasBipartitePfaffianSigning_of_matchingMinor`) and Little's `K_{3,3}` minor obstruction (`not_pfaffian_of_k33_minor`).
- **Combinatorial Sphere Maps (`D5/Base.lean`):** `SphereBipMap G` encodes a genus-0 embedding via a dart rotation permutation `σ : Equiv.Perm (Dart G)` (transitive on darts at each vertex), a finite face type `F` whose equivalence classes are orbits of `φ = σ * Dart.rev`, and Euler's identity `|U| + |W| + |F| = |E| + 2`. Every `SphereBipMap G` forgets directly to `PlanarBipMap G` (`D2`).
- **Four-Cuts, Trisectors, and 4-Sum Decompositions (`D2_FourSums.lean`, `D5/Base.lean`):** A `FourCut G` specifies four distinct cut vertices `{u₁, u₂} ⊆ U`, `{w₁, w₂} ⊆ W` separating `G` into two nonempty non-adjacent sides. A `Trisector G` refines this into three pairwise-nonadjacent nonempty sides `(Uᵢ, Wᵢ)` (`i = 1, 2, 3`) around `{u₁, u₂, w₁, w₂}`, inducing three smaller bipartite pieces `T.piece1`, `T.piece2`, `T.piece3`. Finally, `FourSumPiece G G_i` embeds a piece along a gluing 4-cycle with bidirectional adjacency preservation outside the gluing cycle (`map_ext_adj` and `map_ext_adj_inv`); `IsTwoFourSum` and `IsThreeFourSum` enforce exact vertex coverage, pairwise vertex intersection equal to the four gluing-cycle vertices, exact coverage of all non-gluing host edges by pairwise disjoint piece external edge sets (while allowing any subset of gluing-cycle edges to be deleted), and nontriviality of every piece. `FourSumBranch G C` is a full recursive tree rooted at a parent gluing 4-cycle `C`, with planar minimum-degree-`≥ 3` leaves in which `C` is a 4-face and internal nodes `step2` / `step3` retaining all two or three child branches; `FourSumDecomp G` is a root `planar`, `sum2`, or `sum3` decomposition into such branches.

### 2.2 Module Architecture and Exact Line Counts

![Figure 1: End-to-end proof architecture and dependency DAG of MathLean](figures/fig1_architecture.pdf)

*Figure 1.* End-to-end proof architecture and dependency DAG of `MathLean` (`32` modules, `128,823` lines). The core Pfaffian structure track (Phases D1–D5, left) establishes the unconditional Robertson–Seymour–Thomas / McCuaig structural dichotomy, which combines with the Erdős #151 reduction chain (Phases C1–C4e4, right) to close `triangleTwoColorableLe3` unconditionally and `erdos_151_n40_or_n41_of_ramsey` conditionally on explicit Ramsey bounds.

| Phase / Group | Module(s) | Lines |
| :--- | :--- | ---: |
| Core | `Basic.lean` | 1 |
| Erdős #151 Core | `Erdos151.lean` | 5,282 |
| C1: Seymour (1974) | `C1_Seymour.lean` | 733 |
| C2: Kruskal–Katona | `C2_KruskalKatona.lean` | 770 |
| C3: No Even Dicycle | `C3a_Digraph.lean`, `C3b_NoEvenCycle.lean` | 575 |
| C4a–C4d: Cubic Cuts & Heawood | `C4a_LeafContradiction.lean`–`C4d_HeawoodBrace.lean` | 2,651 |
| C4e1–C4e4: RST Reduction | `C4e1_PfaffianMinor.lean`–`C4e4_RSTReduction.lean` | 1,349 |
| D1: General Braces & Minors | `D1_GeneralBraces.lean` | 1,589 |
| D2: Planar Maps & 4-Sums | `D2_FourSums.lean` | 765 |
| D3: McCuaig Brace Generation | `D3_BraceGeneration.lean` | 10,438 |
| D4: Heawood Splitter Theorem | `D4_HeawoodSplitter.lean` | 11,450 |
| D5 Base & `hdel_strong` | `D5/Base.lean` | 21,428 |
| D5 Single Bicontraction (`hbicW`) | `D5/BicWCaseB_{Part1,Case3,H32,Close}.lean` | 26,049 |
| D5 Double Bicontraction: Case A | `D5/BicBoth_CaseA.lean` | 8,007 |
| D5 Double Bicontraction: Case 5 | `D5/BicBoth_Case5_Part{1,2,3}.lean` | 17,912 |
| D5 Double Bicontraction: Case 6 | `D5/BicBoth_Case6_Part{1,2}.lean` | 10,562 |
| D5 Double Bicontraction: Case 7 | `D5/BicBoth_Case7_Part{1,2}.lean` | 9,072 |
| D5 Top-Level Assembly | `D5_PfaffianStructure.lean` | 190 |
| **Total** | **32 modules** | **128,823** |

---

## 3. Proof Highlights Across Phases D1–D5

### 3.1 Phase D1: General Braces and Matching Minors
`D1_GeneralBraces.lean` proves matching-change invariance (`hasPfaffianSigning_of_matching_change`), Pfaffian monotonicity under `HasMatchingMinor`, and Little's `K_{3,3}` obstruction (`not_pfaffian_of_k33_minor`). During Phase D3, an explicit Heawood retraction (`heawood_retract_biwheel_four`) showed that retracting an edge of the 3-regular Heawood graph yields a brace isomorphic to `biwheel 4` (with a degree-4 vertex), proving bicontraction cannot be simulated purely by conformal subgraphs and bisubdivisions; adding explicit `bicontractW` and `bicontractU` constructors to `HasMatchingMinor` resolved this faithfully (`heawood_retract_hasMatchingMinor`).

### 3.2 Phase D2: Four-Sums and Disjoint `C_4` Inheritance
`D2_FourSums.lean` proves `minDegGeThree_of_isBrace`, the generalized Euler bound `f_4 ≥ 6` (`six_le_card_fourFaces_of_minDeg_ge_three`), and `exists_two_edge_disjoint_c4_of_fourSumDecomp`, establishing:
```
McCuaigGeneralPfaffianDecomposition
  → McCuaigPfaffianFourSumDecomposition
  → RSTCubicPfaffianBraceDichotomy
  → TriangleTwoColorableLe3
```

### 3.3 Phase D3: McCuaig (2001) Brace Generation
`D3_BraceGeneration.lean` (`10,438` lines) defines `bipartitePrism`, `mobiusLadder`, and `biwheel`, proves `not_pfaffian_mobiusLadder`, establishes Lovász–McCuaig tight-set uncrossing (`isTightSet_inter_and_union`) and removable-edge characterization (`isRemovableEdge_iff_no_blocking_tightSet`), and proves `mcCuaigThinEdgeDichotomy` uniformly for all `|U| ≥ 5` via Lucchesi–de Carvalho–Murty (2015) rank augmentation, yielding `exists_primitive_hasBraceRetract`.

### 3.4 Phase D4: The Heawood Splitter Theorem
`D4_HeawoodSplitter.lean` (`11,450` lines) proves `heawoodSplitterTheorem`: every Pfaffian brace containing `HeawoodGraph.toBipGraph` as a matching minor is isomorphic to `HeawoodGraph.toBipGraph`, combining `heawood_edge_transitive` with an exhaustive conformal-bisubdivision analysis.

### 3.5 Phase D5: Strong Pfaffian Retract Lifting
Phase D5 lifts the strengthened invariant `StrongPfaffianDichotomyAt G` (`Nonempty (SphereBipMap G) ∨ ∃ T : Trisector G, ∀ i, HasMatchingMinor T.piece_i G`) by well-founded induction on `braceMeasure`:

- **Discrete Jordan Curve Theorem (`D5/Base.lean`):** `ZMod 2` face-boundary homology proves `range_faceBdryMap_eq_cycleSpace` and `SphereBipMap.c4_facial_or_isSepC4`, showing every 4-cycle in a sphere-embedded brace is facial or separating (`FourCut.IsSepC4`).
- **Edge Deletion & Single Bicontraction:** `hdel_strong` (`D5/Base.lean`) and `hbicW_strong` (`D5/Base.lean` + `BicWCaseB_{Part1,Case3,H32,Close}.lean`, `26,049` lines) lift both trisectors and genus-0 rotation systems.
- **Double Bicontraction (`hbicBoth_strong`):**
  - **Case A (`BicBoth_CaseA.lean`, `8,007` lines):** Trisector lifting; formalization revealed that the naive pure-contradiction statement of `hcontra_bothCut_m3` is false, and refining it to return either a `K_{3,3}` contradiction or a lifted `Trisector G` closed Case A cleanly.
  - **Case 7 (`BicBoth_Case7_Part{1,2}.lean`, `9,072` lines):** Adjacent contracted vertices `x, y` in `SphereBipMap M` → `SphereBipMap G ∨ Trisector G`.
  - **Case 6 (`BicBoth_Case6_Part{1,2}.lean`, `10,562` lines):** Non-adjacent cofacing `x, y` → `Nonempty (SphereBipMap G)`.
  - **Case 5 (`BicBoth_Case5_Part{1,2,3}.lean`, `17,912` lines):** Non-adjacent non-cofacing `x, y` → `HasMatchingMinor HeawoodGraph.toBipGraph G`, contradicting `hnoH`.

![Figure 2: Brace retraction operations and Phase D5 lifting case tree](figures/fig2_d5_lifting.pdf)

*Figure 2.* Brace retraction operations and the Phase D5 strong Pfaffian lifting case tree. **(a)** The three retraction moves reducing `G` to a smaller brace `H`: edge deletion (`deleteEdge`), single bicontraction (`bicontractW`), and double bicontraction (`bicBothGraph`). **(b)** Decision tree of `hbicBoth_strong`, lifting `StrongPfaffianDichotomyAt H` back to `G` across Case A (trisector / 4-sum lifting) and Case B (genus-0 rotation-system lifting in Cases 7, 6, and 5, with Case 5 deriving a Heawood matching minor contradicting `hnoH`).

Combining all three branches in `D5_PfaffianStructure.lean` proves `strongPfaffianRetractLiftingStep` and `MathLean.Erdos151.D5.pfaffianBraceStructuralDichotomy` unconditionally.

![Figure 3: Verified Lean 4 codebase breakdown across all 32 modules](figures/fig3_codebase_breakdown.pdf)

*Figure 3.* Verified Lean 4 codebase breakdown across all `32` modules (`128,823` total lines, zero `sorry`, standard axioms only). Phase D5 accounts for `93,220` lines (`72.4%`), led by the double-bicontraction submodules and top-level assembly (`45,743` lines, `35.5%`), single bicontraction (`26,049` lines, `20.2%`), and the sphere-map homology foundation `D5/Base.lean` (`21,428` lines, `16.6%`).

---

## 4. Applications to Erdős Problem #151

Erdős Problem #151 (Erdős and Gallai; see Erdős 1988 and Erdős–Gallai–Tuza 1992) asks whether every `n`-vertex graph `G` satisfies `τ(G) ≤ n - H(n)`, where `τ(G)` (`cliqueTransversalNumber G`) is the clique transversal number and `H(n)` (`H n`) is the Ramsey triangle-free independence function.

- **C1–C4e4 + D5 Chain:** Seymour's (1974) 3-regular core (`C1`), Kruskal–Katona (`C2`), Hall + Thomassen digraph reduction (`C3`), cubic tight-cut sum-tree induction and Heawood uniqueness (`C4a`–`C4e4`), and `pfaffianBraceStructuralDichotomy` (`D5`) unconditionally prove **`MathLean.Erdos151.D5.triangleTwoColorableLe3`**.
- **Unconditional Erdős #151 Corollaries:**
  - `erdos_151_le_22`: `τ(G) ≤ n - H(n)` for all `n ≤ 22`.
  - Linear maximal-clique graphs and graphs with `≤ 2` triangles per edge.
  - Graphs with `≤ 3` triangles per edge (via `triangleTwoColorableLe3` + `erdos_151_of_edge_in_at_most_three_triangles`).
- **Conditional Frontier Dichotomy (`MathLean.Erdos151.D5.erdos_151_n40_or_n41_of_ramsey`):** Given explicit `Prop` hypotheses `KnownRamsey3BoundsUpTo39` and `H 41 ≤ 10`, Erdős #151 holds for `n = 40` or for `n = 41`.
- **Frontier Status and Open Scope:** Within this artifact, the verified frontier for `n ≥ 40` remains **partial** (`R(3, 10) ∈ {40, 41}` and `H(40) ∈ {9, 10}` are open, leaving residual clique-core cases `2 ≤ |S| ≤ 5` at `n = 41` if `H(40) = 9` and `2 ≤ |S| ≤ 6` at `n = 40` if `H(40) = 10`). Recent external partial results up to `n ≤ 46` and `n ≤ 52` have been reported on `erdosproblems.com/151` (Bloom, *Erdős Problems*, Problem #151; not independently verified here), while the general Erdős Problem #151 conjecture remains open.

---

## 5. Statement Audit, Verification Gate, and Disclosures

### 5.1 Statement Faithfulness Audit

Kernel verification guarantees logical validity relative to our formal definitions, not automatically faithfulness to the informal literature. We explicitly audit both:

- **Braces & Pfaffianity:** `BipGraph.IsBrace` (Hall-excess characterization) is proved equivalent in `D1` to `IsCubicBrace` for cubic bipartite graphs admitting a strongly connected perfect matching (`isCubicBrace_of_isBrace`, `isBrace_of_isCubicBrace_of_stronglyConnected`), and `exists_pm_with_two_edges` (in `D5/BicBoth_Case7_Part2.lean`) proves the forward implication that every brace with `4 ≤ |U|` is 2-extendable (the converse direction is not formalized); `HasBipartitePfaffianSigning` is proved equivalent to digraph Pfaffianity under every perfect matching.
- **Matching Minors with Explicit Bicontractions:** `HasMatchingMinor` includes six constructors—including explicit `bicontractW` and `bicontractU` steps alongside `iso`, `conformal`, `bisubdivide`, and `trans`—matching the standard matching-minor literature where bicontraction can increase maximum degree (witnessed by `heawood_retract_biwheel_four` and `heawood_retract_hasMatchingMinor`).
- **Combinatorial Planarity vs. Point-Set Topology:** `SphereBipMap` encodes genus-0 rotation systems with Euler's formula `|U| + |W| + |F| = |E| + 2`. For connected finite graphs, this is combinatorially equivalent to a 2-cell embedding in `S²`, though it is not linked to a point-set topological model of `ℝ²` or `S²` in Mathlib.
- **Explicit Ramsey Hypotheses & Open Scope of Erdős #151:** `erdos_151_n40_or_n41_of_ramsey` introduces zero axioms; all external Ramsey facts are explicit `Prop` fields in `KnownRamsey3BoundsUpTo39` (18 inequalities for `R(3, k)`, `k ≤ 9`, and `R(3, 10) ≥ 40`) plus `H 41 ≤ 10`. Within this artifact, the verified frontier for `n ≥ 40` remains partial; recent external partial results up to `n ≤ 46` and `n ≤ 52` have been reported on `erdosproblems.com/151` (Bloom, *Erdős Problems*, Problem #151; not independently verified here), while the general Erdős Problem #151 conjecture remains open.
- **4-Sum Definitions and Literature Comparison:** `IsTwoFourSum` matches the 2-part 4-sum of Robertson, Seymour, and Thomas (1999, §1, Theorem 1.3), and `IsThreeFourSum` matches the `n = 3` 4-cycle sum (trisum) of McCuaig (2004, §1, Main Theorem). Every internal node of `FourSumBranch` retains all child branches (`step2` / `step3`), and the standalone regression check `checks/FourSumRegression.lean`, run from the repository root with `lake env lean checks/FourSumRegression.lean`, verifies that `K_{n,n}` (`n ≥ 3`) admits no `FourSumDecomp`. Root decompositions use `planar` or `sum3`; inside `FourSumBranch G C`, a planar piece with non-facial separating `C` splits via `step2` (an RST 2-part 4-sum) to preserve the facial-leaf invariant, and nested `step3` nodes may glue along a 4-cycle distinct from `C` (permitted in both RST 1999 and McCuaig 2004). Three intentional scope notes: leaves store `PlanarBipMap` + `MinDegGeThree` rather than `IsBrace` (though the proof constructs every piece as a Pfaffian brace), centrality of `C` is not stored separately (automatic in braces with `|U| ≥ 4`), and only the forward ("only if") direction is formalized.
- **Scope of `McCuaigGeneralPfaffianDecomposition`:** Stated for all Pfaffian braces with `8 ≤ |U|` (since the Heawood graph has `|U| = 7`, every Pfaffian brace of order `≥ 8` is automatically Heawood-minor-free by `heawoodSplitterTheorem`).

### 5.2 Methodology and AI-Assistance Disclosure

The Lean 4 formalization in `MathLean` was developed using AI-assisted theorem proving under human mathematical direction, architecture design, and statement auditing. In accordance with formal-verification standards, **no** claim of mathematical correctness rests on AI-generated prose or informal reasoning: every theorem statement, definition, and proof term in the `128,823`-line codebase is independently machine-checked by the Lean 4 kernel (`v4.37.1`) with zero `sorry`, zero custom axioms, and strictly the three standard axioms `[propext, Classical.choice, Quot.sound]`. AI assistance was also used in drafting and editing the manuscript text and figures, with all mathematical claims, citations, and formal statements audited against the Lean 4 kernel and primary literature.

### 5.3 Verification Gate, Artifact Availability, and Reproducibility

- **Artifact Availability:** The complete Lean 4 artifact (`32` modules, `128,823` lines, Apache-2.0 license) is publicly available at <https://github.com/josgonhe/pfaffian-brace-lean4>; all `32` module SHA-256 digests are recorded in `STATUS.md`.
- **Local Verification Gate:** Under `leanprover/lean4:v4.37.1` and Mathlib `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`):
  1. `lake build MathLean.Erdos151.D5_PfaffianStructure` exits `0` (`4,000` jobs).
  2. Token scan across all `32` `.lean` files finds `0` forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `bv_decide`, `decide +native`, `debug.skipKernelTC`).
  3. `#print axioms` (via `lake env lean`) on all 8 headline theorems lists strictly `[propext, Classical.choice, Quot.sound]`.
  4. **Module manifest:** SHA-256 digests of all `32` modules are recorded in `STATUS.md`; all `17` non-4-sum pre-D5 modules (`Basic.lean`, `Erdos151.lean`, `C1`–`D1`, `D3`–`D4`) and all `13` Phase D5 lifting/assembly files remain unchanged relative to commit `8e4929e7`.

---

## 6. Related Work & References

1. T. F. Bloom. *Erdős Problems*, Problem #151. https://www.erdosproblems.com/151.
2. P. Erdős. *Problems and results in combinatorial analysis and graph theory.* Discrete Mathematics, 72(1–3):81–92, 1988. doi:10.1016/0012-365X(88)90196-3.
3. P. Erdős, T. Gallai, and Zs. Tuza. *Covering the cliques of a graph with vertices.* Discrete Mathematics, 108(1–3):279–289, 1992. doi:10.1016/0012-365X(92)90681-5.
4. G. Gonthier. *Formal proof—the four-color theorem.* Notices of the American Mathematical Society, 55(11):1382–1393, 2008. https://www.ams.org/notices/200811/tx081101382p.pdf.
5. T. Hales et al. *A formal proof of the Kepler conjecture.* Forum of Mathematics, Pi, 5:e2, 2017. doi:10.1017/fmp.2017.1.
6. C. H. C. Little. *A characterization of convertible (0,1)-matrices.* Journal of Combinatorial Theory, Series B, 18(3):187–208, 1975. doi:10.1016/0095-8956(75)90048-9.
7. C. L. Lucchesi, M. H. de Carvalho, and U. S. R. Murty. *Thin edges in braces.* The Electronic Journal of Combinatorics, 22(4):P4.14, 2015. doi:10.37236/4141.
8. The mathlib Community. *The Lean mathematical library.* In Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), pages 367–381. ACM, 2020. doi:10.1145/3372885.3373824.
9. W. McCuaig. *Brace generation.* Journal of Graph Theory, 38(3):124–169, 2001. doi:10.1002/jgt.1029.
10. W. McCuaig. *Pólya's permanent problem.* The Electronic Journal of Combinatorics, 11(1):R79, 2004. doi:10.37236/1832.
11. L. de Moura and S. Ullrich. *The Lean 4 theorem prover and programming language.* In Automated Deduction – CADE 28, pages 625–635. Springer, 2021. doi:10.1007/978-3-030-79876-5_37.
12. N. Robertson, P. D. Seymour, and R. Thomas. *Permanents, Pfaffian orientations, and even directed circuits.* Annals of Mathematics, 150(3):929–975, 1999. doi:10.2307/121059.
13. P. D. Seymour. *On the two-colouring of hypergraphs.* The Quarterly Journal of Mathematics, 25(1):303–311, 1974. doi:10.1093/qmath/25.1.303.
