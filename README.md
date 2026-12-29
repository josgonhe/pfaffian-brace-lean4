# Formalizing the Pfaffian Brace Structure Theorem in Lean 4

A complete, self-contained **Lean 4 + Mathlib** formalization of the **Robertson–Seymour–Thomas (1999) / McCuaig (2004) Pfaffian Brace Structure Theorem** and its applications to **Erdős Problem #151**.

- **Toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib:** `v4.37.1` (rev `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Size:** `32` `.lean` modules, `128,823` total lines (`93,220` lines in Phase D5 alone)
- **Verification gate:** `lake build MathLean.Erdos151.D5_PfaffianStructure` exits `0` (`4,000` jobs), `0` `sorry` / forbidden tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all 8 headline theorems.

## Headline Verified Theorems (`MathLean.Erdos151.D5`)

All theorems below are unconditionally verified in Lean 4 (with zero custom axioms):

| Theorem | Summary |
| --- | --- |
| `hbicBoth_strong` | Double-bicontraction Pfaffian lifting step (Cases A, 5, 6, 7). |
| `strongPfaffianRetractLiftingStep` | Full lifting across all 3 McCuaig retraction branches (`hdel_strong`, `hbicW_strong`, `hbicBoth_strong`). |
| `pfaffianBraceStructuralDichotomy` | Robertson–Seymour–Thomas (1999) / McCuaig (2004): every Heawood-minor-free Pfaffian brace (`|U| ≥ 4`) is either planar (with every non-facial `C_4` separating) or admits a `Trisector` into three matching-minor pieces. |
| `mcCuaigGeneralPfaffianDecomposition` | Every Pfaffian brace (`|U| ≥ 8`) admits a full vertex- and edge-covering `FourSumDecomp` into planar min-degree-≥-3 leaves. |
| `mcCuaigPfaffianFourSumDecomposition` | Cubic specialization of the 4-sum decomposition (`|U| ≥ 8`). |
| `rstCubicPfaffianBraceDichotomy` | Every Pfaffian cubic brace (`|U| ≥ 8`) is planar or has two edge-disjoint 4-cycles. |
| `triangleTwoColorableLe3` | Every finite graph with `≤ 3` triangles per edge admits a red–blue edge-2-coloring with no monochromatic triangle. |
| `erdos_151_n40_or_n41_of_ramsey` | Conditional on explicit Ramsey hypotheses `KnownRamsey3BoundsUpTo39` and `H 41 ≤ 10`, Erdős #151 holds for `n = 40` or for `n = 41`. |

### Honest Status of Erdős Problem #151

- **Unconditionally verified in Lean 4:** `n ≤ 22` (`erdos_151_le_22`), linear maximal-clique graphs, `≤ 2` triangles per edge, and `≤ 3` triangles per edge (`triangleTwoColorableLe3` + `erdos_151_of_edge_in_at_most_three_triangles`).
- **Conditionally verified (explicit `Prop` Ramsey hypotheses, zero axioms):** `n ≤ 39`, `n = 40` if `H 40 ≤ 9`, `n = 41` if `H 40 = 10`, and `n = 40 ∨ n = 41` via `erdos_151_n40_or_n41_of_ramsey`.
- **Open:** General Erdős Problem #151 for `n ≥ 40` remains **PARTIAL / OPEN** (since `R(3, 10) ∈ {40, 41}` and `H(40) ∈ {9, 10}` are open).

## Repository Layout

- `MathLean/Erdos151.lean` — Core definitions (`H`, `cliqueTransversalNumber`, `erdos_151_statement`), unconditional `n ≤ 22`, and conditional reductions up to `n = 41`.
- `MathLean/Erdos151/C1_Seymour.lean` – `C4e4_RSTReduction.lean` — Seymour (1974) reduction, Kruskal–Katona bounds, no-even-dicycle bridge, punctured-Fano leaf contradiction, cubic bipartite cuts, Heawood uniqueness at `|U| = 7`, and reduction to `RSTCubicPfaffianBraceDichotomy`.
- `MathLean/Erdos151/D1_GeneralBraces.lean` – `D4_HeawoodSplitter.lean` — General bipartite braces, matching-independent Pfaffian signings, matching minors, Little's `K_{3,3}` obstruction, 4-sum decompositions, McCuaig (2001) brace generation, and the Heawood splitter theorem.
- `MathLean/Erdos151/D5_PfaffianStructure.lean` + `MathLean/Erdos151/D5/` (13 submodules) — Combinatorial sphere maps (`SphereBipMap`), discrete Jordan curve theorem for 4-cycles, and the complete lifting proofs (`hdel_strong`, `hbicW_strong`, `hbicBoth_strong`).
- `checks/FourSumRegression.lean` — Standalone regression check (not counted among the 32 modules) proving that no complete bipartite graph `K_{n,n}` with `n ≥ 3` admits a `FourSumDecomp`.
- `STATUS.md` — Full phase-by-phase verification log and 32-file SHA-256 manifest.
- `paper/` — Local paper drafts (`rst_mccuaig_pfaffian_lean4.tex` and `rst_mccuaig_pfaffian_lean4.md`).

## Public Repository

The source is publicly available at <https://github.com/josgonhe/pfaffian-brace-lean4> (Apache-2.0 license).

## Reproducing the Verification Gate Locally

```bash
# 1. Build the top-level D5 module (imports all C1–D5 dependencies)
lake build MathLean.Erdos151.D5_PfaffianStructure

# 2. Verify zero forbidden tokens across all 32 .lean files
rg -n '\b(sorry|admit|axiom|unsafe|implemented_by|opaque|native_decide|partial)\b' MathLean/

# 3. Verify standard axioms only on all 8 headline theorems
lake env lean --stdin <<'LEAN'
import MathLean.Erdos151.D5_PfaffianStructure
#print axioms MathLean.Erdos151.D5.BicBoth.hbicBoth_strong
#print axioms MathLean.Erdos151.D5.strongPfaffianRetractLiftingStep
#print axioms MathLean.Erdos151.D5.pfaffianBraceStructuralDichotomy
#print axioms MathLean.Erdos151.D5.mcCuaigGeneralPfaffianDecomposition
#print axioms MathLean.Erdos151.D5.mcCuaigPfaffianFourSumDecomposition
#print axioms MathLean.Erdos151.D5.rstCubicPfaffianBraceDichotomy
#print axioms MathLean.Erdos151.D5.triangleTwoColorableLe3
#print axioms MathLean.Erdos151.D5.erdos_151_n40_or_n41_of_ramsey
LEAN
```

After building, run the standalone 4-sum regression check from the repository root:

```bash
lake env lean checks/FourSumRegression.lean
```
