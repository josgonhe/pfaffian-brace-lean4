module

public import MathLean.Erdos151.C4e3_SmallBraces

/-!
# Fase C, Bloque C4e-4: Reduction of HeawoodUniqueCubicBrace to RST / McCuaig (|U| ≥ 8)

Assembles C4e-1 (Little's K₃,₃ obstruction + two edge-disjoint C₄ exclusion),
C4e-2 (combinatorial planar cubic bipartite maps + Euler's f₄ ≥ 6 bound), and
C4e-3 (generalized Moore bound 7 ≤ |U| + uniqueness of HeawoodGraph at |U| = 7) to prove:
- heawoodUniqueCubicBrace_of_rst : RSTCubicPfaffianBraceDichotomy → HeawoodUniqueCubicBrace
- triangleTwoColorableLe3_of_rst : RSTCubicPfaffianBraceDichotomy → TriangleTwoColorableLe3
- erdos_151_n40_or_n41_of_ramsey_and_rst
-/

@[expose] public section

namespace MathLean.Erdos151.C4

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3

/-- **Exact Robertson–Seymour–Thomas (1999) / McCuaig (2004) structural dichotomy for cubic
Pfaffian braces of order ≥ 8 (explicit Prop, NEVER an axiom):**
Every Pfaffian cubic brace B with 8 ≤ |U| either admits a combinatorial planar map or contains
two edge-disjoint 4-cycles (arising from a 4-sum decomposition into planar leaves). -/
def RSTCubicPfaffianBraceDichotomy : Prop :=
  ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W),
    8 ≤ Fintype.card U →
    IsCubicBrace B →
    (∃ M : U ≃ W, (∀ u, B.adj u (M u)) ∧
      DigraphStronglyConnected (B.digraph M) ∧
      HasPfaffianSigning (B.digraph M)) →
    Nonempty (PlanarCubicBipMap B) ∨ (∃ C₁ C₂ : BipartiteC4 B, Disjoint C₁.edges C₂.edges)

/-- **Reduction of C4e (HeawoodUniqueCubicBrace) to RSTCubicPfaffianBraceDichotomy:**
All orders |U| ≤ 7 are completely closed by C4e-3 (seven_le_card_of_isC4FreeMinusOneVertex and
iso_heawood_of_card_eq_seven_of_isC4FreeMinusOneVertex), while orders |U| ≥ 8 reduce to
RSTCubicPfaffianBraceDichotomy via C4e-2 (not_isC4FreeMinusOneVertex_of_planar) and
C4e-1 (not_isC4FreeMinusOneVertex_of_two_edge_disjoint_c4). -/
theorem heawoodUniqueCubicBrace_of_rst (hrst : RSTCubicPfaffianBraceDichotomy) :
    HeawoodUniqueCubicBrace := by
  intro U W _ _ _ _ B _ hbrace hc4 hpf
  have hge7 : 7 ≤ Fintype.card U := seven_le_card_of_isC4FreeMinusOneVertex B hc4
  by_cases h7 : Fintype.card U = 7
  · exact iso_heawood_of_card_eq_seven_of_isC4FreeMinusOneVertex B h7 hc4
  · have hge8 : 8 ≤ Fintype.card U := by omega
    rcases hrst B hge8 hbrace hpf with hM | ⟨C₁, C₂, hdisj⟩
    · rcases hM with ⟨M⟩; exact (not_isC4FreeMinusOneVertex_of_planar M hc4).elim
    · exact (not_isC4FreeMinusOneVertex_of_two_edge_disjoint_c4 C₁ C₂ hdisj hc4).elim

/-- **Assembled C1–C4e4 theorem:**
RSTCubicPfaffianBraceDichotomy implies TriangleTwoColorableLe3. -/
theorem triangleTwoColorableLe3_of_rst (hrst : RSTCubicPfaffianBraceDichotomy) :
    TriangleTwoColorableLe3 :=
  triangleTwoColorableLe3_of_heawood_unique_brace (heawoodUniqueCubicBrace_of_rst hrst)

/-- **Direct Erdős #151 frontier corollary of C1–C4e4:**
Under the known Ramsey bounds up to 39, H(41) ≤ 10, and RSTCubicPfaffianBraceDichotomy,
Erdős #151 holds for n = 40 or for n = 41. -/
theorem erdos_151_n40_or_n41_of_ramsey_and_rst
    (hR : KnownRamsey3BoundsUpTo39) (h41 : H 41 ≤ 10)
    (hrst : RSTCubicPfaffianBraceDichotomy) :
    (∀ G : SimpleGraph (Fin 40), cliqueTransversalNumber G ≤ 40 - H 40) ∨
    (∀ G : SimpleGraph (Fin 41), cliqueTransversalNumber G ≤ 41 - H 41) :=
  erdos_151_n40_or_n41_of_ramsey_and_heawood_unique_brace hR h41
    (heawoodUniqueCubicBrace_of_rst hrst)

end MathLean.Erdos151.C4
