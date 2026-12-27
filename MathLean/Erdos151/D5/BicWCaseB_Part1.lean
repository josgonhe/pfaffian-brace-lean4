module

public import MathLean.Erdos151.D5.Base

@[expose] public section

-- === Merged from hbicw_caseB.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

/-! ## Part 1: Vertex expansion of a SphereBipMap and Planar Case B1 of hbicW_strong -/

section PlanarExpansion

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Transfer a SphereBipMap along an equality of adjacency predicates on the same vertex types. -/
noncomputable def SphereBipMap.castAdj {G₁ G₂ : BipGraph U W} (M : SphereBipMap G₁)
    (h : ∀ u w, G₁.adj u w ↔ G₂.adj u w) : SphereBipMap G₂ := by
  have heq : G₁ = G₂ := by
    cases G₁ with | mk adj₁ dec₁ =>
    cases G₂ with | mk adj₂ dec₂ =>
    have hfn : adj₁ = adj₂ := by
      funext u w; exact propext (h u w)
    subst hfn
    congr 1
    exact Subsingleton.elim _ _
  exact heq ▸ M

/-- Cyclic arc [d₁, d₂) under a permutation σ: reachable from d₁ without hitting d₂. -/
def inCyclicArc {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (d₁ d₂ x : α) : Prop :=
  ∃ k : ℕ, (σ^[k]) d₁ = x ∧ ∀ j ≤ k, (σ^[j]) d₁ ≠ d₂

lemma inCyclicArc_left {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {d₁ d₂ : α} (hne : d₁ ≠ d₂) :
    inCyclicArc σ d₁ d₂ d₁ :=
  ⟨0, rfl, fun j hj ↦ by
    have h0 : j = 0 := by omega
    rw [h0]; exact hne⟩

lemma not_inCyclicArc_right {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (d₁ d₂ : α) :
    ¬ inCyclicArc σ d₁ d₂ d₂ := by
  rintro ⟨k, hk, hav⟩
  exact hav k le_rfl hk

/-- Step closure of inCyclicArc: if x ∈ [d₁, d₂) and σ x ≠ d₂, then σ x ∈ [d₁, d₂). -/
lemma inCyclicArc_step {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {d₁ d₂ x : α} (hx : inCyclicArc σ d₁ d₂ x) (hne : σ x ≠ d₂) :
    inCyclicArc σ d₁ d₂ (σ x) := by
  rcases hx with ⟨k, rfl, hav⟩
  refine ⟨k + 1, Function.iterate_succ_apply' σ k d₁, fun j hj ↦ ?_⟩
  by_cases hjk : j ≤ k
  · exact hav j hjk
  · have : j = k + 1 := by omega
    subst this
    rw [Function.iterate_succ_apply']
    exact hne

/-- Partition of a σ-orbit by two distinct elements d₁ ≠ d₂ into [d₁, d₂) and [d₂, d₁). -/
lemma cyclicArc_partition {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {d₁ d₂ : α} (hne : d₁ ≠ d₂)
    (hd2 : ∃ k : ℕ, (σ^[k]) d₁ = d₂) (x : α) (hx : ∃ k : ℕ, (σ^[k]) d₁ = x) :
    (inCyclicArc σ d₁ d₂ x ∨ inCyclicArc σ d₂ d₁ x) ∧
    ¬ (inCyclicArc σ d₁ d₂ x ∧ inCyclicArc σ d₂ d₁ x) := by
  classical
  have hper_ex : ∃ p : ℕ, 0 < p ∧ (σ^[p]) d₁ = d₁ := by
    have : ¬ Function.Injective (fun m : ℕ ↦ (σ^[m]) d₁) :=
      fun hinj ↦ not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
    rw [Function.Injective] at this; push Not at this
    rcases this with ⟨a, b, hab, hne_ab⟩
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne_ab.symm (by omega)
    refine ⟨b - a, by omega, ?_⟩
    have h1 : (σ^[a]) ((σ^[b - a]) d₁) = (σ^[a]) d₁ := by
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hab]
    exact (σ ^ a).injective h1
  let p := Nat.find hper_ex
  have hp_pos : 0 < p := (Nat.find_spec hper_ex).1
  have hp_eq : (σ^[p]) d₁ = d₁ := (Nat.find_spec hper_ex).2
  have hp_min : ∀ m, 0 < m → m < p → (σ^[m]) d₁ ≠ d₁ := fun m hm1 hm2 heq ↦
    Nat.find_min hper_ex hm2 ⟨hm1, heq⟩
  have hmod : ∀ n : ℕ, (σ^[n]) d₁ = (σ^[n % p]) d₁ := by
    intro n
    have hq : ∀ q : ℕ, (σ^[q * p]) d₁ = d₁ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp_eq, ih]
    conv_lhs => rw [← Nat.div_add_mod n p, mul_comm, add_comm, Function.iterate_add_apply, hq]
  have hinj_mod : ∀ a b, a < p → b < p → (σ^[a]) d₁ = (σ^[b]) d₁ → a = b := by
    intro a b ha hb hab
    by_contra hne_ab
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne_ab) (by omega)
    have h1 : (σ^[a]) ((σ^[b - a]) d₁) = (σ^[a]) d₁ := by
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hab]
    exact hp_min (b - a) (by omega) (by omega) ((σ ^ a).injective h1)
  rcases hd2 with ⟨k2, hk2⟩
  set r2 := k2 % p
  have hr2_lt : r2 < p := Nat.mod_lt _ hp_pos
  have hr2_eq : (σ^[r2]) d₁ = d₂ := by rw [← hmod k2, hk2]
  have hr2_pos : 0 < r2 := by
    by_contra h0; push Not at h0
    have hr0 : r2 = 0 := by omega
    rw [hr0] at hr2_eq; exact hne hr2_eq
  rcases hx with ⟨kx, hkx⟩
  set rx := kx % p
  have hrx_lt : rx < p := Nat.mod_lt _ hp_pos
  have hrx_eq : (σ^[rx]) d₁ = x := by rw [← hmod kx, hkx]
  have harc1 : inCyclicArc σ d₁ d₂ x ↔ rx < r2 := by
    constructor
    · rintro ⟨k, hkx', hav⟩
      have hk_lt_r2 : k < r2 := by
        by_contra hge; push Not at hge
        exact hav r2 hge hr2_eq
      have hkeq : k = rx := hinj_mod k rx (by omega) hrx_lt (hkx'.trans hrx_eq.symm)
      omega
    · intro hlt
      refine ⟨rx, hrx_eq, fun j hj heq ↦ ?_⟩
      have := hinj_mod j r2 (by omega) hr2_lt (heq.trans hr2_eq.symm)
      omega
  have harc2 : inCyclicArc σ d₂ d₁ x ↔ r2 ≤ rx := by
    constructor
    · rintro ⟨k, hkx', hav⟩
      have hk_lt : k < p - r2 := by
        by_contra hge; push Not at hge
        apply hav (p - r2) hge
        rw [← hr2_eq, ← Function.iterate_add_apply, show p - r2 + r2 = p by omega, hp_eq]
      have heq1 : (σ^[k + r2]) d₁ = x := by
        rw [Function.iterate_add_apply, hr2_eq, hkx']
      have := hinj_mod (k + r2) rx (by omega) hrx_lt (heq1.trans hrx_eq.symm)
      omega
    · intro hge
      refine ⟨rx - r2, ?_, fun j hj heq ↦ ?_⟩
      · rw [← hr2_eq, ← Function.iterate_add_apply, show rx - r2 + r2 = rx by omega, hrx_eq]
      · rw [← hr2_eq, ← Function.iterate_add_apply] at heq
        have := hinj_mod (j + r2) 0 (by omega) hp_pos heq
        omega
  rw [harc1, harc2]
  omega

/-- Predecessor of d₂ in the σ-orbit lies in [d₁, d₂). -/
lemma inCyclicArc_symm_right {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {d₁ d₂ : α} (hne : d₁ ≠ d₂)
    (hd2 : ∃ k : ℕ, (σ^[k]) d₁ = d₂) :
    inCyclicArc σ d₁ d₂ (σ.symm d₂) := by
  have hmem : ∃ k : ℕ, (σ^[k]) d₁ = σ.symm d₂ := by
    rcases hd2 with ⟨k, hk⟩
    cases k with
    | zero => exact absurd hk hne
    | succ k =>
      refine ⟨k, ?_⟩
      rw [Function.iterate_succ_apply'] at hk
      exact (σ.symm_apply_eq.mpr hk.symm).symm
  rcases (cyclicArc_partition σ hne hd2 (σ.symm d₂) hmem).1 with h1 | h2
  · exact h1
  · exfalso
    rcases h2 with ⟨k, hk, hav⟩
    have hstep : (σ^[k + 1]) d₂ = d₂ := by
      rw [Function.iterate_succ_apply', hk, σ.apply_symm_apply]
    have hd1 : ∃ m : ℕ, (σ^[m]) d₂ = d₁ := by
      have hper : ∃ p : ℕ, 0 < p ∧ (σ^[p]) d₁ = d₁ := by
        have : ¬ Function.Injective (fun m : ℕ ↦ (σ^[m]) d₁) :=
          fun hinj ↦ not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
        rw [Function.Injective] at this; push Not at this
        rcases this with ⟨a, b, hab, hne_ab⟩
        wlog hlt : a < b generalizing a b
        · exact this b a hab.symm hne_ab.symm (by omega)
        refine ⟨b - a, by omega, ?_⟩
        have h1 : (σ^[a]) ((σ^[b - a]) d₁) = (σ^[a]) d₁ := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hab]
        exact (σ ^ a).injective h1
      rcases hper with ⟨p, hp, hpeq⟩
      rcases hd2 with ⟨r, hr⟩
      have hq : ∀ q : ℕ, (σ^[q * p]) d₁ = d₁ := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpeq, ih]
      refine ⟨(r + 1) * p - r, ?_⟩
      rw [← hr, ← Function.iterate_add_apply,
        show (r + 1) * p - r + r = (r + 1) * p by
          have : r + 1 ≤ (r + 1) * p := Nat.le_mul_of_pos_right _ hp; omega, hq]
    have hmod : ∀ n : ℕ, (σ^[n]) d₂ = (σ^[n % (k + 1)]) d₂ := by
      intro n
      have hq : ∀ q : ℕ, (σ^[q * (k + 1)]) d₂ = d₂ := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hstep, ih]
      conv_lhs => rw [← Nat.div_add_mod n (k + 1), mul_comm, add_comm, Function.iterate_add_apply, hq]
    rcases hd1 with ⟨m, hm⟩
    exact hav (m % (k + 1)) (Nat.lt_succ_iff.mp (Nat.mod_lt m (Nat.succ_pos k))) (by rw [← hmod, hm])

/-- Vertex expansion graph G_exp obtained from H by splitting v₁ into u₁ — w₀ — u₂
along cyclic arcs [d₁, d₂) (for u₂) and [d₂, d₁) (for u₁). -/
noncomputable def expandU_graph
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (d₁ d₂ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)) :
    BipGraph U W := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let wInArc2 : {w : W // w ≠ w₀} → Prop := fun w ↦
    ∃ (hadj : H.adj v₁ w), inCyclicArc M'.σ d₁ d₂ ⟨((v₁, w), false), hadj⟩
  exact
    { adj := fun u w ↦
        if hw : w = w₀ then u = u₁ ∨ u = u₂
        else if hu2 : u = u₂ then wInArc2 ⟨w, hw⟩
        else if u = u₁ then H.adj v₁ ⟨w, hw⟩ ∧ ¬ wInArc2 ⟨w, hw⟩
        else H.adj ⟨u, hu2⟩ ⟨w, hw⟩
      decAdj := inferInstance }

/-- Full SphereBipMap on expandU_graph, together with face identifications for the 4 new darts
and all lifted darts. -/
theorem exists_sphereBipMap_expandU
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (d₁ d₂ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd1_tail : d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd2_tail : d₂.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd12_ne : d₁ ≠ d₂) :
    ∃ (M : SphereBipMap (expandU_graph hdeg M' d₁ d₂))
      (f_emb : M'.F ≃ M.F),
      (∀ (d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)),
        ∃ d' : Dart (expandU_graph hdeg M' d₁ d₂),
          d'.1.1.2 = d.1.1.2.1 ∧ d'.1.2 = d.1.2 ∧
          (d.1.1.1 ≠ ⟨u₁, hdeg.1⟩ → d'.1.1.1 = d.1.1.1.1) ∧
          M.faceOf d' = f_emb (M'.faceOf d)) ∧
      (∃ e1p : Dart (expandU_graph hdeg M' d₁ d₂),
        e1p.head = Sum.inr w₀ ∧ M.faceOf e1p = f_emb (M'.faceOf d₁)) ∧
      (∃ e1m : Dart (expandU_graph hdeg M' d₁ d₂),
        e1m.head = Sum.inl u₁ ∧ M.faceOf e1m = f_emb (M'.faceOf d₂)) ∧
      (∃ dk : Dart (expandU_graph hdeg M' d₁ d₂),
        dk.head = Sum.inr (M'.σ.symm d₂).1.1.2.1 ∧ M.faceOf dk = f_emb (M'.faceOf d₂)) ∧
      (∀ d_w : Dart (expandU_graph hdeg M' d₁ d₂), d_w.head = Sum.inr w₀ →
        M.faceOf d_w = f_emb (M'.faceOf d₁) ∨ M.faceOf d_w = f_emb (M'.faceOf d₂)) := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let G_exp := expandU_graph hdeg M' d₁ d₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  have hu1_ne_u2 : u₁ ≠ u₂ := hdeg.1
  let wInArc2 : {w : W // w ≠ w₀} → Prop := fun w ↦
    ∃ (hadj : H.adj v₁ w), inCyclicArc M'.σ d₁ d₂ ⟨((v₁, w), false), hadj⟩
  have htail_v1 : ∀ d : Dart H, d.tail = Sum.inl v₁ → d.1.1.1 = v₁ ∧ d.1.2 = false := by
    intro d ht
    rcases d with ⟨⟨⟨u, w⟩, b⟩, hadj⟩
    cases b
    · simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at ht
      exact ⟨ht, rfl⟩
    · simp [Dart.tail] at ht
  have hd12_orb : ∃ k : ℕ, (M'.σ^[k]) d₁ = d₂ := M'.σ_trans d₁ d₂ (hd1_tail.trans hd2_tail.symm)
  have hd21_orb : ∃ k : ℕ, (M'.σ^[k]) d₂ = d₁ := M'.σ_trans d₂ d₁ (hd2_tail.trans hd1_tail.symm)
  let d_end1 : Dart H := M'.σ.symm d₁
  let d_end2 : Dart H := M'.σ.symm d₂
  have hd_end1_tail : d_end1.tail = Sum.inl v₁ := by
    have := M'.tail_σ d_end1; rw [M'.σ.apply_symm_apply] at this; exact this.symm.trans hd1_tail
  have hd_end2_tail : d_end2.tail = Sum.inl v₁ := by
    have := M'.tail_σ d_end2; rw [M'.σ.apply_symm_apply] at this; exact this.symm.trans hd2_tail
  have hd_end2_in2 : inCyclicArc M'.σ d₁ d₂ d_end2 := inCyclicArc_symm_right M'.σ hd12_ne hd12_orb
  have hd_end1_in1 : inCyclicArc M'.σ d₂ d₁ d_end1 := inCyclicArc_symm_right M'.σ hd12_ne.symm hd21_orb
  have hd_end1_not2 : ¬ inCyclicArc M'.σ d₁ d₂ d_end1 := fun h ↦
    (cyclicArc_partition M'.σ hd12_ne hd12_orb d_end1 (M'.σ_trans d₁ d_end1 (hd1_tail.trans hd_end1_tail.symm))).2 ⟨h, hd_end1_in1⟩
  have hd1_in2 : inCyclicArc M'.σ d₁ d₂ d₁ := inCyclicArc_left M'.σ hd12_ne
  have hd2_not2 : ¬ inCyclicArc M'.σ d₁ d₂ d₂ := not_inCyclicArc_right M'.σ d₁ d₂
  have hadj_w0 : ∀ u, G_exp.adj u w₀ ↔ u = u₁ ∨ u = u₂ := by
    intro u; simp [G_exp, expandU_graph]
  have hadj_u2 : ∀ w (hw : w ≠ w₀), G_exp.adj u₂ w ↔ wInArc2 ⟨w, hw⟩ := by
    intro w hw; simp [G_exp, expandU_graph, hw, wInArc2, H, v₁]
  have hadj_u1 : ∀ w (hw : w ≠ w₀), G_exp.adj u₁ w ↔ H.adj v₁ ⟨w, hw⟩ ∧ ¬ wInArc2 ⟨w, hw⟩ := by
    intro w hw; simp [G_exp, expandU_graph, hw, hu1_ne_u2, wInArc2, H, v₁]
  have hadj_other : ∀ u (hu1 : u ≠ u₁) (hu2 : u ≠ u₂) w (hw : w ≠ w₀),
      G_exp.adj u w ↔ H.adj ⟨u, hu2⟩ ⟨w, hw⟩ := by
    intro u hu1 hu2 w hw; simp [G_exp, expandU_graph, hw, hu1, hu2, H]
  let lift : Dart H → Dart G_exp := fun d ↦
    if h : d.1.1.1 = v₁ ∧ wInArc2 d.1.1.2 then
      ⟨((u₂, d.1.1.2.1), d.1.2), (hadj_u2 d.1.1.2.1 d.1.1.2.2).mpr h.2⟩
    else
      ⟨((d.1.1.1.1, d.1.1.2.1), d.1.2), by
        by_cases hu1 : d.1.1.1.1 = u₁
        · have hv1 : d.1.1.1 = v₁ := Subtype.ext hu1
          rw [hu1, hadj_u1 d.1.1.2.1 d.1.1.2.2]
          exact ⟨hv1 ▸ d.2, fun hw2 ↦ h ⟨hv1, hw2⟩⟩
        · rw [hadj_other d.1.1.1.1 hu1 d.1.1.1.2 d.1.1.2.1 d.1.1.2.2]
          exact d.2⟩
  let e1p : Dart G_exp := ⟨((u₁, w₀), false), (hadj_w0 u₁).mpr (Or.inl rfl)⟩
  let e1m : Dart G_exp := ⟨((u₁, w₀), true), (hadj_w0 u₁).mpr (Or.inl rfl)⟩
  let e2p : Dart G_exp := ⟨((u₂, w₀), false), (hadj_w0 u₂).mpr (Or.inr rfl)⟩
  let e2m : Dart G_exp := ⟨((u₂, w₀), true), (hadj_w0 u₂).mpr (Or.inr rfl)⟩
  have hlift_w : ∀ d : Dart H, (lift d).1.1.2 = d.1.1.2.1 := by
    intro d; dsimp only [lift]; split_ifs <;> rfl
  have hlift_dir : ∀ d : Dart H, (lift d).1.2 = d.1.2 := by
    intro d; dsimp only [lift]; split_ifs <;> rfl
  have hlift_ne_w0 : ∀ d : Dart H, (lift d).1.1.2 ≠ w₀ := by
    intro d; rw [hlift_w]; exact d.1.1.2.2
  have hlift_ne_e1p : ∀ d, lift d ≠ e1p := fun d h ↦ hlift_ne_w0 d (congrArg (fun x : Dart G_exp ↦ x.1.1.2) h)
  have hlift_ne_e1m : ∀ d, lift d ≠ e1m := fun d h ↦ hlift_ne_w0 d (congrArg (fun x : Dart G_exp ↦ x.1.1.2) h)
  have hlift_ne_e2p : ∀ d, lift d ≠ e2p := fun d h ↦ hlift_ne_w0 d (congrArg (fun x : Dart G_exp ↦ x.1.1.2) h)
  have hlift_ne_e2m : ∀ d, lift d ≠ e2m := fun d h ↦ hlift_ne_w0 d (congrArg (fun x : Dart G_exp ↦ x.1.1.2) h)
  have hlift_inj : Function.Injective lift := by
    intro a b hab
    have hw : a.1.1.2 = b.1.1.2 := Subtype.ext ((hlift_w a).symm.trans ((congrArg (fun x : Dart G_exp ↦ x.1.1.2) hab).trans (hlift_w b)))
    have hb : a.1.2 = b.1.2 := (hlift_dir a).symm.trans ((congrArg (fun x : Dart G_exp ↦ x.1.2) hab).trans (hlift_dir b))
    have hu_eq : (lift a).1.1.1 = (lift b).1.1.1 := congrArg (fun x : Dart G_exp ↦ x.1.1.1) hab
    dsimp only [lift] at hu_eq
    by_cases ha : a.1.1.1 = v₁ ∧ wInArc2 a.1.1.2 <;> by_cases hb' : b.1.1.1 = v₁ ∧ wInArc2 b.1.1.2
    · exact Subtype.ext (Prod.ext (Prod.ext (ha.1.trans hb'.1.symm) hw) hb)
    · simp only [ha, hb', ↓reduceDIte] at hu_eq; exact absurd hu_eq.symm b.1.1.1.2
    · simp only [ha, hb', ↓reduceDIte] at hu_eq; exact absurd hu_eq a.1.1.1.2
    · simp only [ha, hb', ↓reduceDIte] at hu_eq; exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext hu_eq) hw) hb)
  have hlift_rev : ∀ d : Dart H, Dart.rev (lift d) = lift (Dart.rev d) := by
    intro d; dsimp only [lift, Dart.rev]
    by_cases h : d.1.1.1 = v₁ ∧ wInArc2 d.1.1.2 <;> simp [h]
  have hdart_cases : ∀ d : Dart G_exp,
      d = e1p ∨ d = e1m ∨ d = e2p ∨ d = e2m ∨ ∃ a : Dart H, d = lift a := by
    intro d
    by_cases hw : d.1.1.2 = w₀
    · have hu := (hadj_w0 d.1.1.1).mp (hw ▸ d.2)
      rcases hu with hu1 | hu2 <;> cases hb : d.1.2
      · left; exact Subtype.ext (Prod.ext (Prod.ext hu1 hw) hb)
      · right; left; exact Subtype.ext (Prod.ext (Prod.ext hu1 hw) hb)
      · right; right; left; exact Subtype.ext (Prod.ext (Prod.ext hu2 hw) hb)
      · right; right; right; left; exact Subtype.ext (Prod.ext (Prod.ext hu2 hw) hb)
    · right; right; right; right
      by_cases hu2 : d.1.1.1 = u₂
      · have hwa : wInArc2 ⟨d.1.1.2, hw⟩ := (hadj_u2 d.1.1.2 hw).mp (hu2 ▸ d.2)
        refine ⟨⟨((v₁, ⟨d.1.1.2, hw⟩), d.1.2), hwa.1⟩, ?_⟩
        dsimp only [lift]
        rw [dif_pos ⟨rfl, hwa⟩]
        exact Subtype.ext (Prod.ext (Prod.ext hu2 rfl) rfl)
      · by_cases hu1 : d.1.1.1 = u₁
        · have hwa := (hadj_u1 d.1.1.2 hw).mp (hu1 ▸ d.2)
          refine ⟨⟨((v₁, ⟨d.1.1.2, hw⟩), d.1.2), hwa.1⟩, ?_⟩
          dsimp only [lift]
          rw [dif_neg (fun h ↦ hwa.2 h.2)]
          exact Subtype.ext (Prod.ext (Prod.ext hu1 rfl) rfl)
        · have hadjH : H.adj ⟨d.1.1.1, hu2⟩ ⟨d.1.1.2, hw⟩ :=
            (hadj_other d.1.1.1 hu1 hu2 d.1.1.2 hw).mp d.2
          refine ⟨⟨((⟨d.1.1.1, hu2⟩, ⟨d.1.1.2, hw⟩), d.1.2), hadjH⟩, ?_⟩
          dsimp only [lift]
          rw [dif_neg (fun h ↦ hu1 (congrArg Subtype.val h.1))]
  have hlift_tail : ∀ d : Dart H,
      (lift d).tail =
        if d.tail = Sum.inl v₁ ∧ wInArc2 d.1.1.2 then Sum.inl u₂
        else match d.tail with
          | Sum.inl u => Sum.inl u.1
          | Sum.inr w => Sum.inr w.1 := by
    intro d
    rcases d with ⟨⟨⟨u, w⟩, b⟩, hadj⟩
    cases b
    · dsimp only [lift, Dart.tail]; simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq]
      by_cases h : u = v₁ ∧ wInArc2 w <;> simp [h]
    · dsimp only [lift, Dart.tail]; simp only [↓reduceIte, Sum.inr_ne_inl, false_and]
      by_cases h : u = v₁ ∧ wInArc2 w <;> simp [h]
  let fσ : Dart G_exp → Dart G_exp := fun d ↦
    if d = e1m then e2m
    else if d = e2m then e1m
    else if d = e1p then lift d₂
    else if d = e2p then lift d₁
    else if d = lift d_end1 then e1p
    else if d = lift d_end2 then e2p
    else if h : ∃ a : Dart H, d = lift a then lift (M'.σ h.choose)
    else d
  have hfσ_e1m : fσ e1m = e2m := by simp [fσ]
  have hfσ_e2m : fσ e2m = e1m := by
    have hne : e2m ≠ e1m := fun h ↦ hu1_ne_u2 (congrArg (fun x : Dart G_exp ↦ x.1.1.1) h).symm
    simp [fσ, hne]
  have hfσ_e1p : fσ e1p = lift d₂ := by
    have h1 : e1p ≠ e1m := fun h ↦ by have := congrArg (fun x : Dart G_exp ↦ x.1.2) h; simp [e1p, e1m] at this
    have h2 : e1p ≠ e2m := fun h ↦ by have := congrArg (fun x : Dart G_exp ↦ x.1.2) h; simp [e1p, e2m] at this
    simp [fσ, h1, h2]
  have hfσ_e2p : fσ e2p = lift d₁ := by
    have h1 : e2p ≠ e1m := fun h ↦ by have := congrArg (fun x : Dart G_exp ↦ x.1.2) h; simp [e2p, e1m] at this
    have h2 : e2p ≠ e2m := fun h ↦ by have := congrArg (fun x : Dart G_exp ↦ x.1.2) h; simp [e2p, e2m] at this
    have h3 : e2p ≠ e1p := fun h ↦ hu1_ne_u2 (congrArg (fun x : Dart G_exp ↦ x.1.1.1) h).symm
    simp [fσ, h1, h2, h3]
  have hfσ_lift : ∀ a : Dart H, fσ (lift a) =
      if a = d_end1 then e1p
      else if a = d_end2 then e2p
      else lift (M'.σ a) := by
    intro a
    dsimp only [fσ]
    rw [if_neg (hlift_ne_e1m a), if_neg (hlift_ne_e2m a), if_neg (hlift_ne_e1p a), if_neg (hlift_ne_e2p a)]
    by_cases h1 : a = d_end1
    · rw [if_pos (congrArg lift h1), if_pos h1]
    · rw [if_neg (fun h ↦ h1 (hlift_inj h)), if_neg h1]
      by_cases h2 : a = d_end2
      · rw [if_pos (congrArg lift h2), if_pos h2]
      · rw [if_neg (fun h ↦ h2 (hlift_inj h)), if_neg h2]
        have hex : ∃ b : Dart H, lift a = lift b := ⟨a, rfl⟩
        rw [dif_pos hex]
        exact congrArg (fun x ↦ lift (M'.σ x)) (hlift_inj hex.choose_spec).symm
  have he1p_ne_e1m : e1p ≠ e1m := fun h ↦ by have := congrArg (fun x : Dart G_exp ↦ x.1.2) h; simp [e1p, e1m] at this
  have he1p_ne_e2p : e1p ≠ e2p := fun h ↦ hu1_ne_u2 (congrArg (fun x : Dart G_exp ↦ x.1.1.1) h)
  have he1p_ne_e2m : e1p ≠ e2m := fun h ↦ hu1_ne_u2 (congrArg (fun x : Dart G_exp ↦ x.1.1.1) h)
  have he1m_ne_e2p : e1m ≠ e2p := fun h ↦ hu1_ne_u2 (congrArg (fun x : Dart G_exp ↦ x.1.1.1) h)
  have he1m_ne_e2m : e1m ≠ e2m := fun h ↦ hu1_ne_u2 (congrArg (fun x : Dart G_exp ↦ x.1.1.1) h)
  have he2p_ne_e2m : e2p ≠ e2m := fun h ↦ by have := congrArg (fun x : Dart G_exp ↦ x.1.2) h; simp [e2p, e2m] at this
  have hfσ_inj : Function.Injective fσ := by
    intro x y hxy
    rcases hdart_cases x with rfl | rfl | rfl | rfl | ⟨a, rfl⟩ <;>
    rcases hdart_cases y with rfl | rfl | rfl | rfl | ⟨b, rfl⟩
    · rfl
    · rw [hfσ_e1p, hfσ_e1m] at hxy; exact absurd hxy (hlift_ne_e2m _)
    · rw [hfσ_e1p, hfσ_e2p] at hxy; exact absurd (hlift_inj hxy) hd12_ne.symm
    · rw [hfσ_e1p, hfσ_e2m] at hxy; exact absurd hxy (hlift_ne_e1m _)
    · rw [hfσ_e1p, hfσ_lift] at hxy
      split_ifs at hxy with hb1 hb2
      · exact absurd hxy (hlift_ne_e1p _)
      · exact absurd hxy (hlift_ne_e2p _)
      · exact absurd (M'.σ.symm_apply_eq.mpr (hlift_inj hxy)).symm hb2
    · rw [hfσ_e1m, hfσ_e1p] at hxy; exact absurd hxy.symm (hlift_ne_e2m _)
    · rfl
    · rw [hfσ_e1m, hfσ_e2p] at hxy; exact absurd hxy.symm (hlift_ne_e2m _)
    · rw [hfσ_e1m, hfσ_e2m] at hxy; exact absurd hxy he1m_ne_e2m.symm
    · rw [hfσ_e1m, hfσ_lift] at hxy
      split_ifs at hxy with hb1 hb2
      · exact absurd hxy he1p_ne_e2m.symm
      · exact absurd hxy he2p_ne_e2m.symm
      · exact absurd hxy.symm (hlift_ne_e2m _)
    · rw [hfσ_e2p, hfσ_e1p] at hxy; exact absurd (hlift_inj hxy) hd12_ne
    · rw [hfσ_e2p, hfσ_e1m] at hxy; exact absurd hxy (hlift_ne_e2m _)
    · rfl
    · rw [hfσ_e2p, hfσ_e2m] at hxy; exact absurd hxy (hlift_ne_e1m _)
    · rw [hfσ_e2p, hfσ_lift] at hxy
      split_ifs at hxy with hb1 hb2
      · exact absurd hxy (hlift_ne_e1p _)
      · exact absurd hxy (hlift_ne_e2p _)
      · exact absurd (M'.σ.symm_apply_eq.mpr (hlift_inj hxy)).symm hb1
    · rw [hfσ_e2m, hfσ_e1p] at hxy; exact absurd hxy.symm (hlift_ne_e1m _)
    · rw [hfσ_e2m, hfσ_e1m] at hxy; exact absurd hxy he1m_ne_e2m
    · rw [hfσ_e2m, hfσ_e2p] at hxy; exact absurd hxy.symm (hlift_ne_e1m _)
    · rfl
    · rw [hfσ_e2m, hfσ_lift] at hxy
      split_ifs at hxy with hb1 hb2
      · exact absurd hxy he1p_ne_e1m.symm
      · exact absurd hxy he1m_ne_e2p
      · exact absurd hxy.symm (hlift_ne_e1m _)
    · rw [hfσ_lift, hfσ_e1p] at hxy
      split_ifs at hxy with ha1 ha2
      · exact absurd hxy.symm (hlift_ne_e1p _)
      · exact absurd hxy.symm (hlift_ne_e2p _)
      · exact absurd (M'.σ.symm_apply_eq.mpr (hlift_inj hxy).symm).symm ha2
    · rw [hfσ_lift, hfσ_e1m] at hxy
      split_ifs at hxy with ha1 ha2
      · exact absurd hxy he1p_ne_e2m
      · exact absurd hxy he2p_ne_e2m
      · exact absurd hxy (hlift_ne_e2m _)
    · rw [hfσ_lift, hfσ_e2p] at hxy
      split_ifs at hxy with ha1 ha2
      · exact absurd hxy.symm (hlift_ne_e1p _)
      · exact absurd hxy.symm (hlift_ne_e2p _)
      · exact absurd (M'.σ.symm_apply_eq.mpr (hlift_inj hxy).symm).symm ha1
    · rw [hfσ_lift, hfσ_e2m] at hxy
      split_ifs at hxy with ha1 ha2
      · exact absurd hxy he1p_ne_e1m
      · exact absurd hxy he1m_ne_e2p.symm
      · exact absurd hxy (hlift_ne_e1m _)
    · rw [hfσ_lift, hfσ_lift] at hxy
      by_cases ha1 : a = d_end1
      · rw [if_pos ha1] at hxy
        by_cases hb1 : b = d_end1
        · exact congrArg lift (ha1.trans hb1.symm)
        · rw [if_neg hb1] at hxy
          by_cases hb2 : b = d_end2
          · rw [if_pos hb2] at hxy; exact absurd hxy he1p_ne_e2p
          · rw [if_neg hb2] at hxy; exact absurd hxy.symm (hlift_ne_e1p _)
      · rw [if_neg ha1] at hxy
        by_cases ha2 : a = d_end2
        · rw [if_pos ha2] at hxy
          by_cases hb1 : b = d_end1
          · rw [if_pos hb1] at hxy; exact absurd hxy he1p_ne_e2p.symm
          · rw [if_neg hb1] at hxy
            by_cases hb2 : b = d_end2
            · exact congrArg lift (ha2.trans hb2.symm)
            · rw [if_neg hb2] at hxy; exact absurd hxy.symm (hlift_ne_e2p _)
        · rw [if_neg ha2] at hxy
          by_cases hb1 : b = d_end1
          · rw [if_pos hb1] at hxy; exact absurd hxy (hlift_ne_e1p _)
          · rw [if_neg hb1] at hxy
            by_cases hb2 : b = d_end2
            · rw [if_pos hb2] at hxy; exact absurd hxy (hlift_ne_e2p _)
            · rw [if_neg hb2] at hxy; exact congrArg lift (M'.σ.injective (hlift_inj hxy))
  let σ' : Equiv.Perm (Dart G_exp) := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
  have hσ'_e1m : σ' e1m = e2m := hfσ_e1m
  have hσ'_e2m : σ' e2m = e1m := hfσ_e2m
  have hσ'_e1p : σ' e1p = lift d₂ := hfσ_e1p
  have hσ'_e2p : σ' e2p = lift d₁ := hfσ_e2p
  have hσ'_lift : ∀ a : Dart H, σ' (lift a) =
      if a = d_end1 then e1p
      else if a = d_end2 then e2p
      else lift (M'.σ a) := hfσ_lift
  have hwInArc2_iff : ∀ a : Dart H, a.tail = Sum.inl v₁ →
      (wInArc2 a.1.1.2 ↔ inCyclicArc M'.σ d₁ d₂ a) := by
    intro a ha
    rcases htail_v1 a ha with ⟨hu, hb⟩
    constructor
    · rintro ⟨hadj, harc⟩
      have heq : (⟨((v₁, a.1.1.2), false), hadj⟩ : Dart H) = a :=
        Subtype.ext (Prod.ext (Prod.ext hu.symm rfl) hb.symm)
      rwa [← heq]
    · intro harc
      refine ⟨hu ▸ a.2, ?_⟩
      have heq : (⟨((v₁, a.1.1.2), false), hu ▸ a.2⟩ : Dart H) = a :=
        Subtype.ext (Prod.ext (Prod.ext hu.symm rfl) hb.symm)
      rwa [heq]
  have htail_σ' : ∀ d : Dart G_exp, (σ' d).tail = d.tail := by
    intro d
    rcases hdart_cases d with rfl | rfl | rfl | rfl | ⟨a, rfl⟩
    · rw [hσ'_e1p, hlift_tail, hd2_tail]
      simp [hwInArc2_iff d₂ hd2_tail, hd2_not2, e1p, Dart.tail, v₁]
    · rw [hσ'_e1m]; rfl
    · rw [hσ'_e2p, hlift_tail, hd1_tail]
      simp [hwInArc2_iff d₁ hd1_tail, hd1_in2, e2p, Dart.tail, v₁]
    · rw [hσ'_e2m]; rfl
    · rw [hσ'_lift]
      split_ifs with h1 h2
      · subst h1
        rw [hlift_tail, hd_end1_tail]
        simp [hwInArc2_iff d_end1 hd_end1_tail, hd_end1_not2, e1p, Dart.tail, v₁]
      · subst h2
        rw [hlift_tail, hd_end2_tail]
        simp [hwInArc2_iff d_end2 hd_end2_tail, hd_end2_in2, e2p, Dart.tail]
      · rw [hlift_tail, hlift_tail, M'.tail_σ]
        by_cases htv : a.tail = Sum.inl v₁
        · have htv' : (M'.σ a).tail = Sum.inl v₁ := (M'.tail_σ a).trans htv
          simp only [hwInArc2_iff a htv, hwInArc2_iff (M'.σ a) htv']
          have hmem : ∃ k : ℕ, (M'.σ^[k]) d₁ = a := M'.σ_trans d₁ a (hd1_tail.trans htv.symm)
          have hmem' : ∃ k : ℕ, (M'.σ^[k]) d₁ = M'.σ a := M'.σ_trans d₁ (M'.σ a) (hd1_tail.trans htv'.symm)
          have hne_d1 : M'.σ a ≠ d₁ := fun h ↦ h1 (M'.σ.injective (h.trans (M'.σ.apply_symm_apply d₁).symm))
          have hne_d2 : M'.σ a ≠ d₂ := fun h ↦ h2 (M'.σ.injective (h.trans (M'.σ.apply_symm_apply d₂).symm))
          have hiff : inCyclicArc M'.σ d₁ d₂ (M'.σ a) ↔ inCyclicArc M'.σ d₁ d₂ a := by
            constructor
            · intro hma
              rcases (cyclicArc_partition M'.σ hd12_ne hd12_orb a hmem).1 with ha2 | ha1
              · exact ha2
              · exfalso
                have hma1 : inCyclicArc M'.σ d₂ d₁ (M'.σ a) := inCyclicArc_step M'.σ ha1 hne_d1
                exact (cyclicArc_partition M'.σ hd12_ne hd12_orb (M'.σ a) hmem').2 ⟨hma, hma1⟩
            · intro ha2
              exact inCyclicArc_step M'.σ ha2 hne_d2
          simp [htv, hiff]
        · simp [htv]
  have hσ'_trans : ∀ x y : Dart G_exp, x.tail = y.tail → ∃ k : ℕ, (σ'^[k]) x = y := by
    have hreach_arc2 : ∀ a : Dart H, a.tail = Sum.inl v₁ → inCyclicArc M'.σ d₁ d₂ a →
        ∃ k : ℕ, (σ'^[k]) (lift d₁) = lift a := by
      intro a _ ⟨k, hk, hav⟩
      suffices h : ∀ j ≤ k, (σ'^[j]) (lift d₁) = lift ((M'.σ^[j]) d₁) by
        exact ⟨k, (h k le_rfl).trans (congrArg lift hk)⟩
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), hσ'_lift]
        set b := (M'.σ^[j]) d₁
        have hb_ne_end2 : b ≠ d_end2 := fun heq ↦ by
          have : (M'.σ^[j + 1]) d₁ = d₂ := by
            rw [Function.iterate_succ_apply']; change M'.σ b = d₂; rw [heq, M'.σ.apply_symm_apply]
          exact hav (j + 1) hj this
        have hb_ne_end1 : b ≠ d_end1 := fun heq ↦ by
          have hb_in2 : inCyclicArc M'.σ d₁ d₂ b := ⟨j, rfl, fun r hr ↦ hav r (by omega)⟩
          exact hd_end1_not2 (heq ▸ hb_in2)
        simp [hb_ne_end1, hb_ne_end2]
    have hreach_arc1 : ∀ a : Dart H, a.tail = Sum.inl v₁ → inCyclicArc M'.σ d₂ d₁ a →
        ∃ k : ℕ, (σ'^[k]) (lift d₂) = lift a := by
      intro a _ ⟨k, hk, hav⟩
      suffices h : ∀ j ≤ k, (σ'^[j]) (lift d₂) = lift ((M'.σ^[j]) d₂) by
        exact ⟨k, (h k le_rfl).trans (congrArg lift hk)⟩
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), hσ'_lift]
        set b := (M'.σ^[j]) d₂
        have hb_ne_end1 : b ≠ d_end1 := fun heq ↦ by
          have : (M'.σ^[j + 1]) d₂ = d₁ := by
            rw [Function.iterate_succ_apply']; change M'.σ b = d₁; rw [heq, M'.σ.apply_symm_apply]
          exact hav (j + 1) hj this
        have hb_ne_end2 : b ≠ d_end2 := fun heq ↦ by
          have hb_in1 : inCyclicArc M'.σ d₂ d₁ b := ⟨j, rfl, fun r hr ↦ hav r (by omega)⟩
          have hmem : ∃ m, (M'.σ^[m]) d₁ = b := by
            rcases hd12_orb with ⟨m, hm⟩
            exact ⟨j + m, by rw [Function.iterate_add_apply, hm]⟩
          exact (cyclicArc_partition M'.σ hd12_ne hd12_orb b hmem).2 ⟨heq ▸ hd_end2_in2, hb_in1⟩
        simp [hb_ne_end1, hb_ne_end2]
    have hsymm : ∀ a b : Dart G_exp, (∃ k : ℕ, (σ'^[k]) a = b) → ∃ k : ℕ, (σ'^[k]) b = a := by
      intro a b ⟨k, hk⟩
      have hper : ∃ p : ℕ, 0 < p ∧ (σ'^[p]) a = a := by
        have : ¬ Function.Injective (fun m : ℕ ↦ (σ'^[m]) a) :=
          fun hinj ↦ not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
        rw [Function.Injective] at this; push Not at this
        rcases this with ⟨x, y, hxy, hne⟩
        wlog hlt : x < y generalizing x y
        · exact this y x hxy.symm hne.symm (by omega)
        refine ⟨y - x, by omega, ?_⟩
        have h1 : (σ'^[x]) ((σ'^[y - x]) a) = (σ'^[x]) a := by
          rw [← Function.iterate_add_apply, show x + (y - x) = y by omega, hxy]
        exact (σ' ^ x).injective h1
      rcases hper with ⟨p, hp, hpa⟩
      have hq : ∀ q : ℕ, (σ'^[q * p]) a = a := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
      refine ⟨k * p - k, ?_⟩
      rw [← hk, ← Function.iterate_add_apply,
        show k * p - k + k = k * p by have := Nat.le_mul_of_pos_right k hp; omega, hq]
    have htrans : ∀ a b c : Dart G_exp,
        (∃ k, (σ'^[k]) a = b) → (∃ k, (σ'^[k]) b = c) → ∃ k, (σ'^[k]) a = c := by
      rintro a b c ⟨k1, h1⟩ ⟨k2, h2⟩
      exact ⟨k2 + k1, by rw [Function.iterate_add_apply, h1, h2]⟩
    have hu2_reach : ∀ x : Dart G_exp, x.tail = Sum.inl u₂ → ∃ k, (σ'^[k]) e2p = x := by
      intro x hx
      rcases hdart_cases x with rfl | rfl | rfl | rfl | ⟨a, rfl⟩
      · simp [e1p, Dart.tail] at hx; exact absurd hx hu1_ne_u2
      · simp [e1m, Dart.tail] at hx
      · exact ⟨0, rfl⟩
      · simp [e2m, Dart.tail] at hx
      · rw [hlift_tail] at hx
        by_cases htv : a.tail = Sum.inl v₁ ∧ wInArc2 a.1.1.2
        · have harc2 : inCyclicArc M'.σ d₁ d₂ a := (hwInArc2_iff a htv.1).mp htv.2
          rcases hreach_arc2 a htv.1 harc2 with ⟨k, hk⟩
          exact ⟨k + 1, by rw [Function.iterate_succ_apply, hσ'_e2p, hk]⟩
        · rw [if_neg htv] at hx
          cases hta : a.tail with
          | inl u => rw [hta] at hx; simp at hx; exact absurd hx u.2
          | inr w => rw [hta] at hx; simp at hx
    have hu1_reach : ∀ x : Dart G_exp, x.tail = Sum.inl u₁ → ∃ k, (σ'^[k]) e1p = x := by
      intro x hx
      rcases hdart_cases x with rfl | rfl | rfl | rfl | ⟨a, rfl⟩
      · exact ⟨0, rfl⟩
      · simp [e1m, Dart.tail] at hx
      · simp [e2p, Dart.tail] at hx; exact absurd hx.symm hu1_ne_u2
      · simp [e2m, Dart.tail] at hx
      · rw [hlift_tail] at hx
        by_cases htv : a.tail = Sum.inl v₁ ∧ wInArc2 a.1.1.2
        · rw [if_pos htv] at hx; simp at hx; exact absurd hx.symm hu1_ne_u2
        · rw [if_neg htv] at hx
          cases hta : a.tail with
          | inl u =>
            rw [hta] at hx; simp only [Sum.inl.injEq] at hx
            have huv : u = v₁ := Subtype.ext hx
            rw [huv] at hta
            have hnot2 : ¬ inCyclicArc M'.σ d₁ d₂ a := fun h ↦ htv ⟨hta, (hwInArc2_iff a hta).mpr h⟩
            have hmem : ∃ m, (M'.σ^[m]) d₁ = a := M'.σ_trans d₁ a (hd1_tail.trans hta.symm)
            have harc1 : inCyclicArc M'.σ d₂ d₁ a :=
              (cyclicArc_partition M'.σ hd12_ne hd12_orb a hmem).1.resolve_left hnot2
            rcases hreach_arc1 a hta harc1 with ⟨k, hk⟩
            exact ⟨k + 1, by rw [Function.iterate_succ_apply, hσ'_e1p, hk]⟩
          | inr w => rw [hta] at hx; simp at hx
    have hw0_reach : ∀ x : Dart G_exp, x.tail = Sum.inr w₀ → ∃ k, (σ'^[k]) e1m = x := by
      intro x hx
      rcases hdart_cases x with rfl | rfl | rfl | rfl | ⟨a, rfl⟩
      · simp [e1p, Dart.tail] at hx
      · exact ⟨0, rfl⟩
      · simp [e2p, Dart.tail] at hx
      · exact ⟨1, hσ'_e1m⟩
      · rw [hlift_tail] at hx
        by_cases htv : a.tail = Sum.inl v₁ ∧ wInArc2 a.1.1.2
        · rw [if_pos htv] at hx; simp at hx
        · rw [if_neg htv] at hx
          cases hta : a.tail with
          | inl u => rw [hta] at hx; simp at hx
          | inr w => rw [hta] at hx; simp at hx; exact absurd hx w.2
    intro x y hxy
    by_cases h1 : x.tail = Sum.inl u₁
    · exact htrans x e1p y (hsymm _ _ (hu1_reach x h1)) (hu1_reach y (hxy.symm.trans h1))
    · by_cases h2 : x.tail = Sum.inl u₂
      · exact htrans x e2p y (hsymm _ _ (hu2_reach x h2)) (hu2_reach y (hxy.symm.trans h2))
      · by_cases h3 : x.tail = Sum.inr w₀
        · exact htrans x e1m y (hsymm _ _ (hw0_reach x h3)) (hw0_reach y (hxy.symm.trans h3))
        · have hx_lift : ∃ a : Dart H, x = lift a ∧ a.tail ≠ Sum.inl v₁ := by
            rcases hdart_cases x with rfl | rfl | rfl | rfl | ⟨a, rfl⟩
            · exact absurd rfl h1
            · exact absurd rfl h3
            · exact absurd rfl h2
            · exact absurd rfl h3
            · refine ⟨a, rfl, fun htv ↦ ?_⟩
              rw [hlift_tail] at h1 h2
              by_cases hw2 : wInArc2 a.1.1.2
              · simp [htv, hw2] at h2
              · simp [htv, hw2, v₁] at h1
          have hy_lift : ∃ b : Dart H, y = lift b ∧ b.tail ≠ Sum.inl v₁ := by
            rcases hdart_cases y with rfl | rfl | rfl | rfl | ⟨b, rfl⟩
            · exact absurd hxy h1
            · exact absurd hxy h3
            · exact absurd hxy h2
            · exact absurd hxy h3
            · refine ⟨b, rfl, fun htv ↦ ?_⟩
              rw [hlift_tail] at hxy
              by_cases hw2 : wInArc2 b.1.1.2
              · simp [htv, hw2] at hxy; exact h2 hxy
              · simp [htv, hw2, v₁] at hxy; exact h1 hxy
          rcases hx_lift with ⟨a, rfl, ha_ne⟩
          rcases hy_lift with ⟨b, rfl, hb_ne⟩
          have hab_tail : a.tail = b.tail := by
            rw [hlift_tail, hlift_tail] at hxy
            rw [if_neg (fun h ↦ ha_ne h.1), if_neg (fun h ↦ hb_ne h.1)] at hxy
            cases ha : a.tail <;> cases hb : b.tail <;> rw [ha, hb] at hxy <;> simp at hxy
            · exact congrArg Sum.inl (Subtype.ext hxy)
            · exact congrArg Sum.inr (Subtype.ext hxy)
          rcases M'.σ_trans a b hab_tail with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          suffices h : ∀ j : ℕ, (σ'^[j]) (lift a) = lift ((M'.σ^[j]) a) by
            rw [h k, hk]
          intro j; induction j with
          | zero => rfl
          | succ j ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hσ'_lift]
            have htail_j : ((M'.σ^[j]) a).tail ≠ Sum.inl v₁ := by
              have hinv : ∀ m, ((M'.σ^[m]) a).tail = a.tail := fun m ↦ by
                induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', M'.tail_σ, ihm]
              rw [hinv j]; exact ha_ne
            have hne1 : (M'.σ^[j]) a ≠ d_end1 := fun heq ↦ htail_j (heq ▸ hd_end1_tail)
            have hne2 : (M'.σ^[j]) a ≠ d_end2 := fun heq ↦ htail_j (heq ▸ hd_end2_tail)
            simp [hne1, hne2]
  let φ' : Equiv.Perm (Dart G_exp) := σ' * Dart.rev
  have hφ'_e1p : φ' e1p = e2m := by
    change σ' (Dart.rev e1p) = e2m; exact hσ'_e1m
  have hφ'_e2m : φ' e2m = lift d₁ := by
    change σ' (Dart.rev e2m) = lift d₁; exact hσ'_e2p
  have hφ'_e2p : φ' e2p = e1m := by
    change σ' (Dart.rev e2p) = e1m; exact hσ'_e2m
  have hφ'_e1m : φ' e1m = lift d₂ := by
    change σ' (Dart.rev e1m) = lift d₂; exact hσ'_e1p
  have hφ'_lift : ∀ a : Dart H, φ' (lift a) =
      if a = Dart.rev d_end1 then e1p
      else if a = Dart.rev d_end2 then e2p
      else lift (M'.φ a) := by
    intro a
    change σ' (Dart.rev (lift a)) = _
    rw [hlift_rev, hσ'_lift]
    by_cases h1 : a = Dart.rev d_end1
    · rw [if_pos h1, h1, Dart.rev_rev, if_pos rfl]
    · rw [if_neg h1, if_neg (fun h ↦ h1 (by rw [← h, Dart.rev_rev]))]
      by_cases h2 : a = Dart.rev d_end2
      · rw [if_pos h2, h2, Dart.rev_rev, if_pos rfl]
      · rw [if_neg h2, if_neg (fun h ↦ h2 (by rw [← h, Dart.rev_rev]))]
        rfl
  have hMφ_end1 : M'.φ (Dart.rev d_end1) = d₁ := by
    change M'.σ (Dart.rev (Dart.rev d_end1)) = d₁; rw [Dart.rev_rev]; exact M'.σ.apply_symm_apply d₁
  have hMφ_end2 : M'.φ (Dart.rev d_end2) = d₂ := by
    change M'.σ (Dart.rev (Dart.rev d_end2)) = d₂; rw [Dart.rev_rev]; exact M'.σ.apply_symm_apply d₂
  have hφ'_step : ∀ a : Dart H, ∃ k : ℕ, (φ'^[k]) (lift a) = lift (M'.φ a) := by
    intro a
    by_cases h1 : a = Dart.rev d_end1
    · refine ⟨3, ?_⟩
      change φ' (φ' (φ' (lift a))) = lift (M'.φ a)
      rw [hφ'_lift, if_pos h1, hφ'_e1p, hφ'_e2m, h1, hMφ_end1]
    · by_cases h2 : a = Dart.rev d_end2
      · refine ⟨3, ?_⟩
        change φ' (φ' (φ' (lift a))) = lift (M'.φ a)
        rw [hφ'_lift, if_neg h1, if_pos h2, hφ'_e2p, hφ'_e1m, h2, hMφ_end2]
      · refine ⟨1, ?_⟩
        change φ' (lift a) = lift (M'.φ a)
        rw [hφ'_lift, if_neg h1, if_neg h2]
  have hφ'_iter : ∀ (k : ℕ) (a : Dart H), ∃ m : ℕ, (φ'^[m]) (lift a) = lift ((M'.φ^[k]) a) := by
    intro k; induction k with
    | zero => intro a; exact ⟨0, rfl⟩
    | succ k ih =>
      intro a
      rcases ih a with ⟨m1, hm1⟩
      rcases hφ'_step ((M'.φ^[k]) a) with ⟨m2, hm2⟩
      exact ⟨m2 + m1, by rw [Function.iterate_add_apply, hm1, hm2, Function.iterate_succ_apply']⟩
  let faceOf' : Dart G_exp → M'.F := fun d ↦
    if d = e1p ∨ d = e2m then M'.faceOf d₁
    else if d = e2p ∨ d = e1m then M'.faceOf d₂
    else if h : ∃ a : Dart H, d = lift a then M'.faceOf h.choose
    else M'.faceOf d₁
  have hface_e1p : faceOf' e1p = M'.faceOf d₁ := by simp [faceOf']
  have hface_e2m : faceOf' e2m = M'.faceOf d₁ := by simp [faceOf']
  have hface_e2p : faceOf' e2p = M'.faceOf d₂ := by
    simp [faceOf', he1p_ne_e2p.symm, he2p_ne_e2m]
  have hface_e1m : faceOf' e1m = M'.faceOf d₂ := by
    simp [faceOf', he1p_ne_e1m.symm, he1m_ne_e2m]
  have hface_lift : ∀ a : Dart H, faceOf' (lift a) = M'.faceOf a := by
    intro a
    dsimp only [faceOf']
    rw [if_neg (by push Not; exact ⟨hlift_ne_e1p a, hlift_ne_e2m a⟩)]
    rw [if_neg (by push Not; exact ⟨hlift_ne_e2p a, hlift_ne_e1m a⟩)]
    have hex : ∃ b : Dart H, lift a = lift b := ⟨a, rfl⟩
    rw [dif_pos hex]
    exact congrArg M'.faceOf (hlift_inj hex.choose_spec).symm
  have hface_φ' : ∀ d : Dart G_exp, faceOf' (φ' d) = faceOf' d := by
    intro d
    rcases hdart_cases d with rfl | rfl | rfl | rfl | ⟨a, rfl⟩
    · rw [hφ'_e1p, hface_e2m, hface_e1p]
    · rw [hφ'_e1m, hface_lift, hface_e1m]
    · rw [hφ'_e2p, hface_e1m, hface_e2p]
    · rw [hφ'_e2m, hface_lift, hface_e2m]
    · rw [hφ'_lift]
      split_ifs with h1 h2
      · rw [hface_e1p, hface_lift, h1, ← hMφ_end1, M'.faceOf_φ]
      · rw [hface_e2p, hface_lift, h2, ← hMφ_end2, M'.faceOf_φ]
      · rw [hface_lift, hface_lift, M'.faceOf_φ]
  have hface_φ'_iter : ∀ (k : ℕ) (d : Dart G_exp), faceOf' ((φ'^[k]) d) = faceOf' d := by
    intro k; induction k with
    | zero => intro d; rfl
    | succ k ih => intro d; rw [Function.iterate_succ_apply', hface_φ', ih]
  have hsymm_φ : ∀ x y : Dart G_exp, (∃ k, (φ'^[k]) x = y) → ∃ k, (φ'^[k]) y = x := by
    intro a b ⟨k, hk⟩
    have hper : ∃ p : ℕ, 0 < p ∧ (φ'^[p]) a = a := by
      have : ¬ Function.Injective (fun m : ℕ ↦ (φ'^[m]) a) :=
        fun hinj ↦ not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
      rw [Function.Injective] at this; push Not at this
      rcases this with ⟨x, y, hxy, hne⟩
      wlog hlt : x < y generalizing x y
      · exact this y x hxy.symm hne.symm (by omega)
      refine ⟨y - x, by omega, ?_⟩
      have h1 : (φ'^[x]) ((φ'^[y - x]) a) = (φ'^[x]) a := by
        rw [← Function.iterate_add_apply, show x + (y - x) = y by omega, hxy]
      exact (φ' ^ x).injective h1
    rcases hper with ⟨p, hp, hpa⟩
    have hq : ∀ q : ℕ, (φ'^[q * p]) a = a := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
    refine ⟨k * p - k, ?_⟩
    rw [← hk, ← Function.iterate_add_apply,
      show k * p - k + k = k * p by have := Nat.le_mul_of_pos_right k hp; omega, hq]
  have htrans_φ : ∀ a b c : Dart G_exp,
      (∃ k, (φ'^[k]) a = b) → (∃ k, (φ'^[k]) b = c) → ∃ k, (φ'^[k]) a = c := by
    rintro a b c ⟨k1, h1⟩ ⟨k2, h2⟩
    exact ⟨k2 + k1, by rw [Function.iterate_add_apply, h1, h2]⟩
  have hrep : ∀ d : Dart G_exp, ∃ a : Dart H,
      (∃ k, (φ'^[k]) d = lift a) ∧ faceOf' d = M'.faceOf a := by
    intro d
    rcases hdart_cases d with rfl | rfl | rfl | rfl | ⟨a, rfl⟩
    · exact ⟨d₁, ⟨2, by change φ' (φ' e1p) = lift d₁; rw [hφ'_e1p, hφ'_e2m]⟩, hface_e1p⟩
    · exact ⟨d₂, ⟨1, hφ'_e1m⟩, hface_e1m⟩
    · exact ⟨d₂, ⟨2, by change φ' (φ' e2p) = lift d₂; rw [hφ'_e2p, hφ'_e1m]⟩, hface_e2p⟩
    · exact ⟨d₁, ⟨1, hφ'_e2m⟩, hface_e2m⟩
    · exact ⟨a, ⟨0, rfl⟩, hface_lift a⟩
  have hface_eq_iff : ∀ x y : Dart G_exp, faceOf' x = faceOf' y ↔ ∃ k : ℕ, (φ'^[k]) x = y := by
    intro x y
    constructor
    · intro hfeq
      rcases hrep x with ⟨a, hxa, hfa⟩
      rcases hrep y with ⟨b, hyb, hfb⟩
      have hab : M'.faceOf a = M'.faceOf b := hfa.symm.trans (hfeq.trans hfb)
      rcases (M'.faceOf_eq_iff a b).mp hab with ⟨k, hk⟩
      rcases hφ'_iter k a with ⟨m, hm⟩
      change (M'.φ^[k]) a = b at hk
      rw [hk] at hm
      exact htrans_φ x (lift a) y hxa (htrans_φ (lift a) (lift b) y ⟨m, hm⟩ (hsymm_φ _ _ hyb))
    · rintro ⟨k, rfl⟩
      exact (hface_φ'_iter k x).symm
  have hface_surj : Function.Surjective faceOf' := by
    intro f
    rcases M'.faceOf_surj f with ⟨a, rfl⟩
    exact ⟨lift a, hface_lift a⟩
  have hedge_card : (edgeFinset G_exp).card = (edgeFinset H).card + 2 := by
    have hce1 : Fintype.card (SphereMap.Edge G_exp) = (edgeFinset G_exp).card := by
      let := G_exp.decAdj; rw [Fintype.card_subtype]; rfl
    have hce2 : Fintype.card (SphereMap.Edge H) = (edgeFinset H).card := by
      let := H.decAdj; rw [Fintype.card_subtype]; rfl
    rw [← hce1, ← hce2]
    let e_to : SphereMap.Edge H ⊕ Bool → SphereMap.Edge G_exp := fun x ↦
      match x with
      | Sum.inl e =>
        if h : e.1.1 = v₁ ∧ wInArc2 e.1.2 then
          ⟨(u₂, e.1.2.1), (hadj_u2 e.1.2.1 e.1.2.2).mpr h.2⟩
        else
          ⟨(e.1.1.1, e.1.2.1), by
            by_cases hu1 : e.1.1.1 = u₁
            · have hv1 : e.1.1 = v₁ := Subtype.ext hu1
              rw [hu1, hadj_u1 e.1.2.1 e.1.2.2]
              exact ⟨hv1 ▸ e.2, fun hw2 ↦ h ⟨hv1, hw2⟩⟩
            · rw [hadj_other e.1.1.1 hu1 e.1.1.2 e.1.2.1 e.1.2.2]; exact e.2⟩
      | Sum.inr false => ⟨(u₁, w₀), (hadj_w0 u₁).mpr (Or.inl rfl)⟩
      | Sum.inr true => ⟨(u₂, w₀), (hadj_w0 u₂).mpr (Or.inr rfl)⟩
    have he_inj : Function.Injective e_to := by
      intro x y hxy
      rcases x with e1 | b1 <;> rcases y with e2 | b2
      · have hw : e1.1.2 = e2.1.2 := by
          have := congrArg (fun z : SphereMap.Edge G_exp ↦ z.1.2) hxy
          dsimp only [e_to] at this
          by_cases h1 : e1.1.1 = v₁ ∧ wInArc2 e1.1.2 <;> by_cases h2 : e2.1.1 = v₁ ∧ wInArc2 e2.1.2 <;>
            simp only [h1, h2, ↓reduceDIte] at this <;> exact Subtype.ext this
        have hu := congrArg (fun z : SphereMap.Edge G_exp ↦ z.1.1) hxy
        dsimp only [e_to] at hu
        by_cases h1 : e1.1.1 = v₁ ∧ wInArc2 e1.1.2 <;> by_cases h2 : e2.1.1 = v₁ ∧ wInArc2 e2.1.2
        · exact congrArg Sum.inl (Subtype.ext (Prod.ext (h1.1.trans h2.1.symm) hw))
        · simp only [h1, h2, ↓reduceDIte] at hu; exact absurd hu.symm e2.1.1.2
        · simp only [h1, h2, ↓reduceDIte] at hu; exact absurd hu e1.1.1.2
        · simp only [h1, h2, ↓reduceDIte] at hu; exact congrArg Sum.inl (Subtype.ext (Prod.ext (Subtype.ext hu) hw))
      · have := congrArg (fun z : SphereMap.Edge G_exp ↦ z.1.2) hxy
        dsimp only [e_to] at this; cases b2 <;> split_ifs at this <;> exact absurd this e1.1.2.2
      · have := congrArg (fun z : SphereMap.Edge G_exp ↦ z.1.2) hxy
        dsimp only [e_to] at this; cases b1 <;> split_ifs at this <;> exact absurd this.symm e2.1.2.2
      · cases b1 <;> cases b2
        · rfl
        · exact absurd (congrArg (fun z : SphereMap.Edge G_exp ↦ z.1.1) hxy) hu1_ne_u2
        · exact absurd (congrArg (fun z : SphereMap.Edge G_exp ↦ z.1.1) hxy).symm hu1_ne_u2
        · rfl
    have he_surj : Function.Surjective e_to := by
      intro e
      by_cases hw : e.1.2 = w₀
      · rcases (hadj_w0 e.1.1).mp (hw ▸ e.2) with hu1 | hu2
        · exact ⟨Sum.inr false, Subtype.ext (Prod.ext hu1.symm hw.symm)⟩
        · exact ⟨Sum.inr true, Subtype.ext (Prod.ext hu2.symm hw.symm)⟩
      · by_cases hu2 : e.1.1 = u₂
        · have hwa := (hadj_u2 e.1.2 hw).mp (hu2 ▸ e.2)
          refine ⟨Sum.inl ⟨(v₁, ⟨e.1.2, hw⟩), hwa.1⟩, ?_⟩
          dsimp only [e_to]; rw [dif_pos ⟨rfl, hwa⟩]; exact Subtype.ext (Prod.ext hu2.symm rfl)
        · by_cases hu1 : e.1.1 = u₁
          · have hwa := (hadj_u1 e.1.2 hw).mp (hu1 ▸ e.2)
            refine ⟨Sum.inl ⟨(v₁, ⟨e.1.2, hw⟩), hwa.1⟩, ?_⟩
            dsimp only [e_to]; rw [dif_neg (fun h ↦ hwa.2 h.2)]; exact Subtype.ext (Prod.ext hu1.symm rfl)
          · have hadjH := (hadj_other e.1.1 hu1 hu2 e.1.2 hw).mp e.2
            refine ⟨Sum.inl ⟨(⟨e.1.1, hu2⟩, ⟨e.1.2, hw⟩), hadjH⟩, ?_⟩
            dsimp only [e_to]; rw [dif_neg (fun h ↦ hu1 (congrArg Subtype.val h.1))]
    have hcard := Fintype.card_congr (Equiv.ofBijective e_to ⟨he_inj, he_surj⟩)
    rw [Fintype.card_sum, Fintype.card_bool] at hcard
    exact hcard.symm
  have hcardU : Fintype.card {u : U // u ≠ u₂} + 1 = Fintype.card U := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u₂⟩
    omega
  have hcardW : Fintype.card {w : W // w ≠ w₀} + 1 = Fintype.card W := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₀⟩
    omega
  let M : SphereBipMap G_exp :=
    { σ := σ'
      tail_σ := htail_σ'
      σ_trans := hσ'_trans
      F := M'.F
      instFintypeF := M'.instFintypeF
      instDecEqF := M'.instDecEqF
      faceOf := faceOf'
      faceOf_surj := hface_surj
      faceOf_eq_iff := hface_eq_iff
      euler := by
        have heul : Fintype.card {u : U // u ≠ u₂} + Fintype.card {w : W // w ≠ w₀} + Fintype.card M'.F = (edgeFinset H).card + 2 := M'.euler
        have := hcardU; have := hcardW
        rw [hedge_card]
        omega }
  refine ⟨M, Equiv.refl M'.F, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    refine ⟨lift d, hlift_w d, hlift_dir d, ?_, hface_lift d⟩
    intro hne
    dsimp only [lift]
    rw [dif_neg (fun h ↦ hne h.1)]
  · exact ⟨e1p, rfl, hface_e1p⟩
  · exact ⟨e1m, rfl, hface_e1m⟩
  · refine ⟨M.φ.symm (lift (Dart.rev d_end2)), ?_, ?_⟩
    · rw [← M.tail_φ, M.φ.apply_symm_apply, hlift_tail]
      have hdt : (Dart.rev d_end2).tail = Sum.inr d_end2.1.1.2 := by
        rcases htail_v1 d_end2 hd_end2_tail with ⟨_, hb⟩
        simp [Dart.rev, Dart.tail, hb]
      simp [hdt, d_end2]
    · rw [M.faceOf_φ_inv, show M.faceOf (lift (Dart.rev d_end2)) = M'.faceOf (Dart.rev d_end2) from hface_lift _,
          ← M'.faceOf_φ (Dart.rev d_end2), hMφ_end2]; rfl
  · intro d_w hdw
    rcases d_w with ⟨⟨⟨u, w⟩, b⟩, hadj_dw⟩
    cases b
    · simp only [Dart.head, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hdw
      subst hdw
      have hu : u = u₁ ∨ u = u₂ := (hadj_w0 u).mp hadj_dw
      rcases hu with rfl | rfl
      · left; exact hface_e1p
      · right; exact hface_e2p
    · simp [Dart.head] at hdw


/-- Adding a co-facing edge across face f₀ preserves face-equality of darts on any other face f ≠ f₀. -/
lemma addEdge_cofacing_other_face {H : BipGraph U W} (M : SphereBipMap H)
    {u₀ : U} {w₀ : W} (hnotadj : ¬ H.adj u₀ w₀)
    (d_u d_w : Dart H)
    (hface : M.faceOf d_u = M.faceOf d_w)
    (hu : d_u.head = Sum.inl u₀) (hw : d_w.head = Sum.inr w₀)
    (a b : Dart H) (hab : M.faceOf a = M.faceOf b) (hne : M.faceOf a ≠ M.faceOf d_u) :
    (M.addEdge_cofacing hnotadj d_u d_w hface hu hw).faceOf ⟨a.1, Or.inl a.2⟩ =
    (M.addEdge_cofacing hnotadj d_u d_w hface hu hw).faceOf ⟨b.1, Or.inl b.2⟩ := by
  let M1 := M.addEdge_cofacing hnotadj d_u d_w hface hu hw
  let emb : Dart H → Dart (addEdge H u₀ w₀) := fun d ↦ ⟨d.1, Or.inl d.2⟩
  have hstep : ∀ c : Dart H, M.faceOf c ≠ M.faceOf d_u → M1.φ (emb c) = emb (M.φ c) := by
    intro c hc
    have hcu : c ≠ d_u := fun h ↦ hc (h ▸ rfl)
    have hcw : c ≠ d_w := fun h ↦ hc (h ▸ hface.symm)
    have hrcu : Dart.rev c ≠ Dart.rev d_u := fun h ↦ hcu (Dart.rev.injective h)
    have hrcw : Dart.rev c ≠ Dart.rev d_w := fun h ↦ hcw (Dart.rev.injective h)
    have hne_pair : (Dart.rev c).1.1 ≠ (u₀, w₀) := fun h ↦ by
      have h1 : (Dart.rev c).1.1.1 = u₀ := congrArg Prod.fst h
      have h2 : (Dart.rev c).1.1.2 = w₀ := congrArg Prod.snd h
      exact hnotadj (h1 ▸ h2 ▸ (Dart.rev c).2)
    have hne_plus : emb (Dart.rev c) ≠ ⟨((u₀, w₀), false), Or.inr ⟨rfl, rfl⟩⟩ := fun h ↦
      hne_pair (congrArg (fun x : Dart (addEdge H u₀ w₀) ↦ x.1.1) h)
    have hne_minus : emb (Dart.rev c) ≠ ⟨((u₀, w₀), true), Or.inr ⟨rfl, rfl⟩⟩ := fun h ↦
      hne_pair (congrArg (fun x : Dart (addEdge H u₀ w₀) ↦ x.1.1) h)
    change M1.σ (Dart.rev (emb c)) = emb (M.σ (Dart.rev c))
    have hrev : Dart.rev (emb c) = emb (Dart.rev c) := rfl
    rw [hrev]
    dsimp only [M1, SphereBipMap.addEdge_cofacing, Equiv.ofBijective_apply]
    simp only [emb, hne_plus, hne_minus, hne_pair, hrcu, hrcw, ↓reduceIte, ↓reduceDIte]
  have hiter : ∀ k : ℕ, (M1.φ^[k]) (emb a) = emb ((M.φ^[k]) a) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply hstep
      have : M.faceOf a = M.faceOf ((M.φ^[k]) a) := (M.faceOf_eq_iff a _).mpr ⟨k, rfl⟩
      rw [← this]; exact hne
  rcases (M.faceOf_eq_iff a b).mp hab with ⟨k, hk⟩
  change (M.φ^[k]) a = b at hk
  rw [M1.faceOf_eq_iff (emb a) (emb b)]
  exact ⟨k, by change (M1.φ^[k]) (emb a) = emb b; rw [hiter k, hk]⟩

/-- Helper: a brace with |U| ≥ 4 satisfies StrictHall. -/
lemma strictHall_side_of_isBrace {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U) :
    ∀ S : Finset U, S.Nonempty → S.card < Fintype.card U → S.card + 1 ≤ (nbrU H S).card := by
  intro S hSne hSlt
  by_cases hSle : S.card + 2 ≤ Fintype.card U
  · have := hbr.2 S hSne hSle
    change S.card + 2 ≤ (nbrU H S).card at this
    omega
  · -- S.card = Fintype.card U - 1, so S = univ  {u*}; every w ∈ W has ≥ 2 neighbors in U, so at least 1 in S!
    have hScard : S.card = Fintype.card U - 1 := by omega
    have hsub : Finset.univ ⊆ nbrU H S := by
      intro w _
      rw [nbrU, Finset.mem_filter]
      refine ⟨Finset.mem_univ w, ?_⟩
      -- Every w ∈ W has ≥ 3 neighbors in U (by isBrace_dual on {w})
      have hw3 := (isBrace_dual hbr).2 {w} (Finset.singleton_nonempty w) (by rw [Finset.card_singleton, ← hbr.1]; omega)
      have hcard_nw : 3 ≤ (Finset.univ.filter (fun u : U ↦ H.adj u w)).card := by
        simpa [Finset.card_singleton, BipGraph.dual] using hw3
      by_contra hno
      push Not at hno
      have hsub_compl : Finset.univ.filter (fun u : U ↦ H.adj u w) ⊆ Sᶜ := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_compl]
        exact fun hS ↦ hno u hS hu.2
      have hle := Finset.card_le_card hsub_compl
      rw [Finset.card_compl] at hle
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, ← hbr.1] at hcard
    omega

lemma strictHall_of_isBrace {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U) :
    StrictHall H := by
  refine ⟨hbr.1, strictHall_side_of_isBrace hbr h4, fun T hTne hTlt ↦ ?_⟩
  have hW4 : 4 ≤ Fintype.card W := by rw [← hbr.1]; exact h4
  exact strictHall_side_of_isBrace (isBrace_dual hbr) hW4 T hTne hTlt

/-- Helper: in H = bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂, adjacency of v₁ to w ≠ w₀
is equivalent to G.adj u₁ w ∨ G.adj u₂ w. -/
lemma bicontractW_adj_v1_iff {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) (w : {w : W // w ≠ w₀}) :
    (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ w ↔
      G.adj u₁ w.1 ∨ G.adj u₂ w.1 := by
  simp only [bicontractW, deleteEdge, ↓reduceIte]
  have hw : w.1 ≠ w₀ := w.2
  tauto

/-- Helper: in H = bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂, adjacency of u ∉ {u₁, u₂} to w ≠ w₀
is equivalent to G.adj u w. -/
lemma bicontractW_adj_other_iff {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (u : {u : U // u ≠ u₂}) (hu1 : u.1 ≠ u₁) (w : {w : W // w ≠ w₀}) :
    (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u w ↔ G.adj u.1 w.1 := by
  simp only [bicontractW, deleteEdge, hu1, ↓reduceIte]
  have hw : w.1 ≠ w₀ := w.2
  tauto

/-- **Planar Case B1 of hbicW_strong:**
If H = bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂ is a brace with M' : SphereBipMap H,
v₁ and v₀ share a face (d_v0 on face of d₁), u₂'s neighbors lie in [d₁, d₂) with
w_k = (σ⁻¹ d₂).w adjacent to u₂, and u₁'s neighbors (except possibly w_k) lie in [d₂, d₁),
then G admits a SphereBipMap! -/
theorem hbicW_caseB_planar
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (d₁ d₂ d_v0 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd1_tail : d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd2_tail : d₂.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd12_ne : d₁ ≠ d₂)
    (hv0_face : M'.faceOf d_v0 = M'.faceOf d₁)
    (hv0_head : d_v0.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (hwk_u2 : G.adj u₂ (M'.σ.symm d₂).1.1.2.1)
    (hsplit_u2 : ∀ w (hw : w ≠ w₀), G.adj u₂ w →
      ∃ (ha : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ ⟨w, hw⟩),
        inCyclicArc M'.σ d₁ d₂ ⟨((⟨u₁, hdeg.1⟩, ⟨w, hw⟩), false), ha⟩)
    (hsplit_u1 : ∀ w (hw : w ≠ w₀), G.adj u₁ w → w ≠ (M'.σ.symm d₂).1.1.2.1 →
      ∃ (ha : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ ⟨w, hw⟩),
        inCyclicArc M'.σ d₂ d₁ ⟨((⟨u₁, hdeg.1⟩, ⟨w, hw⟩), false), ha⟩) :
    Nonempty (SphereBipMap G) := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hu0_ne_u1 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu0_ne_u2 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  have hu1_ne_u2 : u₁ ≠ u₂ := hdeg.1
  let w_k : W := (M'.σ.symm d₂).1.1.2.1
  have hwk_ne_w0 : w_k ≠ w₀ := (M'.σ.symm d₂).1.1.2.2
  have hd12_orb : ∃ k : ℕ, (M'.σ^[k]) d₁ = d₂ := M'.σ_trans d₁ d₂ (hd1_tail.trans hd2_tail.symm)
  rcases exists_sphereBipMap_expandU hdeg M' d₁ d₂ hd1_tail hd2_tail hd12_ne with
    ⟨M_exp, f_emb, hlift, ⟨e1p, he1p_head, he1p_face⟩, ⟨e1m, he1m_head, he1m_face⟩, ⟨dk, hdk_head, hdk_face⟩, _⟩
  let G_exp := expandU_graph hdeg M' d₁ d₂
  rcases hlift d_v0 with ⟨d_v0', hdv0'_w, hdv0'_dir, hdv0'_u, hdv0'_face⟩
  have hdv0_ne_v1 : d_v0.1.1.1 ≠ v₁ := by
    intro h
    rcases d_v0 with ⟨⟨⟨u, w⟩, b⟩, _⟩
    cases b
    · simp [Dart.head] at hv0_head
    · simp only [Dart.head, ↓reduceIte, Sum.inl.injEq] at hv0_head
      exact hu0_ne_u1 (congrArg Subtype.val (hv0_head.symm.trans h))
  have hdv0'_head : d_v0'.head = Sum.inl u₀ := by
    have hdir : d_v0.1.2 = true := by
      rcases d_v0 with ⟨⟨⟨u, w⟩, b⟩, _⟩
      cases b <;> simp [Dart.head] at hv0_head ⊢
    have hu_eq : d_v0.1.1.1 = v₀ := by
      rcases d_v0 with ⟨⟨⟨u, w⟩, b⟩, _⟩
      cases b
      · simp [Dart.head] at hv0_head
      · simp only [Dart.head, ↓reduceIte, Sum.inl.injEq] at hv0_head; exact hv0_head
    have hdir' : d_v0'.1.2 = true := hdv0'_dir.trans hdir
    have hu' : d_v0'.1.1.1 = u₀ := (hdv0'_u hdv0_ne_v1).trans (congrArg Subtype.val hu_eq)
    rcases d_v0' with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
    dsimp only at hdir' hu'
    subst hdir'; subst hu'; rfl
  have hnotadj_u0w0 : ¬ G_exp.adj u₀ w₀ := by
    simp [G_exp, expandU_graph, hu0_ne_u1, hu0_ne_u2]
  have hface_u0w0 : M_exp.faceOf d_v0' = M_exp.faceOf e1p := by
    rw [hdv0'_face, he1p_face, hv0_face]
  let M1 := M_exp.addEdge_cofacing hnotadj_u0w0 d_v0' e1p hface_u0w0 hdv0'_head he1p_head
  have hadj_G_w0 : ∀ u, G.adj u w₀ ↔ u = u₀ ∨ u = u₁ ∨ u = u₂ := by
    intro u
    constructor
    · intro h
      by_cases hu0 : u = u₀
      · exact Or.inl hu0
      · right
        have hd : (deleteEdge G u₀ w₀).adj u w₀ := ⟨h, fun ⟨h1, _⟩ ↦ hu0 h1⟩
        exact (hdeg.2 u).mp hd
    · rintro (hu | hu | hu)
      · rw [hu]; exact hadj
      · rw [hu]; exact ((hdeg.2 u₁).mpr (Or.inl rfl)).1
      · rw [hu]; exact ((hdeg.2 u₂).mpr (Or.inr rfl)).1
  have hadj_M1_iff : ∀ u w, ¬ (u = u₁ ∧ w = w_k) → ((addEdge G_exp u₀ w₀).adj u w ↔ G.adj u w) := by
    intro u w hne_uk
    by_cases hw : w = w₀
    · subst hw
      simp only [addEdge, G_exp, expandU_graph, ↓reduceDIte, hadj_G_w0]
      tauto
    · have hnot_pair : ¬ (u = u₀ ∧ w = w₀) := fun h ↦ hw h.2
      simp only [addEdge, hnot_pair, or_false]
      by_cases hu2 : u = u₂
      · subst u
        simp only [G_exp, expandU_graph, hw, ↓reduceDIte]
        constructor
        · rintro ⟨ha, harc⟩
          have hHadj : G.adj u₁ w ∨ G.adj u₂ w := (bicontractW_adj_v1_iff hdeg ⟨w, hw⟩).mp ha
          by_contra hnot2
          have h1 : G.adj u₁ w := hHadj.resolve_right hnot2
          by_cases hwk : w = w_k
          · exact hnot2 (hwk ▸ hwk_u2)
          · rcases hsplit_u1 w hw h1 hwk with ⟨ha', harc'⟩
            have hx_orb := M'.σ_trans d₁ ⟨((v₁, ⟨w, hw⟩), false), ha⟩ hd1_tail
            exact (cyclicArc_partition M'.σ hd12_ne hd12_orb _ hx_orb).2 ⟨harc, harc'⟩
        · exact hsplit_u2 w hw
      · by_cases hu1 : u = u₁
        · subst u
          have hwk : w ≠ w_k := fun h ↦ hne_uk ⟨rfl, h⟩
          simp only [G_exp, expandU_graph, hw, hu1_ne_u2, ↓reduceDIte, ↓reduceIte]
          constructor
          · rintro ⟨ha, hnot2⟩
            have hHadj : G.adj u₁ w ∨ G.adj u₂ w := (bicontractW_adj_v1_iff hdeg ⟨w, hw⟩).mp ha
            by_contra hnot1
            exact hnot2 (hsplit_u2 w hw (hHadj.resolve_left hnot1))
          · intro h1
            rcases hsplit_u1 w hw h1 hwk with ⟨ha, harc1⟩
            refine ⟨ha, ?_⟩
            rintro ⟨ha', harc2⟩
            have hx_orb := M'.σ_trans d₁ ⟨((v₁, ⟨w, hw⟩), false), ha⟩ hd1_tail
            exact (cyclicArc_partition M'.σ hd12_ne hd12_orb _ hx_orb).2 ⟨harc2, harc1⟩
        · simp only [G_exp, expandU_graph, hw, hu2, hu1, ↓reduceDIte, ↓reduceIte]
          exact bicontractW_adj_other_iff ⟨u, hu2⟩ hu1 ⟨w, hw⟩
  by_cases h1k : G.adj u₁ w_k
  · have hnot_M1_1k : ¬ (addEdge G_exp u₀ w₀).adj u₁ w_k := by
      have hnot_pair : ¬ (u₁ = u₀ ∧ w_k = w₀) := fun h ↦ hwk_ne_w0 h.2
      simp only [addEdge, hnot_pair, or_false, G_exp, expandU_graph, hwk_ne_w0, hu1_ne_u2, ↓reduceDIte, ↓reduceIte]
      rintro (h | ⟨_, hf⟩)
      · exact h.2 (hsplit_u2 w_k hwk_ne_w0 hwk_u2)
      · exact hf
    have hf1_ne_f2 : M_exp.faceOf e1m ≠ M_exp.faceOf d_v0' := by
      rw [he1m_face, hdv0'_face, hv0_face]
      intro hfeq
      have hfeq' : M'.faceOf d₂ = M'.faceOf d₁ := f_emb.injective hfeq
      have hH4 : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      haveI : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
      have h2H : IsBip2Connected H := isBip2Connected_of_strictHall (strictHall_of_isBrace hHbr hH4) (by omega)
      exact hd12_ne (CaseB2.SphereBipMap.face_simple_tail M' h2H d₂ d₁ hfeq' (hd2_tail.trans hd1_tail.symm)).symm
    have hface_M1 : M1.faceOf ⟨e1m.1, Or.inl e1m.2⟩ = M1.faceOf ⟨dk.1, Or.inl dk.2⟩ :=
      addEdge_cofacing_other_face M_exp hnotadj_u0w0 d_v0' e1p hface_u0w0 hdv0'_head he1p_head
        e1m dk (he1m_face.trans hdk_face.symm) hf1_ne_f2
    let M2 := M1.addEdge_cofacing hnot_M1_1k ⟨e1m.1, Or.inl e1m.2⟩ ⟨dk.1, Or.inl dk.2⟩
      hface_M1 he1m_head hdk_head
    refine ⟨SphereBipMap.castAdj M2 (fun u w ↦ ?_)⟩
    by_cases huk : u = u₁ ∧ w = w_k
    · rcases huk with ⟨rfl, rfl⟩
      simp [addEdge, h1k]
    · simp only [addEdge, huk, or_false]
      exact hadj_M1_iff u w huk
  · refine ⟨SphereBipMap.castAdj M1 (fun u w ↦ ?_)⟩
    by_cases huk : u = u₁ ∧ w = w_k
    · rcases huk with ⟨hu_eq, hw_eq⟩
      rw [hu_eq, hw_eq]
      have hnot_M1_1k : ¬ (addEdge G_exp u₀ w₀).adj u₁ w_k := by
        have hnot_pair : ¬ (u₁ = u₀ ∧ w_k = w₀) := fun h ↦ hwk_ne_w0 h.2
        simp only [addEdge, hnot_pair, or_false, G_exp, expandU_graph, hwk_ne_w0, hu1_ne_u2, ↓reduceDIte, ↓reduceIte]
        rintro (h | ⟨_, hf⟩)
        · exact h.2 (hsplit_u2 w_k hwk_ne_w0 hwk_u2)
        · exact hf
      exact iff_of_false hnot_M1_1k h1k
    · exact hadj_M1_iff u w huk

end PlanarExpansion


/-! ## Part 2: SphereBipMap isomorphism, Case 4 combinatorial dichotomy, and K_{3,3} on facial cycle -/

section Case4Dichotomy

/-- Transfer a SphereBipMap along a BipGraph.Iso. -/
noncomputable def SphereBipMap.iso
    {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂}
    (M : SphereBipMap G₁) (e : BipGraph.Iso G₁ G₂) : SphereBipMap G₂ := by
  classical
  let dMap : Dart G₁ ≃ Dart G₂ :=
    { toFun := fun d ↦ ⟨((e.eU d.1.1.1, e.eW d.1.1.2), d.1.2), (e.map_adj _ _).mpr d.2⟩
      invFun := fun d ↦ ⟨((e.eU.symm d.1.1.1, e.eW.symm d.1.1.2), d.1.2),
        (e.map_adj _ _).mp (by simpa using d.2)⟩
      left_inv := fun d ↦ Subtype.ext (Prod.ext (Prod.ext (e.eU.symm_apply_apply _) (e.eW.symm_apply_apply _)) rfl)
      right_inv := fun d ↦ Subtype.ext (Prod.ext (Prod.ext (e.eU.apply_symm_apply _) (e.eW.apply_symm_apply _)) rfl) }
  have hdMap_tail : ∀ d : Dart G₁, (dMap d).tail = Sum.map e.eU e.eW d.tail := by
    intro ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> rfl
  have hdMap_rev : ∀ d : Dart G₁, Dart.rev (dMap d) = dMap (Dart.rev d) := by
    intro ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> rfl
  let σ' : Equiv.Perm (Dart G₂) := dMap.symm.trans (M.σ.trans dMap)
  have hσ'_iter : ∀ (k : ℕ) (d : Dart G₂), (σ'^[k]) d = dMap ((M.σ^[k]) (dMap.symm d)) := by
    intro k; induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change dMap (M.σ (dMap.symm (dMap _))) = _
      simp
  have hφ'_iter : ∀ (k : ℕ) (d : Dart G₂),
      ((σ' * (Dart.rev : Equiv.Perm (Dart G₂)))^[k]) d = dMap (((M.σ * (Dart.rev : Equiv.Perm (Dart G₁)))^[k]) (dMap.symm d)) := by
    intro k; induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change dMap (M.σ (dMap.symm (Dart.rev (dMap _)))) = _
      rw [hdMap_rev, dMap.symm_apply_apply]
      rfl
  have hedge : (edgeFinset G₂).card = (edgeFinset G₁).card := by
    have h1 : Fintype.card (SphereMap.Edge G₁) = (edgeFinset G₁).card := by
      let := G₁.decAdj; rw [Fintype.card_subtype]; rfl
    have h2 : Fintype.card (SphereMap.Edge G₂) = (edgeFinset G₂).card := by
      let := G₂.decAdj; rw [Fintype.card_subtype]; rfl
    rw [← h1, ← h2]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨(e.eU.symm x.1.1, e.eW.symm x.1.2), (e.map_adj _ _).mp (by simpa using x.2)⟩
        invFun := fun x ↦ ⟨(e.eU x.1.1, e.eW x.1.2), (e.map_adj _ _).mpr x.2⟩
        left_inv := fun x ↦ Subtype.ext (Prod.ext (e.eU.apply_symm_apply _) (e.eW.apply_symm_apply _))
        right_inv := fun x ↦ Subtype.ext (Prod.ext (e.eU.symm_apply_apply _) (e.eW.symm_apply_apply _)) }
  exact
    { σ := σ'
      tail_σ := fun d ↦ by
        change (dMap (M.σ (dMap.symm d))).tail = d.tail
        rw [hdMap_tail, M.tail_σ, ← hdMap_tail, dMap.apply_symm_apply]
      σ_trans := fun d₁ d₂ ht ↦ by
        have ht1 : (dMap.symm d₁).tail = (dMap.symm d₂).tail := by
          have h1 := hdMap_tail (dMap.symm d₁); rw [dMap.apply_symm_apply] at h1
          have h2 := hdMap_tail (dMap.symm d₂); rw [dMap.apply_symm_apply] at h2
          exact (Sum.map_injective.mpr ⟨e.eU.injective, e.eW.injective⟩) (h1.symm.trans (ht.trans h2))
        rcases M.σ_trans _ _ ht1 with ⟨k, hk⟩
        exact ⟨k, by rw [hσ'_iter, hk, dMap.apply_symm_apply]⟩
      F := M.F
      instFintypeF := M.instFintypeF
      instDecEqF := M.instDecEqF
      faceOf := fun d ↦ M.faceOf (dMap.symm d)
      faceOf_surj := fun f ↦ by
        rcases M.faceOf_surj f with ⟨d, rfl⟩
        exact ⟨dMap d, by simp⟩
      faceOf_eq_iff := fun d₁ d₂ ↦ by
        rw [M.faceOf_eq_iff]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k, by rw [hφ'_iter, hk, dMap.apply_symm_apply]⟩
        · rintro ⟨k, hk⟩; exact ⟨k, by rw [hφ'_iter] at hk; exact dMap.injective (hk.trans (dMap.apply_symm_apply _).symm)⟩
      euler := by
        rw [hedge, ← Fintype.card_congr e.eU, ← Fintype.card_congr e.eW]
        exact M.euler }

/-- Combinatorial classification of the two neighbor sets A₁, A₂ ⊆ Fin m around v₁
when v₁ and v₀ share a face (with face-boundary neighbors at indices 0 and m - 1). -/
inductive Case4Outcome (m : ℕ) (hm : 3 ≤ m) (A₁ A₂ : Fin m → Prop) : Prop where
  | planar1 (k : ℕ) (hk : k + 1 < m) (hA2k : A₂ ⟨k, by omega⟩)
      (h2 : ∀ r : Fin m, A₂ r → r.val ≤ k) (h1 : ∀ r : Fin m, A₁ r → k ≤ r.val)
  | planar2 (k : ℕ) (hk : k + 1 < m) (hA1k : A₁ ⟨k, by omega⟩)
      (h1 : ∀ r : Fin m, A₁ r → r.val ≤ k) (h2 : ∀ r : Fin m, A₂ r → k ≤ r.val)
  | bothShared (h10 : A₁ ⟨0, by omega⟩) (h20 : A₂ ⟨0, by omega⟩)
      (h1m : A₁ ⟨m - 1, by omega⟩) (h2m : A₂ ⟨m - 1, by omega⟩)
  | obs4A1 (h10 : A₁ ⟨0, by omega⟩) (h1m : A₁ ⟨m - 1, by omega⟩)
      (i j : Fin m) (hi : 1 ≤ i.val) (hij : i.val < j.val) (hj : j.val + 1 < m)
      (h2i : A₂ i) (h2j : A₂ j)
  | obs4A2 (h20 : A₂ ⟨0, by omega⟩) (h2m : A₂ ⟨m - 1, by omega⟩)
      (i j : Fin m) (hi : 1 ≤ i.val) (hij : i.val < j.val) (hj : j.val + 1 < m)
      (h1i : A₁ i) (h1j : A₁ j)
  | obs4D1 (h20 : A₂ ⟨0, by omega⟩) (h1m : A₁ ⟨m - 1, by omega⟩)
      (i j : Fin m) (hi : 1 ≤ i.val) (hij : i.val < j.val) (hj : j.val + 1 < m)
      (h1i : A₁ i) (h2j : A₂ j)
  | obs4D2 (h10 : A₁ ⟨0, by omega⟩) (h2m : A₂ ⟨m - 1, by omega⟩)
      (i j : Fin m) (hi : 1 ≤ i.val) (hij : i.val < j.val) (hj : j.val + 1 < m)
      (h2i : A₂ i) (h1j : A₁ j)
  | obs4B1L (h10 : A₁ ⟨0, by omega⟩) (h20 : A₂ ⟨0, by omega⟩)
      (h1m : A₁ ⟨m - 1, by omega⟩) (hn2m : ¬ A₂ ⟨m - 1, by omega⟩)
      (h21 : A₂ ⟨1, by omega⟩) (hno2 : ∀ r : Fin m, 2 ≤ r.val → ¬ A₂ r)
  | obs4B2L (h10 : A₁ ⟨0, by omega⟩) (h20 : A₂ ⟨0, by omega⟩)
      (h2m : A₂ ⟨m - 1, by omega⟩) (hn1m : ¬ A₁ ⟨m - 1, by omega⟩)
      (h11 : A₁ ⟨1, by omega⟩) (hno1 : ∀ r : Fin m, 2 ≤ r.val → ¬ A₁ r)
  | obs4B1R (h1m : A₁ ⟨m - 1, by omega⟩) (h2m : A₂ ⟨m - 1, by omega⟩)
      (h10 : A₁ ⟨0, by omega⟩) (hn20 : ¬ A₂ ⟨0, by omega⟩)
      (h2p : A₂ ⟨m - 2, by omega⟩) (hno2 : ∀ r : Fin m, r.val + 2 < m → ¬ A₂ r)
  | obs4B2R (h1m : A₁ ⟨m - 1, by omega⟩) (h2m : A₂ ⟨m - 1, by omega⟩)
      (h20 : A₂ ⟨0, by omega⟩) (hn10 : ¬ A₁ ⟨0, by omega⟩)
      (h1p : A₁ ⟨m - 2, by omega⟩) (hno1 : ∀ r : Fin m, r.val + 2 < m → ¬ A₁ r)

/-- Pure finite combinatorial dichotomy for Case 4:
for m ≥ 3 and A₁, A₂ covering Fin m each of size ≥ 2, one of the 11 Case4Outcome cases holds. -/
theorem case4_combinatorial_dichotomy {m : ℕ} (hm : 3 ≤ m)
    (A₁ A₂ : Fin m → Prop) [DecidablePred A₁] [DecidablePred A₂]
    (hcov : ∀ r : Fin m, A₁ r ∨ A₂ r)
    (hc1 : 2 ≤ (Finset.univ.filter A₁).card)
    (hc2 : 2 ≤ (Finset.univ.filter A₂).card) :
    Case4Outcome m hm A₁ A₂ := by
  let f0 : Fin m := ⟨0, by omega⟩
  let fm : Fin m := ⟨m - 1, by omega⟩
  -- Helper: given A₂ f0, A₁ fm, ¬A₂ fm, prove planar1 ∨ obs4D1 ∨ obs4A1 ∨ obs4B1L!
  have hhalf : ∀ (B₁ B₂ : Fin m → Prop) [DecidablePred B₁] [DecidablePred B₂],
      (∀ r, B₁ r ∨ B₂ r) → 2 ≤ (Finset.univ.filter B₁).card → 2 ≤ (Finset.univ.filter B₂).card →
      B₂ f0 → B₁ fm → ¬ B₂ fm →
      (∃ (k : ℕ) (hk : k + 1 < m), B₂ ⟨k, by omega⟩ ∧ (∀ r, B₂ r → r.val ≤ k) ∧ (∀ r, B₁ r → k ≤ r.val)) ∨
      (B₁ f0 ∧ B₁ fm ∧ ∃ i j : Fin m, 1 ≤ i.val ∧ i.val < j.val ∧ j.val + 1 < m ∧ B₂ i ∧ B₂ j) ∨
      (B₂ f0 ∧ B₁ fm ∧ ∃ i j : Fin m, 1 ≤ i.val ∧ i.val < j.val ∧ j.val + 1 < m ∧ B₁ i ∧ B₂ j) ∨
      (B₁ f0 ∧ B₂ f0 ∧ B₁ fm ∧ ¬ B₂ fm ∧ B₂ ⟨1, by omega⟩ ∧ ∀ r : Fin m, 2 ≤ r.val → ¬ B₂ r) := by
    intro B₁ B₂ _ _ hcov' hc1' hc2' hB20 hB1m hnB2m
    have hS2_ne : (Finset.univ.filter B₂).Nonempty := Finset.card_pos.mp (by omega)
    let rmax : Fin m := (Finset.univ.filter B₂).max' hS2_ne
    have hrmax_mem : rmax ∈ Finset.univ.filter B₂ := Finset.max'_mem _ hS2_ne
    have hB2_rmax : B₂ rmax := (Finset.mem_filter.mp hrmax_mem).2
    have hle_rmax : ∀ r : Fin m, B₂ r → r.val ≤ rmax.val := fun r hr ↦
      Finset.le_max' (Finset.univ.filter B₂) r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
    have hrmax_lt : rmax.val + 1 < m := by
      have hne : rmax ≠ fm := fun h ↦ hnB2m (h ▸ hB2_rmax)
      have := rmax.isLt
      have : rmax.val ≠ m - 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hrmax_pos : 1 ≤ rmax.val := by
      by_contra h0
      have hr0 : rmax = f0 := Fin.ext (by dsimp [f0]; omega)
      have hsub : Finset.univ.filter B₂ ⊆ {f0} := by
        intro r hr
        rw [Finset.mem_singleton]
        have := hle_rmax r (Finset.mem_filter.mp hr).2
        rw [hr0] at this; exact Fin.ext (by dsimp [f0] at this ⊢; omega)
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this; omega
    by_cases hplan : ∀ r : Fin m, B₁ r → rmax.val ≤ r.val
    · left; exact ⟨rmax.val, hrmax_lt, hB2_rmax, hle_rmax, hplan⟩
    · push Not at hplan
      rcases hplan with ⟨i, hB1i, hi_lt⟩
      by_cases hi0 : 1 ≤ i.val
      · right; right; left
        exact ⟨hB20, hB1m, i, rmax, hi0, hi_lt, hrmax_lt, hB1i, hB2_rmax⟩
      · have hi_eq0 : i = f0 := Fin.ext (by dsimp [f0]; omega)
        rw [hi_eq0] at hB1i
        -- Now B₁ f0, B₂ f0, B₁ fm, ¬B₂ fm, B₂ rmax (1 ≤ rmax < m - 1).
        by_cases hrm1 : rmax.val = 1
        · right; right; right
          refine ⟨hB1i, hB20, hB1m, hnB2m, ?_, fun r hr hB2r ↦ ?_⟩
          · have : rmax = ⟨1, by omega⟩ := Fin.ext hrm1; rwa [← this]
          · have := hle_rmax r hB2r; omega
        · -- rmax ≥ 2! Look at r = ⟨1, _⟩: either B₁ 1 (giving obs4D1 with i=1, j=rmax) or B₂ 1 (giving obs4A1 with i=1, j=rmax)!
          rcases hcov' ⟨1, by omega⟩ with hB1_1 | hB2_1
          · right; right; left
            exact ⟨hB20, hB1m, ⟨1, by omega⟩, rmax, le_rfl, by dsimp; omega, hrmax_lt, hB1_1, hB2_rmax⟩
          · right; left
            exact ⟨hB1i, hB1m, ⟨1, by omega⟩, rmax, le_rfl, by dsimp; omega, hrmax_lt, hB2_1, hB2_rmax⟩
  -- Also symmetric helper for the right endpoint: given B₁ f0, ¬B₂ f0, B₂ fm!
  -- Now case-split on A₁ f0, A₂ f0, A₁ fm, A₂ fm!
  by_cases h10 : A₁ f0 <;> by_cases h20 : A₂ f0 <;> by_cases h1m : A₁ fm <;> by_cases h2m : A₂ fm
  · exact Case4Outcome.bothShared h10 h20 h1m h2m
  · rcases hhalf A₁ A₂ hcov hc1 hc2 h20 h1m h2m with
      ⟨k, hk, h2k, h2le, h1ge⟩ | ⟨h10', h1m', i, j, hi, hij, hj, h2i, h2j⟩ |
      ⟨h20', h1m', i, j, hi, hij, hj, h1i, h2j⟩ | ⟨h10', h20', h1m', hn2m', h21, hno2⟩
    · exact Case4Outcome.planar1 k hk h2k h2le h1ge
    · exact Case4Outcome.obs4A1 h10' h1m' i j hi hij hj h2i h2j
    · exact Case4Outcome.obs4D1 h20' h1m' i j hi hij hj h1i h2j
    · exact Case4Outcome.obs4B1L h10' h20' h1m' hn2m' h21 hno2
  · rcases hhalf A₂ A₁ (fun r ↦ (hcov r).symm) hc2 hc1 h10 h2m h1m with
      ⟨k, hk, h1k, h1le, h2ge⟩ | ⟨h20', h2m', i, j, hi, hij, hj, h1i, h1j⟩ |
      ⟨h10', h2m', i, j, hi, hij, hj, h2i, h1j⟩ | ⟨h20', h10', h2m', hn1m', h11, hno1⟩
    · exact Case4Outcome.planar2 k hk h1k h1le h2ge
    · exact Case4Outcome.obs4A2 h20' h2m' i j hi hij hj h1i h1j
    · exact Case4Outcome.obs4D2 h10' h2m' i j hi hij hj h2i h1j
    · exact Case4Outcome.obs4B2L h10' h20' h2m' hn1m' h11 hno1
  · exact absurd (hcov fm) (by tauto)
  · -- h10, ¬h20, h1m, h2m: apply hhalf to reversed indices!
    let rev : Fin m → Fin m := fun r ↦ ⟨m - 1 - r.val, by omega⟩
    have hrev_inv : ∀ r, rev (rev r) = r := fun r ↦ Fin.ext (by dsimp [rev]; omega)
    have hrev_bij : Function.Bijective rev := Function.bijective_iff_has_inverse.mpr ⟨rev, hrev_inv, hrev_inv⟩
    have hcard_rev : ∀ (P : Fin m → Prop) [DecidablePred P],
        (Finset.univ.filter (fun r ↦ P (rev r))).card = (Finset.univ.filter P).card := fun P _ ↦ by
      refine Finset.card_bij (fun r _ ↦ rev r) (fun r hr ↦ ?_) (fun a _ b _ hab ↦ hrev_bij.1 hab) (fun y hy ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
      · refine ⟨rev y, ?_, hrev_inv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; rwa [hrev_inv]
    have hB1 : ∀ r, A₁ (rev r) ∨ A₂ (rev r) := fun r ↦ hcov (rev r)
    have hB20 : A₂ (rev f0) := by change A₂ ⟨m - 1 - 0, _⟩; simpa [fm] using h2m
    have hB1m : A₁ (rev fm) := by
      have : rev fm = f0 := Fin.ext (by dsimp [rev, fm, f0]; omega)
      rwa [this]
    have hnB2m : ¬ A₂ (rev fm) := by
      have : rev fm = f0 := Fin.ext (by dsimp [rev, fm, f0]; omega)
      rwa [this]
    rcases hhalf (fun r ↦ A₁ (rev r)) (fun r ↦ A₂ (rev r)) hB1
        (by rw [hcard_rev]; exact hc1) (by rw [hcard_rev]; exact hc2) hB20 hB1m hnB2m with
      ⟨k, hk, h2k, h2le, h1ge⟩ | ⟨_, _, i, j, hi, hij, hj, h2i, h2j⟩ |
      ⟨_, _, i, j, hi, hij, hj, h1i, h2j⟩ | ⟨_, _, _, _, h21, hno2⟩
    · -- planar2 with k' = m - 1 - k!Wait: A₂ (rev r) → r ≤ k means A₂ s → m - 1 - s ≤ k ↔ m - 1 - k ≤ s!
      -- And A₁ (rev r) → k ≤ r means A₁ s → k ≤ m - 1 - s ↔ s ≤ m - 1 - k!
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hsub : Finset.univ.filter A₂ ⊆ {fm} := by
          intro r hr; rw [Finset.mem_singleton]
          have := h2le (rev r) (by rw [hrev_inv]; exact (Finset.mem_filter.mp hr).2); dsimp [rev] at this
          exact Fin.ext (by dsimp [fm]; omega)
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
      by_cases hA1k' : A₁ ⟨m - 1 - k, by omega⟩
      · refine Case4Outcome.planar2 (m - 1 - k) (by omega) hA1k' (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · have := h1ge (rev r) (by rwa [hrev_inv]); dsimp [rev] at this; omega
        · have := h2le (rev r) (by rwa [hrev_inv]); dsimp [rev] at this; omega
      · have hA1p : A₁ ⟨m - 2 - k, by omega⟩ := by
          rcases hcov ⟨m - 2 - k, by omega⟩ with h1 | h2
          · exact h1
          · exfalso; have := h2le (rev ⟨m - 2 - k, by omega⟩) (by rwa [hrev_inv]); dsimp [rev] at this; omega
        refine Case4Outcome.planar2 (m - 2 - k) (by omega) hA1p (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · have hle := h1ge (rev r) (by rwa [hrev_inv]); dsimp [rev] at hle
          have hne : r.val ≠ m - 1 - k := fun h ↦ hA1k' (by have hr' : r = ⟨m - 1 - k, by omega⟩ := Fin.ext h; rwa [← hr'])
          omega
        · have := h2le (rev r) (by rwa [hrev_inv]); dsimp [rev] at this; omega
    · exact Case4Outcome.obs4A1 h10 h1m (rev j) (rev i) (by dsimp [rev]; omega) (by dsimp [rev]; omega)
        (by dsimp [rev]; omega) h2j h2i
    · exact Case4Outcome.obs4D2 h10 h2m (rev j) (rev i) (by dsimp [rev]; omega) (by dsimp [rev]; omega)
        (by dsimp [rev]; omega) h2j h1i
    · refine Case4Outcome.obs4B1R h1m h2m h10 h20 ?_ (fun r hr h2r ↦ ?_)
      · have : rev ⟨1, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp [rev]; omega)
        rwa [← this]
      · exact hno2 (rev r) (by dsimp [rev]; omega) (by rwa [hrev_inv])
  · -- h10, ¬h20, h1m, ¬h2m: A₂ avoids BOTH 0 and m - 1, so hc2 gives 1 ≤ i < j < m - 1 with A₂ i ∧ A₂ j!
    have h1lt : 1 < (Finset.univ.filter A₂).card := by omega
    rcases Finset.one_lt_card.mp h1lt with ⟨a, ha, b, hb, hab⟩
    have ha2 : A₂ a := (Finset.mem_filter.mp ha).2
    have hb2 : A₂ b := (Finset.mem_filter.mp hb).2
    have ha_ne0 : a.val ≠ 0 := fun h ↦ h20 (by have ha' : a = f0 := Fin.ext h; rwa [← ha'])
    have ha_nem : a.val ≠ m - 1 := fun h ↦ h2m (by have ha' : a = fm := Fin.ext h; rwa [← ha'])
    have hb_ne0 : b.val ≠ 0 := fun h ↦ h20 (by have hb' : b = f0 := Fin.ext h; rwa [← hb'])
    have hb_nem : b.val ≠ m - 1 := fun h ↦ h2m (by have hb' : b = fm := Fin.ext h; rwa [← hb'])
    by_cases hlt : a.val < b.val
    · exact Case4Outcome.obs4A1 h10 h1m a b (by omega) hlt (by omega) ha2 hb2
    · exact Case4Outcome.obs4A1 h10 h1m b a (by omega) (by have := Fin.val_ne_of_ne hab; omega) (by omega) hb2 ha2
  · -- h10, ¬h20, ¬h1m, h2m: apply hhalf to reversed indices with A₁ ↔ A₂? Even simpler: hhalf on A₂, A₁!
    -- Wait: here A₁ f0, ¬A₂ f0, ¬A₁ fm, A₂ fm -> hhalf A₂ A₁ needs A₁ f0, A₂ fm, ¬A₁ fm — DIRECT!
    rcases hhalf A₂ A₁ (fun r ↦ (hcov r).symm) hc2 hc1 h10 h2m h1m with
      ⟨k, hk, h1k, h1le, h2ge⟩ | ⟨h20', _, _, _, _, _, _, _, _⟩ |
      ⟨h10', h2m', i, j, hi, hij, hj, h2i, h1j⟩ | ⟨h20', _, _, _, _, _⟩
    · exact Case4Outcome.planar2 k hk h1k h1le h2ge
    · exact absurd h20' h20
    · exact Case4Outcome.obs4D2 h10' h2m' i j hi hij hj h2i h1j
    · exact absurd h20' h20
  · exact absurd (hcov fm) (by tauto)
  · -- ¬h10, h20, h1m, h2m: apply hhalf to reversed indices with A₁ ↔ A₂!
    let rev : Fin m → Fin m := fun r ↦ ⟨m - 1 - r.val, by omega⟩
    have hrev_inv : ∀ r, rev (rev r) = r := fun r ↦ Fin.ext (by dsimp [rev]; omega)
    have hrev_bij : Function.Bijective rev := Function.bijective_iff_has_inverse.mpr ⟨rev, hrev_inv, hrev_inv⟩
    have hcard_rev : ∀ (P : Fin m → Prop) [DecidablePred P],
        (Finset.univ.filter (fun r ↦ P (rev r))).card = (Finset.univ.filter P).card := fun P _ ↦ by
      refine Finset.card_bij (fun r _ ↦ rev r) (fun r hr ↦ ?_) (fun a _ b _ hab ↦ hrev_bij.1 hab) (fun y hy ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
      · refine ⟨rev y, ?_, hrev_inv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; rwa [hrev_inv]
    have hB1 : ∀ r, A₂ (rev r) ∨ A₁ (rev r) := fun r ↦ (hcov (rev r)).symm
    have hB20 : A₁ (rev f0) := by change A₁ ⟨m - 1 - 0, _⟩; simpa [fm] using h1m
    have hB1m : A₂ (rev fm) := by
      have : rev fm = f0 := Fin.ext (by dsimp [rev, fm, f0]; omega)
      rwa [this]
    have hnB2m : ¬ A₁ (rev fm) := by
      have : rev fm = f0 := Fin.ext (by dsimp [rev, fm, f0]; omega)
      rwa [this]
    rcases hhalf (fun r ↦ A₂ (rev r)) (fun r ↦ A₁ (rev r)) hB1
        (by rw [hcard_rev]; exact hc2) (by rw [hcard_rev]; exact hc1) hB20 hB1m hnB2m with
      ⟨k, hk, h1k, h1le, h2ge⟩ | ⟨_, _, i, j, hi, hij, hj, h1i, h1j⟩ |
      ⟨_, _, i, j, hi, hij, hj, h2i, h1j⟩ | ⟨_, _, _, _, h11, hno1⟩
    · have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hsub : Finset.univ.filter A₁ ⊆ {fm} := by
          intro r hr; rw [Finset.mem_singleton]
          have := h1le (rev r) (by rw [hrev_inv]; exact (Finset.mem_filter.mp hr).2); dsimp [rev] at this
          exact Fin.ext (by dsimp [fm]; omega)
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
      by_cases hA2k' : A₂ ⟨m - 1 - k, by omega⟩
      · refine Case4Outcome.planar1 (m - 1 - k) (by omega) hA2k' (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · have := h2ge (rev r) (by rwa [hrev_inv]); dsimp [rev] at this; omega
        · have := h1le (rev r) (by rwa [hrev_inv]); dsimp [rev] at this; omega
      · have hA2p : A₂ ⟨m - 2 - k, by omega⟩ := by
          rcases hcov ⟨m - 2 - k, by omega⟩ with h1 | h2
          · exfalso; have := h1le (rev ⟨m - 2 - k, by omega⟩) (by rwa [hrev_inv]); dsimp [rev] at this; omega
          · exact h2
        refine Case4Outcome.planar1 (m - 2 - k) (by omega) hA2p (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · have hle := h2ge (rev r) (by rwa [hrev_inv]); dsimp [rev] at hle
          have hne : r.val ≠ m - 1 - k := fun h ↦ hA2k' (by have hr' : r = ⟨m - 1 - k, by omega⟩ := Fin.ext h; rwa [← hr'])
          omega
        · have := h1le (rev r) (by rwa [hrev_inv]); dsimp [rev] at this; omega
    · exact Case4Outcome.obs4A2 h20 h2m (rev j) (rev i) (by dsimp [rev]; omega) (by dsimp [rev]; omega)
        (by dsimp [rev]; omega) h1j h1i
    · exact Case4Outcome.obs4D1 h20 h1m (rev j) (rev i) (by dsimp [rev]; omega) (by dsimp [rev]; omega)
        (by dsimp [rev]; omega) h1j h2i
    · refine Case4Outcome.obs4B2R h1m h2m h20 h10 ?_ (fun r hr h1r ↦ ?_)
      · have : rev ⟨1, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp [rev]; omega)
        rwa [← this]
      · exact hno1 (rev r) (by dsimp [rev]; omega) (by rwa [hrev_inv])
  · -- ¬h10, h20, h1m, ¬h2m: DIRECT hhalf A₁ A₂!
    rcases hhalf A₁ A₂ hcov hc1 hc2 h20 h1m h2m with
      ⟨k, hk, h2k, h2le, h1ge⟩ | ⟨h10', _, _, _, _, _, _, _, _⟩ |
      ⟨h20', h1m', i, j, hi, hij, hj, h1i, h2j⟩ | ⟨h10', _, _, _, _, _⟩
    · exact Case4Outcome.planar1 k hk h2k h2le h1ge
    · exact absurd h10' h10
    · exact Case4Outcome.obs4D1 h20' h1m' i j hi hij hj h1i h2j
    · exact absurd h10' h10
  · -- ¬h10, h20, ¬h1m, h2m: A₁ avoids BOTH 0 and m - 1!
    have h1lt : 1 < (Finset.univ.filter A₁).card := by omega
    rcases Finset.one_lt_card.mp h1lt with ⟨a, ha, b, hb, hab⟩
    have ha1 : A₁ a := (Finset.mem_filter.mp ha).2
    have hb1 : A₁ b := (Finset.mem_filter.mp hb).2
    have ha_ne0 : a.val ≠ 0 := fun h ↦ h10 (by have ha' : a = f0 := Fin.ext h; rwa [← ha'])
    have ha_nem : a.val ≠ m - 1 := fun h ↦ h1m (by have ha' : a = fm := Fin.ext h; rwa [← ha'])
    have hb_ne0 : b.val ≠ 0 := fun h ↦ h10 (by have hb' : b = f0 := Fin.ext h; rwa [← hb'])
    have hb_nem : b.val ≠ m - 1 := fun h ↦ h1m (by have hb' : b = fm := Fin.ext h; rwa [← hb'])
    by_cases hlt : a.val < b.val
    · exact Case4Outcome.obs4A2 h20 h2m a b (by omega) hlt (by omega) ha1 hb1
    · exact Case4Outcome.obs4A2 h20 h2m b a (by omega) (by have := Fin.val_ne_of_ne hab; omega) (by omega) hb1 ha1
  · exact absurd (hcov fm) (by tauto)
  · exact absurd (hcov f0) (by tauto)
  · exact absurd (hcov f0) (by tauto)
  · exact absurd (hcov f0) (by tauto)
  · exact absurd (hcov f0) (by tauto)

end Case4Dichotomy


/-! ## Part 3: Unified Case 4 K_{3,3} contradiction theorem on facial cycle C -/

section Case4K33

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **Unified K_{3,3} contradiction on facial cycle C for Case 4 (handles BothShared, 4A, and 4D!):**
Given a cycle C = (uC, wC : Fin n → ...) with 2 ≤ n, 1 ≤ q ≤ t < p ≤ n,
uC t = u₀, u₁ ≠ u₂, uC r ∉ {u₁, u₂} for r ≥ 1,
perfect matching pmG of G with pmG u₁ = w₀, pmG u₂ = wC 0, pmG (uC r) = wC r (r ≥ 1),
G.adj u₀ w₀, G.adj u₁ w₀, G.adj u₂ w₀,
cycle edges hadj_next : ∀ r ≥ 1, G.adj (uC r) (wC ((r + 1) % n)),
and two disjoint AltChains L₁ (from u₁ to wC (p % n)) and L₂ (from u_ear to wC q)
avoiding {u₁, u₂} ∪ {uC r | 1 ≤ r < n},
where either:
- u1_on_A = true (BothShared / 4D1): G.adj u₁ (wC 1) and L₂ starts at u₂; or
- u1_on_A = false (4A2): G.adj u₂ (wC 1) and L₂ starts at u₁;
then G is NOT Pfaffian! -/
theorem not_pfaffian_bicW_case4_k33 {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (u₀ u₁ u₂ : U) (w₀ : W)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hadj00 : G.adj u₀ w₀) (hadj10 : G.adj u₁ w₀) (hadj20 : G.adj u₂ w₀)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (hpm1 : pmG u₁ = w₀)
    (n : ℕ) (hn : 2 ≤ n)
    (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpm2 : pmG u₂ = wC ⟨0, by omega⟩)
    (huC_ne1 : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₁)
    (huC_ne2 : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₂)
    (hpmC : ∀ r : Fin n, 1 ≤ r.val → pmG (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, 1 ≤ r.val → G.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (q t p : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (htp : t < p) (hpn : p ≤ n)
    (huCt : uC ⟨t, by omega⟩ = u₀)
    (u1_on_A : Bool)
    (hadj_A1 : G.adj (if u1_on_A then u₁ else u₂) (wC ⟨1, by omega⟩))
    (L₁ L₂ : List U)
    (hL₁ : AltChain G pmG u₁ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) L₁)
    (hL₂ : AltChain G pmG (if u1_on_A then u₂ else u₁) (wC ⟨q, by omega⟩) L₂)
    (hL₁_ne1 : ∀ v ∈ L₁, v ≠ u₁) (hL₁_ne2 : ∀ v ∈ L₁, v ≠ u₂)
    (hL₂_ne1 : ∀ v ∈ L₂, v ≠ u₁) (hL₂_ne2 : ∀ v ∈ L₂, v ≠ u₂)
    (hL₁_notC : ∀ v ∈ L₁, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hL₂_notC : ∀ v ∈ L₂, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hL12_disj : ∀ v ∈ L₁, v ∉ L₂) :
    False := by
  classical
  let fq : Fin n := ⟨q, by omega⟩
  let ft : Fin n := ⟨t, by omega⟩
  let fp : Fin n := ⟨p % n, Nat.mod_lt _ (by omega)⟩
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have hfp_ne_fq : fp ≠ fq := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [fp, fq] at hv
    by_cases hpe : p = n
    · rw [hpe, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hwC_ne_w0 : ∀ r : Fin n, wC r ≠ w₀ := by
    intro r heq
    by_cases hr0 : r.val = 0
    · have : r = f0 := Fin.ext hr0
      rw [this] at heq
      exact hu12 (pmG.injective (hpm1.trans (heq.symm.trans hpm2.symm)))
    · exact huC_ne1 r (by omega) (pmG.injective ((hpmC r (by omega)).trans (heq.trans hpm1.symm)))
  let fU : Fin 3 → U := fun a ↦ if a = 0 then u₁ else if a = 1 then u₂ else u₀
  let fW : Fin 3 → W := fun b ↦ if b = 0 then w₀ else if b = 1 then wC fq else wC fp
  have hfU_inj : Function.Injective fU := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    · exact absurd hab hu12
    · exact absurd hab.symm hu01
    · exact absurd hab.symm hu12
    · exact absurd hab.symm hu02
    · exact absurd hab hu01
    · exact absurd hab hu02
  have hfW_inj : Function.Injective fW := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    · exact absurd hab.symm (hwC_ne_w0 fq)
    · exact absurd hab.symm (hwC_ne_w0 fp)
    · exact absurd hab (hwC_ne_w0 fq)
    · exact absurd (hwC_inj hab).symm hfp_ne_fq
    · exact absurd hab (hwC_ne_w0 fp)
    · exact absurd (hwC_inj hab) hfp_ne_fq
  let ιU : Fin 3 ↪ U := ⟨fU, hfU_inj⟩
  let ιW : Fin 3 ↪ W := ⟨fW, hfW_inj⟩
  let shiftCond (r : Fin n) : Prop := (q ≤ r.val ∧ r.val < t) ∨ (p ≤ r.val ∧ r.val < n)
  let M_fn : U → W := fun u ↦
    if h : ∃ r : Fin n, 1 ≤ r.val ∧ u = uC r ∧ shiftCond r then
      wC ⟨(h.choose.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    else pmG u
  have hM_fn_shift : ∀ r : Fin n, 1 ≤ r.val → shiftCond r →
      M_fn (uC r) = wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro r hr hsc
    dsimp only [M_fn]
    rw [dif_pos ⟨r, hr, rfl, hsc⟩]
    have hch : (⟨r, hr, rfl, hsc⟩ : ∃ r' : Fin n, 1 ≤ r'.val ∧ uC r = uC r' ∧ shiftCond r').choose = r :=
      (huC_inj (Exists.choose_spec (⟨r, hr, rfl, hsc⟩ : ∃ r' : Fin n, 1 ≤ r'.val ∧ uC r = uC r' ∧ shiftCond r')).2.1).symm
    congr 1; ext; simp [hch]
  have hM_fn_keep : ∀ u : U, (∀ r : Fin n, 1 ≤ r.val → u = uC r → ¬ shiftCond r) →
      M_fn u = pmG u := by
    intro u hu
    dsimp only [M_fn]
    rw [dif_neg]; rintro ⟨r, hr, heq, hsc⟩; exact hu r hr heq hsc
  have hM_fn_adj : ∀ u : U, G.adj u (M_fn u) := by
    intro u
    by_cases h : ∃ r : Fin n, 1 ≤ r.val ∧ u = uC r ∧ shiftCond r
    · rcases h with ⟨r, hr, rfl, hsc⟩
      rw [hM_fn_shift r hr hsc]; exact hadj_next r hr
    · push Not at h
      rw [hM_fn_keep u (fun r hr heq ↦ h r hr heq)]; exact hpmG u
  have hM_fn_out : ∀ u : U, u ∉ Set.range ιU → M_fn u ∉ Set.range ιW := by
    intro u hu hmem
    rcases hmem with ⟨b, hb⟩
    have hu1 : u ≠ u₁ := fun h ↦ hu ⟨0, by simp [ιU, fU, h]⟩
    have hu2 : u ≠ u₂ := fun h ↦ hu ⟨1, by simp [ιU, fU, h]⟩
    have hu0 : u ≠ u₀ := fun h ↦ hu ⟨2, by simp [ιU, fU, h]⟩
    by_cases h : ∃ r : Fin n, 1 ≤ r.val ∧ u = uC r ∧ shiftCond r
    · rcases h with ⟨r, hr, rfl, hsc⟩
      rw [hM_fn_shift r hr hsc] at hb
      fin_cases b <;> simp [ιW, fW] at hb
      · exact hwC_ne_w0 _ hb.symm
      · have hv := congrArg Fin.val (hwC_inj hb)
        dsimp [fq] at hv
        rcases hsc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        · by_cases hrn : r.val + 1 = n
          · rw [hrn, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hv := congrArg Fin.val (hwC_inj hb)
        dsimp only [fp] at hv
        rcases hsc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hrm : (r.val + 1) % n = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hrm] at hv
          by_cases hpn' : p = n
          · rw [hpn', Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have hp_lt : p < n := by omega
          rw [Nat.mod_eq_of_lt hp_lt] at hv
          by_cases hrn : r.val + 1 = n
          · rw [hrn, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · push Not at h
      rw [hM_fn_keep u (fun r hr heq ↦ h r hr heq)] at hb
      fin_cases b <;> simp [ιW, fW] at hb
      · exact hu1 (pmG.injective (hb.symm.trans hpm1.symm))
      · have heq : u = uC fq := pmG.injective (hb.symm.trans (hpmC fq hq1).symm)
        by_cases hqlt : q < t
        · exact h fq hq1 heq (Or.inl ⟨le_rfl, hqlt⟩)
        · have : fq = ft := Fin.ext (by dsimp [fq, ft]; omega)
          exact hu0 (heq.trans (this ▸ huCt))
      · by_cases hpn' : p = n
        · have hfp0 : fp = f0 := Fin.ext (by dsimp [fp, f0]; rw [hpn', Nat.mod_self])
          rw [hfp0] at hb
          exact hu2 (pmG.injective (hb.symm.trans hpm2.symm))
        · have hfp_val : fp.val = p := Nat.mod_eq_of_lt (by omega)
          have hfp_pos : 1 ≤ fp.val := by omega
          have heq : u = uC fp := pmG.injective (hb.symm.trans (hpmC fp hfp_pos).symm)
          exact h fp hfp_pos heq (Or.inr ⟨by omega, by omega⟩)
  have hM_fn_inj : ∀ x y : U, x ∉ Set.range ιU → y ∉ Set.range ιU → M_fn x = M_fn y → x = y := by
    intro x y hx hy heq
    have hx2 : x ≠ u₂ := fun h ↦ hx ⟨1, by simp [ιU, fU, h]⟩
    have hx0 : x ≠ u₀ := fun h ↦ hx ⟨2, by simp [ιU, fU, h]⟩
    have hy2 : y ≠ u₂ := fun h ↦ hy ⟨1, by simp [ιU, fU, h]⟩
    have hy0 : y ≠ u₀ := fun h ↦ hy ⟨2, by simp [ιU, fU, h]⟩
    by_cases h1 : ∃ r₁ : Fin n, 1 ≤ r₁.val ∧ x = uC r₁ ∧ shiftCond r₁ <;>
    by_cases h2 : ∃ r₂ : Fin n, 1 ≤ r₂.val ∧ y = uC r₂ ∧ shiftCond r₂
    · rcases h1 with ⟨r₁, hr1, rfl, hsc1⟩; rcases h2 with ⟨r₂, hr2, rfl, hsc2⟩
      rw [hM_fn_shift r₁ hr1 hsc1, hM_fn_shift r₂ hr2 hsc2] at heq
      have hv := congrArg Fin.val (hwC_inj heq)
      dsimp at hv
      have hmod_inj : ∀ a b : ℕ, 1 ≤ a → a < n → 1 ≤ b → b < n → (a + 1) % n = (b + 1) % n → a = b := by
        intro a b ha1 ha2 hb1 hb2 hmod
        by_cases ha : a + 1 = n <;> by_cases hb : b + 1 = n
        · omega
        · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [hb, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      exact congrArg uC (Fin.ext (hmod_inj r₁.val r₂.val hr1 r₁.isLt hr2 r₂.isLt hv))
    · rcases h1 with ⟨r₁, hr1, rfl, hsc1⟩; push Not at h2
      rw [hM_fn_shift r₁ hr1 hsc1, hM_fn_keep y (fun r hr h' ↦ h2 r hr h')] at heq
      let r1' : Fin n := ⟨(r₁.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      by_cases hr1n : r₁.val + 1 = n
      · have hr1'0 : r1' = f0 := Fin.ext (by dsimp [r1', f0]; rw [hr1n, Nat.mod_self])
        rw [show (⟨(r₁.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = f0 from hr1'0] at heq
        exact absurd (pmG.injective (heq.symm.trans hpm2.symm)) hy2
      · have hr1'_val : r1'.val = r₁.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hr1'_pos : 1 ≤ r1'.val := by omega
        have hy_eq : y = uC r1' := pmG.injective (heq.symm.trans (hpmC r1' hr1'_pos).symm)
        rcases hsc1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · by_cases heqt : r₁.val + 1 = t
          · exact absurd (hy_eq.trans (by have : r1' = ft := Fin.ext (by dsimp [ft]; omega); rw [this, huCt])) hy0
          · exact absurd (Or.inl ⟨by omega, by omega⟩) (h2 r1' hr1'_pos hy_eq)
        · exact absurd (Or.inr ⟨by omega, by omega⟩) (h2 r1' hr1'_pos hy_eq)
    · push Not at h1; rcases h2 with ⟨r₂, hr2, rfl, hsc2⟩
      rw [hM_fn_keep x (fun r hr h' ↦ h1 r hr h'), hM_fn_shift r₂ hr2 hsc2] at heq
      let r2' : Fin n := ⟨(r₂.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      by_cases hr2n : r₂.val + 1 = n
      · have hr2'0 : r2' = f0 := Fin.ext (by dsimp [r2', f0]; rw [hr2n, Nat.mod_self])
        rw [show (⟨(r₂.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = f0 from hr2'0] at heq
        exact absurd (pmG.injective (heq.trans hpm2.symm)) hx2
      · have hr2'_val : r2'.val = r₂.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hr2'_pos : 1 ≤ r2'.val := by omega
        have hx_eq : x = uC r2' := pmG.injective (heq.trans (hpmC r2' hr2'_pos).symm)
        rcases hsc2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · by_cases heqt : r₂.val + 1 = t
          · exact absurd (hx_eq.trans (by have : r2' = ft := Fin.ext (by dsimp [ft]; omega); rw [this, huCt])) hx0
          · exact absurd (Or.inl ⟨by omega, by omega⟩) (h1 r2' hr2'_pos hx_eq)
        · exact absurd (Or.inr ⟨by omega, by omega⟩) (h1 r2' hr2'_pos hx_eq)
    · push Not at h1 h2
      rw [hM_fn_keep x (fun r hr h' ↦ h1 r hr h'), hM_fn_keep y (fun r hr h' ↦ h2 r hr h')] at heq
      exact pmG.injective heq
  let fRest : {u : U // u ∉ Set.range ιU} → {w : W // w ∉ Set.range ιW} :=
    fun u ↦ ⟨M_fn u.1, hM_fn_out u.1 u.2⟩
  have hfRest_inj : Function.Injective fRest := fun a b h ↦
    Subtype.ext (hM_fn_inj a.1 b.1 a.2 b.2 (congrArg Subtype.val h))
  have hcard_eq : Fintype.card {u : U // u ∉ Set.range ιU} = Fintype.card {w : W // w ∉ Set.range ιW} := by
    have hU3 : Fintype.card {u : U // u ∈ Set.range ιU} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιU ιU.injective).symm, Fintype.card_fin]
    have hW3 : Fintype.card {w : W // w ∈ Set.range ιW} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιW ιW.injective).symm, Fintype.card_fin]
    have hU := Fintype.card_subtype_compl (fun u : U ↦ u ∈ Set.range ιU)
    have hW := Fintype.card_subtype_compl (fun w : W ↦ w ∈ Set.range ιW)
    have hUW : Fintype.card U = Fintype.card W := Fintype.card_congr pmG
    omega
  let M_rest : {u : U // u ∉ Set.range ιU} ≃ {w : W // w ∉ Set.range ιW} :=
    Equiv.ofBijective fRest ((Fintype.bijective_iff_injective_and_card fRest).mpr ⟨hfRest_inj, hcard_eq⟩)
  let K₀ : BipGraph (Fin 3) (Fin 3) := { adj := fun _ _ ↦ False, decAdj := inferInstance }
  let cs : ConformalSubgraph K₀ G :=
    { ιU := ιU
      ιW := ιW
      map_adj := fun _ _ h ↦ False.elim h
      M_rest := M_rest
      M_rest_adj := fun u ↦ hM_fn_adj u.1 }
  have hM_rest_val : ∀ (u : U) (hu : u ∉ Set.range ιU), (cs.M_rest ⟨u, hu⟩).1 = M_fn u :=
    fun _ _ ↦ rfl
  let L_q : List U := (List.finRange (t - q)).map (fun s ↦ uC ⟨t - 1 - s.val, by omega⟩)
  let L_p : List U := (List.finRange (n - p)).map (fun s ↦ uC ⟨n - 1 - s.val, by omega⟩)
  let L_tp : List U := (List.finRange (p - t - 1)).map (fun s ↦ uC ⟨t + 1 + s.val, by omega⟩)
  let L_1q : List U := (List.finRange (q - 1)).map (fun s ↦ uC ⟨1 + s.val, by omega⟩)
  have hch_q : AltChain G M_fn u₀ (wC fq) L_q := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [L_q]; rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro a _ b _ hab; have := congrArg Fin.val (huC_inj hab); dsimp at this; exact Fin.ext (by omega)
    · intro hlen
      have hqt' : q = t := by simp [L_q] at hlen; omega
      have : fq = ft := Fin.ext (by dsimp [fq, ft]; omega)
      rw [← huCt, this, ← hpmC ft (by dsimp [ft]; omega)]; exact hpmG _
    · intro hpos
      have hlt : q < t := by simp [L_q] at hpos; omega
      simp only [L_q, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hM_fn_shift ⟨t - 1 - 0, by omega⟩ (by dsimp; omega) (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)]
      have heq : (⟨(t - 1 - 0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ft :=
        Fin.ext (by dsimp [ft]; rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt (by omega)])
      rw [heq, ← hpmC ft (by dsimp [ft]; omega), huCt]; exact hpmG _
    · intro s hs
      have hs' : s + 1 < t - q := by simp [L_q] at hs; exact hs
      simp only [L_q, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hM_fn_shift ⟨t - 1 - (s + 1), by omega⟩ (by dsimp; omega) (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)]
      have heq : (⟨(t - 1 - (s + 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t - 1 - s, by omega⟩ :=
        Fin.ext (by dsimp; rw [show t - 1 - (s + 1) + 1 = t - 1 - s by omega, Nat.mod_eq_of_lt (by omega)])
      rw [heq, ← hpmC _ (by dsimp; omega)]; exact hpmG _
    · intro hpos
      have hlt : q < t := by simp [L_q] at hpos; omega
      simp only [L_q, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_map, List.length_finRange]
      have heq : (⟨t - 1 - (t - q - 1), by omega⟩ : Fin n) = fq := Fin.ext (by dsimp [fq]; omega)
      rw [heq, ← hpmC fq hq1]; exact hpmG _
  have hch_p : AltChain G M_fn u₂ (wC fp) L_p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [L_p]; rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro a _ b _ hab; have := congrArg Fin.val (huC_inj hab); dsimp at this; exact Fin.ext (by omega)
    · intro hlen
      have hpn' : p = n := by simp [L_p] at hlen; omega
      have : fp = f0 := Fin.ext (by dsimp [fp, f0]; rw [hpn', Nat.mod_self])
      rw [this, ← hpm2]; exact hpmG u₂
    · intro hpos
      have hlt : p < n := by simp [L_p] at hpos; omega
      simp only [L_p, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hM_fn_shift ⟨n - 1 - 0, by omega⟩ (by dsimp; omega) (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)]
      have heq : (⟨(n - 1 - 0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = f0 :=
        Fin.ext (by dsimp [f0]; rw [show n - 1 + 1 = n by omega, Nat.mod_self])
      rw [heq, ← hpm2]; exact hpmG u₂
    · intro s hs
      have hs' : s + 1 < n - p := by simp [L_p] at hs; exact hs
      simp only [L_p, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hM_fn_shift ⟨n - 1 - (s + 1), by omega⟩ (by dsimp; omega) (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)]
      have heq : (⟨(n - 1 - (s + 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1 - s, by omega⟩ :=
        Fin.ext (by dsimp; rw [show n - 1 - (s + 1) + 1 = n - 1 - s by omega, Nat.mod_eq_of_lt (by omega)])
      rw [heq, ← hpmC _ (by dsimp; omega)]; exact hpmG _
    · intro hpos
      have hlt : p < n := by simp [L_p] at hpos; omega
      simp only [L_p, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_map, List.length_finRange]
      have heq : (⟨n - 1 - (n - p - 1), by omega⟩ : Fin n) = fp :=
        Fin.ext (by dsimp [fp]; rw [Nat.mod_eq_of_lt hlt]; omega)
      rw [heq, ← hpmC fp (by dsimp [fp]; rw [Nat.mod_eq_of_lt hlt]; omega)]; exact hpmG _
  have hch_tp : AltChain G M_fn u₀ (wC fp) L_tp := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [L_tp]; rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro a _ b _ hab; have := congrArg Fin.val (huC_inj hab); dsimp at this; exact Fin.ext (by omega)
    · intro hlen
      have hpt1 : p = t + 1 := by simp [L_tp] at hlen; omega
      have h1 := hadj_next ft (by dsimp [ft]; omega)
      have heq : (⟨(ft.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = fp :=
        Fin.ext (by dsimp [ft, fp]; rw [hpt1])
      rwa [huCt, heq] at h1
    · intro hpos
      have hlt : t + 1 < p := by simp [L_tp] at hpos; omega
      simp only [L_tp, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hM_fn_keep _ (fun r _ hr hsc ↦ by have := congrArg Fin.val (huC_inj hr); dsimp [shiftCond] at this hsc ⊢; rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
          hpmC _ (by dsimp; omega)]
      have h1 := hadj_next ft (by dsimp [ft]; omega)
      have heq : (⟨(ft.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t + 1 + 0, by omega⟩ :=
        Fin.ext (by dsimp [ft]; rw [Nat.mod_eq_of_lt (by omega)])
      rwa [huCt, heq] at h1
    · intro s hs
      have hs' : s + 1 < p - t - 1 := by simp [L_tp] at hs; exact hs
      simp only [L_tp, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hM_fn_keep _ (fun r _ hr hsc ↦ by have := congrArg Fin.val (huC_inj hr); dsimp [shiftCond] at this hsc ⊢; rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
          hpmC _ (by dsimp; omega)]
      have h1 := hadj_next ⟨t + 1 + s, by omega⟩ (by dsimp; omega)
      have heq : (⟨(t + 1 + s + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t + 1 + (s + 1), by omega⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rwa [heq] at h1
    · intro hpos
      have hlt : t + 1 < p := by simp [L_tp] at hpos; omega
      simp only [L_tp, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_map, List.length_finRange]
      have h1 := hadj_next ⟨t + 1 + (p - t - 1 - 1), by omega⟩ (by dsimp; omega)
      have heq : (⟨(t + 1 + (p - t - 1 - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = fp :=
        Fin.ext (by dsimp [fp]; congr 1; omega)
      rwa [heq] at h1
  have hch_1q : AltChain G M_fn (if u1_on_A then u₁ else u₂) (wC fq) L_1q := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [L_1q]; rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro a _ b _ hab; have := congrArg Fin.val (huC_inj hab); dsimp at this; exact Fin.ext (by omega)
    · intro hlen
      have hq1' : q = 1 := by simp [L_1q] at hlen; omega
      have : fq = f1 := Fin.ext (by dsimp [fq, f1]; omega)
      rwa [this]
    · intro hpos
      have hlt : 1 < q := by simp [L_1q] at hpos; omega
      simp only [L_1q, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hM_fn_keep _ (fun r _ hr hsc ↦ by have := congrArg Fin.val (huC_inj hr); dsimp [shiftCond] at this hsc ⊢; rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
          hpmC _ (by dsimp; omega)]
      exact hadj_A1
    · intro s hs
      have hs' : s + 1 < q - 1 := by simp [L_1q] at hs; exact hs
      simp only [L_1q, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hM_fn_keep _ (fun r _ hr hsc ↦ by have := congrArg Fin.val (huC_inj hr); dsimp [shiftCond] at this hsc ⊢; rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
          hpmC _ (by dsimp; omega)]
      have h1 := hadj_next ⟨1 + s, by omega⟩ (by dsimp; omega)
      have heq : (⟨(1 + s + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1 + (s + 1), by omega⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rwa [heq] at h1
    · intro hpos
      have hlt : 1 < q := by simp [L_1q] at hpos; omega
      simp only [L_1q, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_map, List.length_finRange]
      have h1 := hadj_next ⟨1 + (q - 1 - 1), by omega⟩ (by dsimp; omega)
      have heq : (⟨(1 + (q - 1 - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = fq :=
        Fin.ext (by dsimp [fq]; rw [show 1 + (q - 1 - 1) + 1 = q by omega, Nat.mod_eq_of_lt (by omega)])
      rwa [heq] at h1
  have hM_eq_pm_L₁ : ∀ v ∈ L₁, M_fn v = pmG v := fun v hv ↦
    hM_fn_keep v (fun r hr heq _ ↦ hL₁_notC v hv r hr heq)
  have hM_eq_pm_L₂ : ∀ v ∈ L₂, M_fn v = pmG v := fun v hv ↦
    hM_fn_keep v (fun r hr heq _ ↦ hL₂_notC v hv r hr heq)
  have hch_L₁ : AltChain G M_fn u₁ (wC fp) L₁ :=
    ⟨hL₁.nodup, hL₁.empty_adj, fun hp ↦ by rw [hM_eq_pm_L₁ _ (List.getElem_mem _)]; exact hL₁.head_adj hp,
     fun s hs ↦ by rw [hM_eq_pm_L₁ _ (List.getElem_mem _)]; exact hL₁.mid_adj s hs, hL₁.last_adj⟩
  have hch_L₂ : AltChain G M_fn (if u1_on_A then u₂ else u₁) (wC fq) L₂ :=
    ⟨hL₂.nodup, hL₂.empty_adj, fun hp ↦ by rw [hM_eq_pm_L₂ _ (List.getElem_mem _)]; exact hL₂.head_adj hp,
     fun s hs ↦ by rw [hM_eq_pm_L₂ _ (List.getElem_mem _)]; exact hL₂.mid_adj s hs, hL₂.last_adj⟩
  have hout_L₁ : ∀ v ∈ L₁, v ∉ Set.range ιU := by
    intro v hv ⟨a, ha⟩
    fin_cases a <;> simp [ιU, fU] at ha
    · exact hL₁_ne1 v hv ha.symm
    · exact hL₁_ne2 v hv ha.symm
    · exact hL₁_notC v hv ft (by dsimp [ft]; omega) (ha.symm.trans huCt.symm)
  have hout_L₂ : ∀ v ∈ L₂, v ∉ Set.range ιU := by
    intro v hv ⟨a, ha⟩
    fin_cases a <;> simp [ιU, fU] at ha
    · exact hL₂_ne1 v hv ha.symm
    · exact hL₂_ne2 v hv ha.symm
    · exact hL₂_notC v hv ft (by dsimp [ft]; omega) (ha.symm.trans huCt.symm)
  have hout_cyc : ∀ r : Fin n, 1 ≤ r.val → r.val ≠ t → uC r ∉ Set.range ιU := by
    intro r hr hne ⟨a, ha⟩
    fin_cases a <;> simp [ιU, fU] at ha
    · exact huC_ne1 r hr ha.symm
    · exact huC_ne2 r hr ha.symm
    · exact hne (congrArg Fin.val (huC_inj (ha.symm.trans huCt.symm)))
  have hsub_q : ∀ v ∈ L_q, v ∉ Set.range ιU := by
    intro v hv; dsimp only [L_q] at hv; rw [List.mem_map] at hv
    rcases hv with ⟨s, _, rfl⟩; exact hout_cyc _ (by dsimp; omega) (by dsimp; omega)
  have hsub_p : ∀ v ∈ L_p, v ∉ Set.range ιU := by
    intro v hv; dsimp only [L_p] at hv; rw [List.mem_map] at hv
    rcases hv with ⟨s, _, rfl⟩; exact hout_cyc _ (by dsimp; omega) (by dsimp; omega)
  have hsub_tp : ∀ v ∈ L_tp, v ∉ Set.range ιU := by
    intro v hv; dsimp only [L_tp] at hv; rw [List.mem_map] at hv
    rcases hv with ⟨s, _, rfl⟩; exact hout_cyc _ (by dsimp; omega) (by dsimp; omega)
  have hsub_1q : ∀ v ∈ L_1q, v ∉ Set.range ιU := by
    intro v hv; dsimp only [L_1q] at hv; rw [List.mem_map] at hv
    rcases hv with ⟨s, _, rfl⟩; exact hout_cyc _ (by dsimp; omega) (by dsimp; omega)
  let mkNil : ∀ (a b : Fin 3), G.adj (cs.ιU a) (cs.ιW b) → MathLean.Erdos151.D4.AltPath cs a b :=
    fun a b hadj ↦ AltChain.toAltPath cs a b M_fn []
      ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ absurd h (Nat.lt_irrefl 0),
       fun _ h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  let Ps : ∀ (a b : Fin 3), MathLean.Erdos151.D4.AltPath cs a b := fun a b ↦
    match a, b with
    | 0, 0 => mkNil 0 0 (by simpa [cs, ιU, ιW, fU, fW] using hadj10)
    | 1, 0 => mkNil 1 0 (by simpa [cs, ιU, ιW, fU, fW] using hadj20)
    | 2, 0 => mkNil 2 0 (by simpa [cs, ιU, ιW, fU, fW] using hadj00)
    | 2, 1 => AltChain.toAltPath cs 2 1 M_fn L_q hch_q hsub_q (fun v hv ↦ hM_rest_val v (hsub_q v hv))
    | 1, 2 => AltChain.toAltPath cs 1 2 M_fn L_p hch_p hsub_p (fun v hv ↦ hM_rest_val v (hsub_p v hv))
    | 2, 2 => AltChain.toAltPath cs 2 2 M_fn L_tp hch_tp hsub_tp (fun v hv ↦ hM_rest_val v (hsub_tp v hv))
    | 0, 2 => AltChain.toAltPath cs 0 2 M_fn L₁ hch_L₁ hout_L₁ (fun v hv ↦ hM_rest_val v (hout_L₁ v hv))
    | 0, 1 =>
      if h : u1_on_A = true then
        AltChain.toAltPath cs 0 1 M_fn L_1q (by simpa [h, cs, ιU, ιW, fU, fW] using hch_1q) hsub_1q (fun v hv ↦ hM_rest_val v (hsub_1q v hv))
      else
        AltChain.toAltPath cs 0 1 M_fn L₂ (by simpa [h, cs, ιU, ιW, fU, fW] using hch_L₂) hout_L₂ (fun v hv ↦ hM_rest_val v (hout_L₂ v hv))
    | 1, 1 =>
      if h : u1_on_A = true then
        AltChain.toAltPath cs 1 1 M_fn L₂ (by simpa [h, cs, ιU, ιW, fU, fW] using hch_L₂) hout_L₂ (fun v hv ↦ hM_rest_val v (hout_L₂ v hv))
      else
        AltChain.toAltPath cs 1 1 M_fn L_1q (by simpa [h, cs, ιU, ιW, fU, fW] using hch_1q) hsub_1q (fun v hv ↦ hM_rest_val v (hsub_1q v hv))
  have hdisj : ∀ (a₁ b₁ a₂ b₂ : Fin 3), (a₁, b₁) ≠ (a₂, b₂) →
      ∀ x y, (Ps a₁ b₁).us x ≠ (Ps a₂ b₂).us y := by
    intro a₁ b₁ a₂ b₂ hne x y hxy
    have hval : ((Ps a₁ b₁).us x).1 = ((Ps a₂ b₂).us y).1 := congrArg Subtype.val hxy
    let tag : U → Fin 3 × Fin 3 := fun u ↦
      if u ∈ L₁ then (0, 2)
      else if u ∈ L₂ then (if u1_on_A then (1, 1) else (0, 1))
      else if ∃ r : Fin n, u = uC r ∧ 1 ≤ r.val ∧ r.val < q then (if u1_on_A then (0, 1) else (1, 1))
      else if ∃ r : Fin n, u = uC r ∧ q ≤ r.val ∧ r.val < t then (2, 1)
      else if ∃ r : Fin n, u = uC r ∧ t < r.val ∧ r.val < p then (2, 2)
      else (1, 2)
    have htag_L₁ : ∀ u ∈ L₁, tag u = (0, 2) := fun u hu ↦ by simp [tag, hu]
    have htag_L₂ : ∀ u ∈ L₂, tag u = (if u1_on_A then (1, 1) else (0, 1)) := fun u hu ↦ by
      have h1 : u ∉ L₁ := fun h ↦ hL12_disj u h hu
      simp [tag, h1, hu]
    have htag_cyc : ∀ r : Fin n, 1 ≤ r.val →
        (r.val < q → tag (uC r) = (if u1_on_A then (0, 1) else (1, 1))) ∧
        (q ≤ r.val → r.val < t → tag (uC r) = (2, 1)) ∧
        (t < r.val → r.val < p → tag (uC r) = (2, 2)) ∧
        (p ≤ r.val → tag (uC r) = (1, 2)) := by
      intro r hr
      have h1 : uC r ∉ L₁ := fun h ↦ hL₁_notC (uC r) h r hr rfl
      have h2 : uC r ∉ L₂ := fun h ↦ hL₂_notC (uC r) h r hr rfl
      refine ⟨fun hlt ↦ ?_, fun h1' h2' ↦ ?_, fun h1' h2' ↦ ?_, fun hge ↦ ?_⟩
      · dsimp only [tag]; rw [if_neg h1, if_neg h2, if_pos ⟨r, rfl, hr, hlt⟩]
      · have hn1 : ¬ ∃ r' : Fin n, uC r = uC r' ∧ 1 ≤ r'.val ∧ r'.val < q := by
          rintro ⟨r', heq, _, hlt⟩; have := congrArg Fin.val (huC_inj heq); omega
        dsimp only [tag]; rw [if_neg h1, if_neg h2, if_neg hn1, if_pos ⟨r, rfl, h1', h2'⟩]
      · have hn1 : ¬ ∃ r' : Fin n, uC r = uC r' ∧ 1 ≤ r'.val ∧ r'.val < q := by
          rintro ⟨r', heq, _, hlt⟩; have := congrArg Fin.val (huC_inj heq); omega
        have hn2 : ¬ ∃ r' : Fin n, uC r = uC r' ∧ q ≤ r'.val ∧ r'.val < t := by
          rintro ⟨r', heq, _, hlt⟩; have := congrArg Fin.val (huC_inj heq); omega
        dsimp only [tag]; rw [if_neg h1, if_neg h2, if_neg hn1, if_neg hn2, if_pos ⟨r, rfl, h1', h2'⟩]
      · have hn1 : ¬ ∃ r' : Fin n, uC r = uC r' ∧ 1 ≤ r'.val ∧ r'.val < q := by
          rintro ⟨r', heq, _, hlt⟩; have := congrArg Fin.val (huC_inj heq); omega
        have hn2 : ¬ ∃ r' : Fin n, uC r = uC r' ∧ q ≤ r'.val ∧ r'.val < t := by
          rintro ⟨r', heq, _, hlt⟩; have := congrArg Fin.val (huC_inj heq); omega
        have hn3 : ¬ ∃ r' : Fin n, uC r = uC r' ∧ t < r'.val ∧ r'.val < p := by
          rintro ⟨r', heq, _, hlt⟩; have := congrArg Fin.val (huC_inj heq); omega
        dsimp only [tag]; rw [if_neg h1, if_neg h2, if_neg hn1, if_neg hn2, if_neg hn3]
    have htag : ∀ (a b : Fin 3) (z : Fin (Ps a b).len), tag ((Ps a b).us z).1 = (a, b) := by
      intro a b z
      fin_cases a <;> fin_cases b
      · exact nomatch z
      · revert z; cases u1_on_A <;> intro z
        · have hz : ((Ps 0 1).us z).1 ∈ L₂ := List.getElem_mem z.isLt
          rw [htag_L₂ _ hz]; rfl
        · have hz : ((Ps 0 1).us z).1 ∈ L_1q := List.getElem_mem z.isLt
          rw [List.mem_map] at hz; rcases hz with ⟨s, _, hs⟩
          rw [← hs, (htag_cyc ⟨1 + s.val, by omega⟩ (by dsimp; omega)).1 (by dsimp; omega)]; rfl
      · have hz : ((Ps 0 2).us z).1 ∈ L₁ := List.getElem_mem z.isLt
        exact htag_L₁ _ hz
      · exact nomatch z
      · revert z; cases u1_on_A <;> intro z
        · have hz : ((Ps 1 1).us z).1 ∈ L_1q := List.getElem_mem z.isLt
          rw [List.mem_map] at hz; rcases hz with ⟨s, _, hs⟩
          rw [← hs, (htag_cyc ⟨1 + s.val, by omega⟩ (by dsimp; omega)).1 (by dsimp; omega)]; rfl
        · have hz : ((Ps 1 1).us z).1 ∈ L₂ := List.getElem_mem z.isLt
          rw [htag_L₂ _ hz]; rfl
      · have hz : ((Ps 1 2).us z).1 ∈ L_p := List.getElem_mem z.isLt
        rw [List.mem_map] at hz; rcases hz with ⟨s, _, hs⟩
        rw [← hs, (htag_cyc ⟨n - 1 - s.val, by omega⟩ (by dsimp; omega)).2.2.2 (by dsimp; omega)]; rfl
      · exact nomatch z
      · have hz : ((Ps 2 1).us z).1 ∈ L_q := List.getElem_mem z.isLt
        rw [List.mem_map] at hz; rcases hz with ⟨s, _, hs⟩
        rw [← hs, (htag_cyc ⟨t - 1 - s.val, by omega⟩ (by dsimp; omega)).2.1 (by dsimp; omega) (by dsimp; omega)]; rfl
      · have hz : ((Ps 2 2).us z).1 ∈ L_tp := List.getElem_mem z.isLt
        rw [List.mem_map] at hz; rcases hz with ⟨s, _, hs⟩
        rw [← hs, (htag_cyc ⟨t + 1 + s.val, by omega⟩ (by dsimp; omega)).2.2.1 (by dsimp; omega) (by dsimp; omega)]; rfl
    exact hne ((htag a₁ b₁ x).symm.trans (hval ▸ htag a₂ b₂ y))
  exact not_pfaffian_of_k33_minor (hasMatchingMinor_k33_of_nine_altPaths K₀ cs Ps hdisj) hpf

end Case4K33


section Case4Helpers

open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

lemma dirPath_delU_prefix_vec_local {H : BipGraph U W} {u₀ : U}
    (pmG : U ≃ W) (hpmH : ∀ u : U, u ≠ u₀ → H.adj u (pmG u))
    (P : DirPath H pmG) (hPlast : P.last = u₀)
    (t : ℕ) (ht : t + 1 < P.verts.length) :
    let B : Set ({u : U // u ≠ u₀} ⊕ W) :=
      { v | (∃ (s : ℕ) (hs : s < t),
              v = Sum.inl ⟨P.verts[s]'(by omega), fun h ↦ by
                have hlast : P.verts[P.verts.length - 1]'(by omega) = u₀ := by
                  simpa [DirPath.last, List.getLast_eq_getElem] using hPlast
                have := (List.Nodup.getElem_inj_iff P.hnodup).mp (h.trans hlast.symm); omega⟩) ∨
            (∃ (s : ℕ) (hs : s ≤ t), v = Sum.inr (pmG (P.verts[s]'(by omega)))) }
    ∃ xR : SphereMap.Edge (CaseB2.deleteU H u₀) → ZMod 2,
      bdryMap (CaseB2.deleteU H u₀) xR =
        Pi.single (Sum.inr (pmG (P.verts[0]'(by omega)))) (1 : ZMod 2) +
        Pi.single (Sum.inr (pmG (P.verts[t]'(by omega)))) (1 : ZMod 2) ∧
      (∀ a : Dart (CaseB2.deleteU H u₀), a.tail ∉ B → xR a.edge = 0) := by
  classical
  have hne0 : ∀ (s : ℕ) (hs : s + 1 < P.verts.length), P.verts[s]'(by omega) ≠ u₀ := fun s hs h ↦ by
    have hlast : P.verts[P.verts.length - 1]'(by omega) = u₀ := by
      simpa [DirPath.last, List.getLast_eq_getElem] using hPlast
    have := (List.Nodup.getElem_inj_iff P.hnodup).mp (h.trans hlast.symm); omega
  induction t with
  | zero =>
    refine ⟨0, ?_, fun _ _ ↦ rfl⟩
    rw [map_zero]; ext v; simp [zmod2_add_self]
  | succ t ih =>
    rcases ih (by omega) hne0 with ⟨x₀, hbd₀, hsupp₀⟩
    let u_t : {u : U // u ≠ u₀} := ⟨P.verts[t]'(by omega), hne0 t (by omega)⟩
    let w_t : W := pmG u_t.1
    let w_t1 : W := pmG (P.verts[t + 1]'(by omega))
    let e₁ : SphereMap.Edge (CaseB2.deleteU H u₀) := ⟨(u_t, w_t), hpmH u_t.1 u_t.2⟩
    let e₂ : SphereMap.Edge (CaseB2.deleteU H u₀) := ⟨(u_t, w_t1), P.hstep t (by omega)⟩
    refine ⟨x₀ + Pi.single e₁ 1 + Pi.single e₂ 1, ?_, ?_⟩
    · rw [map_add, map_add, hbd₀, bdryMap_single e₁, bdryMap_single e₂]
      ext z; simp only [Pi.add_apply, e₁, e₂, w_t, w_t1, u_t]
      exact (by decide : ∀ a b c d : ZMod 2, (a + b) + (c + b) + (c + d) = a + d) _ _ _ _
    · intro a haB
      simp only [Pi.add_apply, Pi.single_apply]
      have h0 : x₀ a.edge = 0 := by
        apply hsupp₀ a
        intro hmem; apply haB
        rcases hmem with ⟨s, hs, hv⟩ | ⟨s, hs, hv⟩
        · exact Or.inl ⟨s, by omega, hv⟩
        · exact Or.inr ⟨s, by omega, hv⟩
      have h1 : a.edge ≠ e₁ := by
        intro heq; apply haB
        have h1' : a.1.1 = (u_t, w_t) := congrArg Subtype.val heq
        cases hd : a.1.2
        · left; refine ⟨t, by omega, ?_⟩
          rcases a with ⟨⟨⟨u', w'⟩, dir'⟩, _⟩
          dsimp at hd h1'; subst dir'; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩; rfl
        · right; refine ⟨t, by omega, ?_⟩
          rcases a with ⟨⟨⟨u', w'⟩, dir'⟩, _⟩
          dsimp at hd h1'; subst dir'; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩; rfl
      have h2 : a.edge ≠ e₂ := by
        intro heq; apply haB
        have h2' : a.1.1 = (u_t, w_t1) := congrArg Subtype.val heq
        cases hd : a.1.2
        · left; refine ⟨t, by omega, ?_⟩
          rcases a with ⟨⟨⟨u', w'⟩, dir'⟩, _⟩
          dsimp at hd h2'; subst dir'; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩; rfl
        · right; refine ⟨t + 1, le_rfl, ?_⟩
          rcases a with ⟨⟨⟨u', w'⟩, dir'⟩, _⟩
          dsimp at hd h2'; subst dir'; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩; rfl
      simp [h0, h1, h2]

/-- Helper: given two internally disjoint DirPaths P, Q in H ending at u₀ (with pmG u₀ = w₀)
and t < P.verts.length - 1, there is a BipReachAvoiding path in deleteU H u₀ avoiding the
prefix set B of P[0..t] from Sum.inl ⟨P[t], _⟩ to Sum.inr (pmG (Q[0])). -/
private lemma dirPath_delU_reach_via_w0 {H : BipGraph U W} {u₀ : U} {w₀ : W}
    (pmG : U ≃ W) (hpmH : ∀ u : U, u ≠ u₀ → H.adj u (pmG u)) (hpm0 : pmG u₀ = w₀)
    (P Q : DirPath H pmG) (hPlast : P.last = u₀) (hQlast : Q.last = u₀)
    (hQlen : 2 ≤ Q.verts.length)
    (hdisj : ∀ v ∈ P.verts, v ∈ Q.verts → v = u₀)
    (t : ℕ) (ht : t + 1 < P.verts.length) :
    let hPne : ∀ (s : ℕ) (hs : s + 1 < P.verts.length), P.verts[s]'(by omega) ≠ u₀ := fun s hs h ↦ by
      have hlast : P.verts[P.verts.length - 1]'(by omega) = u₀ := by
        simpa [DirPath.last, List.getLast_eq_getElem] using hPlast
      have := (List.Nodup.getElem_inj_iff P.hnodup).mp (h.trans hlast.symm); omega
    let B : Set ({u : U // u ≠ u₀} ⊕ W) :=
      { v | (∃ (s : ℕ) (hs : s < t), v = Sum.inl ⟨P.verts[s]'(by omega), hPne s (by omega)⟩) ∨
            (∃ (s : ℕ) (hs : s ≤ t), v = Sum.inr (pmG (P.verts[s]'(by omega)))) }
    BipReachAvoiding (CaseB2.deleteU H u₀) B
      (Sum.inl ⟨P.verts[t]'(by omega), hPne t ht⟩)
      (Sum.inr (pmG (Q.verts[0]'(by omega)))) := by
  classical
  intro hPne B
  have hQne : ∀ (s : ℕ) (hs : s + 1 < Q.verts.length), Q.verts[s]'(by omega) ≠ u₀ := fun s hs h ↦ by
    have hlast : Q.verts[Q.verts.length - 1]'(by omega) = u₀ := by
      simpa [DirPath.last, List.getLast_eq_getElem] using hQlast
    have := (List.Nodup.getElem_inj_iff Q.hnodup).mp (h.trans hlast.symm); omega
  have hPu_notB : ∀ (k : ℕ) (hk : k + 1 < P.verts.length), t ≤ k →
      Sum.inl ⟨P.verts[k]'(by omega), hPne k hk⟩ ∉ B := by
    intro k hk htk hmem
    rcases hmem with ⟨s, hs, heq⟩ | ⟨s, _, heq⟩
    · have := (List.Nodup.getElem_inj_iff P.hnodup).mp (congrArg Subtype.val (Sum.inl.inj heq)); omega
    · exact Sum.inl_ne_inr heq
  have hPw_notB : ∀ (k : ℕ) (hk : k + 1 < P.verts.length), t < k →
      Sum.inr (pmG (P.verts[k]'(by omega))) ∉ B := by
    intro k hk htk hmem
    rcases hmem with ⟨s, _, heq⟩ | ⟨s, hs, heq⟩
    · exact Sum.inr_ne_inl heq
    · have := (List.Nodup.getElem_inj_iff P.hnodup).mp (pmG.injective (Sum.inr.inj heq)); omega
  have hw0_notB : (Sum.inr w₀ : {u : U // u ≠ u₀} ⊕ W) ∉ B := by
    rintro (⟨_, _, heq⟩ | ⟨s, hs, heq⟩)
    · exact Sum.inr_ne_inl heq
    · exact hPne s (by omega) (pmG.injective ((Sum.inr.inj heq).symm.trans hpm0.symm))
  have hQu_notB : ∀ (k : ℕ) (hk : k + 1 < Q.verts.length),
      Sum.inl ⟨Q.verts[k]'(by omega), hQne k hk⟩ ∉ B := by
    intro k hk hmem
    rcases hmem with ⟨s, hs, heq⟩ | ⟨_, _, heq⟩
    · have hval : Q.verts[k]'(by omega) = P.verts[s]'(by omega) := congrArg Subtype.val (Sum.inl.inj heq)
      exact hQne k hk (hdisj _ (hval ▸ List.getElem_mem (by omega)) (List.getElem_mem (by omega)))
    · exact Sum.inl_ne_inr heq
  have hQw_notB : ∀ (k : ℕ) (hk : k + 1 < Q.verts.length),
      Sum.inr (pmG (Q.verts[k]'(by omega))) ∉ B := by
    intro k hk hmem
    rcases hmem with ⟨_, _, heq⟩ | ⟨s, hs, heq⟩
    · exact Sum.inr_ne_inl heq
    · have hval : Q.verts[k]'(by omega) = P.verts[s]'(by omega) := pmG.injective (Sum.inr.inj heq)
      exact hQne k hk (hdisj _ (hval ▸ List.getElem_mem (by omega)) (List.getElem_mem (by omega)))
  -- Step 1: Forward along P from t to P.verts.length - 2
  have hfwd : ∀ (j : ℕ) (hj : j + 1 < P.verts.length), t ≤ j →
      BipReachAvoiding (CaseB2.deleteU H u₀) B
        (Sum.inl ⟨P.verts[t]'(by omega), hPne t ht⟩)
        (Sum.inl ⟨P.verts[j]'(by omega), hPne j hj⟩) := by
    intro j; induction j with
    | zero =>
      intro hj htj
      have ht0 : t = 0 := by omega
      subst ht0; exact .refl (hPu_notB 0 hj le_rfl)
    | succ j ih =>
      intro hj htj
      by_cases hteq : t = j + 1
      · subst hteq; exact .refl (hPu_notB (j + 1) hj le_rfl)
      · have h1 := ih (by omega) (by omega)
        have h2 : BipReachAvoiding (CaseB2.deleteU H u₀) B
            (Sum.inl ⟨P.verts[t]'(by omega), hPne t ht⟩)
            (Sum.inr (pmG (P.verts[j + 1]'(by omega)))) :=
          .stepU h1 (P.hstep j (by omega)) (hPw_notB (j + 1) hj (by omega))
        exact .stepW h2 (hpmH _ (hPne (j + 1) hj)) (hPu_notB (j + 1) hj (by omega))
  -- Step 2: From P[len-2] to w₀ to Q[len-2]
  have hP_to_w0 : BipReachAvoiding (CaseB2.deleteU H u₀) B
      (Sum.inl ⟨P.verts[t]'(by omega), hPne t ht⟩) (Sum.inr w₀) := by
    have h1 := hfwd (P.verts.length - 2) (by omega) (by omega)
    have hadj_w0 : H.adj (P.verts[P.verts.length - 2]'(by omega)) w₀ := by
      have hlast : P.verts[P.verts.length - 1]'(by omega) = u₀ := by
        simpa [DirPath.last, List.getLast_eq_getElem] using hPlast
      have hst := P.hstep (P.verts.length - 2) (by omega)
      have heq : P.verts[P.verts.length - 2 + 1]'(by omega) = u₀ := by
        simpa [show P.verts.length - 2 + 1 = P.verts.length - 1 by omega] using hlast
      rwa [heq, hpm0] at hst
    exact .stepU h1 hadj_w0 hw0_notB
  have hQ_from_w0 : BipReachAvoiding (CaseB2.deleteU H u₀) B
      (Sum.inl ⟨P.verts[t]'(by omega), hPne t ht⟩)
      (Sum.inl ⟨Q.verts[Q.verts.length - 2]'(by omega), hQne (Q.verts.length - 2) (by omega)⟩) := by
    have hadj_w0 : H.adj (Q.verts[Q.verts.length - 2]'(by omega)) w₀ := by
      have hlast : Q.verts[Q.verts.length - 1]'(by omega) = u₀ := by
        simpa [DirPath.last, List.getLast_eq_getElem] using hQlast
      have hst := Q.hstep (Q.verts.length - 2) (by omega)
      have heq : Q.verts[Q.verts.length - 2 + 1]'(by omega) = u₀ := by
        simpa [show Q.verts.length - 2 + 1 = Q.verts.length - 1 by omega] using hlast
      rwa [heq, hpm0] at hst
    exact .stepW hP_to_w0 hadj_w0 (hQu_notB (Q.verts.length - 2) (by omega))
  -- Step 3: Backward along Q from s to 0
  have hbwd : ∀ (d : ℕ) (hd : d ≤ Q.verts.length - 2),
      BipReachAvoiding (CaseB2.deleteU H u₀) B
        (Sum.inl ⟨P.verts[t]'(by omega), hPne t ht⟩)
        (Sum.inl ⟨Q.verts[Q.verts.length - 2 - d]'(by omega), hQne (Q.verts.length - 2 - d) (by omega)⟩) := by
    intro d; induction d with
    | zero => intro _; simpa using hQ_from_w0
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 : BipReachAvoiding (CaseB2.deleteU H u₀) B
          (Sum.inl ⟨P.verts[t]'(by omega), hPne t ht⟩)
          (Sum.inr (pmG (Q.verts[Q.verts.length - 2 - d]'(by omega)))) :=
        .stepU h1 (hpmH _ (hQne _ (by omega))) (hQw_notB _ (by omega))
      have hst : H.adj (Q.verts[Q.verts.length - 2 - (d + 1)]'(by omega))
          (pmG (Q.verts[Q.verts.length - 2 - d]'(by omega))) := by
        have h := Q.hstep (Q.verts.length - 2 - (d + 1)) (by omega)
        have heq : Q.verts[Q.verts.length - 2 - (d + 1) + 1]'(by omega) =
            Q.verts[Q.verts.length - 2 - d]'(by omega) := by
          congr 1; omega
        rwa [heq] at h
      exact .stepW h2 hst (hQu_notB _ (by omega))
  have hQ0 : BipReachAvoiding (CaseB2.deleteU H u₀) B
      (Sum.inl ⟨P.verts[t]'(by omega), hPne t ht⟩)
      (Sum.inl ⟨Q.verts[0]'(by omega), hQne 0 (by omega)⟩) := by
    simpa [Nat.sub_self] using hbwd (Q.verts.length - 2) le_rfl
  exact .stepU hQ0 (hpmH _ (hQne 0 (by omega))) (hQw_notB 0 (by omega))

/-- Helper: extract an AltChain in G from a suffix of a DirPath P in H ending at u₀. -/
lemma dirPath_suffix_altChain_local {G : BipGraph U W} {u₀ : U} {w₀ : W}
    (pmG : U ≃ W) (hpm0 : pmG u₀ = w₀)
    (P : DirPath (deleteEdge G u₀ w₀) pmG) (hPlast : P.last = u₀)
    (t : ℕ) (ht : t + 1 < P.verts.length) :
    let L := (P.verts.drop (t + 1)).dropLast
    AltChain G pmG (P.verts[t]'(by omega)) w₀ L ∧
    (∀ v ∈ L, v ∈ P.verts ∧ v ≠ u₀) ∧
    (∀ v ∈ L, ∃ (s : ℕ) (hs : s + 1 < P.verts.length), t < s ∧ P.verts[s]'(by omega) = v) := by
  classical
  intro L
  have hlast : P.verts[P.verts.length - 1]'(by omega) = u₀ := by
    simpa [DirPath.last, List.getLast_eq_getElem] using hPlast
  have hLlen : L.length = P.verts.length - 1 - (t + 1) := by
    simp [L, List.length_dropLast, List.length_drop]; omega
  have hLget : ∀ (s : ℕ) (hs : s < L.length), L[s]'hs = P.verts[t + 1 + s]'(by omega) := by
    intro s hs
    simp only [L, List.getElem_dropLast, List.getElem_drop]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact P.hnodup.drop.sublist (List.dropLast_sublist _)
  · intro hlen0
    have hst := P.hstep t (by omega)
    have heq : P.verts[t + 1]'(by omega) = u₀ := by
      simpa [show t + 1 = P.verts.length - 1 by omega] using hlast
    rw [heq, hpm0] at hst
    exact hst.1
  · intro hpos
    rw [hLget 0 hpos]
    have heq : P.verts[t + 1 + 0]'(by omega) = P.verts[t + 1]'(by omega) := by congr 1
    rw [heq]
    exact (P.hstep t (by omega)).1
  · intro s hs
    rw [hLget s (by omega), hLget (s + 1) hs]
    have heq : P.verts[t + 1 + (s + 1)]'(by omega) = P.verts[(t + 1 + s) + 1]'(by omega) := by
      congr 1
    rw [heq]
    exact (P.hstep (t + 1 + s) (by omega)).1
  · intro hpos
    rw [hLget (L.length - 1) (by omega)]
    have hst := P.hstep (P.verts.length - 2) (by omega)
    have heq1 : P.verts[P.verts.length - 2 + 1]'(by omega) = u₀ := by
      simpa [show P.verts.length - 2 + 1 = P.verts.length - 1 by omega] using hlast
    have heq2 : P.verts[t + 1 + (L.length - 1)]'(by omega) = P.verts[P.verts.length - 2]'(by omega) := by
      congr 1; omega
    rw [heq1, hpm0] at hst
    rw [heq2]; exact hst.1
  · intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [hLget s hs]
    refine ⟨List.getElem_mem (by omega), fun heq ↦ ?_⟩
    have := (List.Nodup.getElem_inj_iff P.hnodup).mp (heq.trans hlast.symm); omega
  · intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨t + 1 + s, by omega, by omega, (hLget s hs).symm⟩

/-- **Case B2 of hdel (non-cofacing edge addition is non-Pfaffian):**
If H = deleteEdge G u₀ w₀ is a brace with ≥ 4 vertices per side, M : SphereBipMap H,
u₀ and w₀ share no face of M, and G has edge (u₀, w₀), then G is NOT Pfaffian. -/
theorem not_pfaffian_addEdge_not_cofacing_of_isBrace {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ : U} {w₀ : W}
    (h4 : 4 ≤ Fintype.card U)
    (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hGbr : G.IsBrace)
    (M : SphereBipMap (deleteEdge G u₀ w₀))
    (hnot_cof : ∀ d_u d_w : Dart (deleteEdge G u₀ w₀),
      M.faceOf d_u = M.faceOf d_w → d_u.head = Sum.inl u₀ → d_w.head = Sum.inr w₀ → False) :
    False := by
  classical
  let H := deleteEdge G u₀ w₀
  have hcard : Fintype.card U = Fintype.card W := hGbr.1
  have hsh_UW : StrictHall (CaseB2.deleteUW H u₀ w₀) := by
    have hshG := strictHall_deleteUW_of_isBrace hGbr h4 u₀ w₀
    refine ⟨hshG.1, fun S hSne hSlt ↦ ?_, fun T hTne hTlt ↦ ?_⟩
    · convert hshG.2.1 S hSne hSlt using 2
      ext w; simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.1⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h, fun he ↦ u.2 he.1⟩⟩
    · convert hshG.2.2 T hTne hTlt using 2
      ext u; simp only [nbrW, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h.1⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h, fun he ↦ u.2 he.1⟩⟩
  have hU_UW : 3 ≤ Fintype.card {u : U // u ≠ u₀} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  have h2_UW : IsBip2Connected (CaseB2.deleteUW H u₀ w₀) :=
    isBip2Connected_of_strictHall hsh_UW hU_UW
  -- Degrees of w₀ and u₀ in H are ≥ 2 (from degree ≥ 3 in brace G minus one edge)
  have hdeg_u0 : ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ H.adj u₀ w₁ ∧ H.adj u₀ w₂ := by
    have hN := hGbr.2 {u₀} (Finset.singleton_nonempty u₀) (by simp; omega)
    simp only [Finset.card_singleton] at hN
    have hlt : 1 < ((Finset.univ.filter (fun w : W ↦ ∃ u ∈ ({u₀} : Finset U), G.adj u w)).erase w₀).card := by
      change 3 ≤ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ ({u₀} : Finset U), G.adj u w)).card at hN
      have hge := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun w : W ↦ ∃ u ∈ ({u₀} : Finset U), G.adj u w)) (a := w₀)
      omega
    rcases Finset.one_lt_card.mp hlt with ⟨w₁, hw₁, w₂, hw₂, hne⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, exists_eq_left, true_and] at hw₁ hw₂
    exact ⟨w₁, w₂, hne, ⟨hw₁.2, fun h ↦ hw₁.1 h.2⟩, ⟨hw₂.2, fun h ↦ hw₂.1 h.2⟩⟩
  rcases hdeg_u0 with ⟨w₁, w₂, hw12, hadj_w1, hadj_w2⟩
  have hdeg_w0_U : ∃ u₁ u₂ : {u : U // u ≠ u₀}, u₁ ≠ u₂ ∧
      (CaseB2.deleteU H u₀).adj u₁ w₀ ∧ (CaseB2.deleteU H u₀).adj u₂ w₀ := by
    have hN := (isBrace_dual hGbr).2 {w₀} (Finset.singleton_nonempty w₀) (by simp; omega)
    simp only [Finset.card_singleton] at hN
    have hlt : 1 < ((Finset.univ.filter (fun u : U ↦ ∃ w ∈ ({w₀} : Finset W), G.dual.adj w u)).erase u₀).card := by
      change 3 ≤ (Finset.univ.filter (fun u : U ↦ ∃ w ∈ ({w₀} : Finset W), G.dual.adj w u)).card at hN
      have hge := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun u : U ↦ ∃ w ∈ ({w₀} : Finset W), G.dual.adj w u)) (a := u₀)
      omega
    rcases Finset.one_lt_card.mp hlt with ⟨u₁, hu₁, u₂, hu₂, hne⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
      exists_eq_left, true_and, BipGraph.dual] at hu₁ hu₂
    exact ⟨⟨u₁, hu₁.1⟩, ⟨u₂, hu₂.1⟩, fun h ↦ hne (congrArg Subtype.val h), ⟨hu₁.2, fun h ↦ hu₁.1 h.1⟩, ⟨hu₂.2, fun h ↦ hu₂.1 h.1⟩⟩
  have h2_U : IsBip2Connected (CaseB2.deleteU H u₀) :=
    isBip2Connected_of_deleteW h2_UW hdeg_w0_U
  have h2_H : IsBip2Connected H :=
    isBip2Connected_of_deleteU h2_U ⟨w₁, w₂, hw12, hadj_w1, hadj_w2⟩
  -- Build M_U and M_UW
  let M_U : SphereBipMap (CaseB2.deleteU H u₀) := CaseB2.SphereBipMap.deleteU M h2_H u₀
  let M_UW : SphereBipMap (CaseB2.deleteUW H u₀ w₀) := CaseB2.SphereBipMap.deleteW M_U h2_U w₀
  haveI : Nonempty ({u : U // u ≠ u₀} ⊕ W) := ⟨Sum.inr w₀⟩
  -- Face cycle on face none of M_U, rotated to start at d_w1 (tail = Sum.inr w₁)
  obtain ⟨n, hn, d_raw, hd_raw_face, hd_raw_dir, hper_raw, hmin_raw, hsurj_raw⟩ :=
    exists_face_cycle_data M_U h2_U none
  obtain ⟨d₀, hd₀_face, hd₀_tail⟩ := deleteU_neighbor_on_merged_face M h2_H u₀ w₁ hadj_w1
  have hd₀_dir : d₀.dir = true := by
    rcases h : d₀ with ⟨⟨⟨u', w'⟩, dir'⟩, _⟩
    rw [h] at hd₀_tail; cases dir' <;> simp [Dart.tail, Dart.dir] at hd₀_tail ⊢
  obtain ⟨m₁, hm₁_lt, hm₁_eq⟩ := hsurj_raw d₀ hd₀_face
  have hper : (M_U.φ^[2 * n]) d₀ = d₀ := by
    rw [← hm₁_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper_raw]
  have hmin : ∀ i, 0 < i → i < 2 * n → (M_U.φ^[i]) d₀ ≠ d₀ := by
    intro i hi0 hi2n heq
    rw [← hm₁_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at heq
    exact hmin_raw i hi0 hi2n ((M_U.φ ^ m₁).injective heq)
  have hsurj : ∀ d : Dart (CaseB2.deleteU H u₀), M_U.faceOf d = none →
      ∃ i < 2 * n, (M_U.φ^[i]) d₀ = d := by
    intro d hd
    obtain ⟨m, hm_lt, hm_eq⟩ := hsurj_raw d hd
    by_cases hle : m₁ ≤ m
    · refine ⟨m - m₁, by omega, ?_⟩
      rw [← hm₁_eq, ← Function.iterate_add_apply, show m - m₁ + m₁ = m by omega, hm_eq]
    · refine ⟨2 * n + m - m₁, by omega, ?_⟩
      rw [← hm₁_eq, ← Function.iterate_add_apply,
        show 2 * n + m - m₁ + m₁ = m + 2 * n by omega,
        Function.iterate_add_apply, hper_raw, hm_eq]
  -- Face none of M_U avoids w₀
  have havoid : ∀ d : Dart (CaseB2.deleteU H u₀), M_U.faceOf d = none → d.1.1.2 ≠ w₀ :=
    deleteU_merged_face_avoids_w0 M h2_H u₀ w₀ hnot_cof
  -- Preserve face cycle in M_UW and find pm_UW fitting the face
  have hpres := deleteW_preserves_face_cycle M_U h2_U w₀ none havoid n hn d₀ hd₀_face hd₀_dir hper hmin
  let d₀' : Dart (CaseB2.deleteUW H u₀ w₀) :=
    ⟨((d₀.1.1.1, ⟨d₀.1.1.2, havoid d₀ hd₀_face⟩), d₀.1.2), d₀.2⟩
  obtain ⟨hφ_eq, hper', hmin'⟩ := hpres
  obtain ⟨pm_UW, hpm_UW, hpm_UW_face⟩ :=
    exists_pm_fitting_face M_UW hsh_UW hU_UW (M_UW.faceOf d₀') n hn d₀' rfl hd₀_dir hper' hmin'
  -- Extend pm_UW to pmG : U ≃ W with pmG u₀ = w₀
  let pmG : U ≃ W :=
    { toFun := fun u ↦ if h : u = u₀ then w₀ else (pm_UW ⟨u, h⟩).1
      invFun := fun w ↦ if h : w = w₀ then u₀ else (pm_UW.symm ⟨w, h⟩).1
      left_inv := fun u ↦ by
        by_cases h : u = u₀
        · simp [h]
        · have hne : (pm_UW ⟨u, h⟩).1 ≠ w₀ := (pm_UW ⟨u, h⟩).2
          simp [h, hne]
      right_inv := fun w ↦ by
        by_cases h : w = w₀
        · simp [h]
        · have hne : (pm_UW.symm ⟨w, h⟩).1 ≠ u₀ := (pm_UW.symm ⟨w, h⟩).2
          simp [h, hne] }
  have hpm0 : pmG u₀ = w₀ := by simp [pmG]
  have hpmH : ∀ u : U, u ≠ u₀ → H.adj u (pmG u) := fun u hu ↦ by
    simp only [pmG, Equiv.coe_fn_mk, dif_neg hu]
    exact hpm_UW ⟨u, hu⟩
  have hpmG : ∀ u : U, G.adj u (pmG u) := fun u ↦ by
    by_cases hu : u = u₀
    · subst hu; rwa [hpm0]
    · exact (hpmH u hu).1
  -- Define facial cycle vertices uC, wC : Fin n → ...
  let dW : Fin n → Dart (CaseB2.deleteU H u₀) := fun r ↦ (M_U.φ^[2 * r.val]) d₀
  let uC : Fin n → U := fun r ↦ (dW r).1.1.1.1
  let wC : Fin n → W := fun r ↦ (dW r).1.1.2
  have hdW_dir : ∀ r : Fin n, (dW r).dir = true := fun r ↦ by
    dsimp [dW]; rw [φ_iter_dir, hd₀_dir]; simp
  have hdW_tail : ∀ r : Fin n, (dW r).tail = Sum.inr (wC r) := fun r ↦ by
    have hdir := hdW_dir r
    rcases h : dW r with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [h] at hdir; dsimp [Dart.dir] at hdir; subst hdir; simp [Dart.tail, wC, h]
  have hdW_head : ∀ r : Fin n, (dW r).head = Sum.inl (dW r).1.1.1 := fun r ↦ by
    have hdir := hdW_dir r
    rcases h : dW r with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [h] at hdir; dsimp [Dart.dir] at hdir; subst hdir; simp [Dart.head]
  have hdW_face : ∀ r : Fin n, M_U.faceOf (dW r) = none := fun r ↦ by
    rw [← hd₀_face]; dsimp [dW]
    induction (2 * r.val) with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', M_U.faceOf_φ, ih]
  have huC_ne0 : ∀ r : Fin n, uC r ≠ u₀ := fun r ↦ (dW r).1.1.1.2
  have hpmC : ∀ r : Fin n, pmG (uC r) = wC r := fun r ↦ by
    simp only [pmG, Equiv.coe_fn_mk, dif_neg (huC_ne0 r)]
    have h1 := hpm_UW_face r
    have h2 := hφ_eq (2 * r.val)
    have hsub : (⟨uC r, huC_ne0 r⟩ : {u : U // u ≠ u₀}) = ((M_UW.φ^[2 * r.val]) d₀').1.1.1 :=
      Subtype.ext (congrArg Subtype.val h2.1).symm
    rw [hsub, h1]
    exact h2.2.1
  have hwC_inj : Function.Injective wC := by
    intro r₁ r₂ heq
    by_contra hne
    have hiter_lt : ∀ a b : Fin n, a.val < b.val → dW a ≠ dW b := fun a b hlt hdeq ↦ by
      have h1 : (M_U.φ^[2 * a.val]) ((M_U.φ^[2 * (b.val - a.val)]) d₀) = (M_U.φ^[2 * a.val]) d₀ := by
        rw [← Function.iterate_add_apply, show 2 * a.val + 2 * (b.val - a.val) = 2 * b.val by omega]
        exact hdeq.symm
      exact hmin (2 * (b.val - a.val)) (by omega) (by omega) ((M_U.φ ^ (2 * a.val)).injective h1)
    have hd_ne : dW r₁ ≠ dW r₂ := by
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
      · exact hiter_lt r₁ r₂ hlt
      · exact (hiter_lt r₂ r₁ hlt).symm
    exact hd_ne (SphereBipMap.face_simple_tail M_U h2_U (dW r₁) (dW r₂)
      ((hdW_face r₁).trans (hdW_face r₂).symm)
      ((hdW_tail r₁).trans ((congrArg Sum.inr heq).trans (hdW_tail r₂).symm)))
  have huC_inj : Function.Injective uC := fun r₁ r₂ heq ↦
    hwC_inj (by rw [← hpmC r₁, ← hpmC r₂, heq])
  have hadj_next : ∀ r : Fin n, G.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    let d1 := M_U.φ (dW r)
    have ht1 : d1.tail = Sum.inl (dW r).1.1.1 := (M_U.tail_φ (dW r)).trans (hdW_head r)
    have hdir1 : d1.dir = false := by rw [φ_dir_ne, hdW_dir r]; rfl
    have hnext_eq : M_U.φ d1 = dW ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      dsimp [d1, dW]
      rw [← Function.iterate_succ_apply' M_U.φ, ← Function.iterate_succ_apply' M_U.φ]
      by_cases hlt : r.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt, show 2 * (r.val + 1) = 2 * r.val + 1 + 1 by omega]
      · have heq : r.val + 1 = n := by omega
        rw [heq, Nat.mod_self, show (2 * r.val).succ.succ = 2 * n by omega, hper]; rfl
    have hh1 : d1.head = Sum.inr (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [← M_U.tail_φ d1, hnext_eq, hdW_tail]
    rcases h : d1 with ⟨⟨⟨u', w'⟩, b⟩, hadj'⟩
    rw [h] at hdir1 ht1 hh1; dsimp [Dart.dir] at hdir1; subst hdir1
    simp only [Dart.tail, Dart.head, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq] at ht1 hh1
    rw [ht1, hh1] at hadj'
    exact hadj'.1
  -- Identify wC 0 = w₁ and wC j = w₂ for some 0 < j < n
  have hwC0 : wC ⟨0, by omega⟩ = w₁ := by
    have h := hdW_tail ⟨0, by omega⟩
    dsimp [dW] at h
    exact Sum.inr.inj (h.symm.trans hd₀_tail)
  obtain ⟨d_w2, hd_w2_face, hd_w2_tail⟩ := deleteU_neighbor_on_merged_face M h2_H u₀ w₂ hadj_w2
  obtain ⟨m₂, hm₂_lt, hm₂_eq⟩ := hsurj d_w2 hd_w2_face
  have hm₂_even : m₂ % 2 = 0 := by
    have hdir2 : d_w2.dir = true := by
      rcases h : d_w2 with ⟨⟨⟨u', w'⟩, dir'⟩, _⟩
      rw [h] at hd_w2_tail; cases dir' <;> simp [Dart.tail, Dart.dir] at hd_w2_tail ⊢
    rw [← hm₂_eq, φ_iter_dir, hd₀_dir] at hdir2
    by_contra hodd; simp [hodd] at hdir2
  let j : ℕ := m₂ / 2
  have hj_lt : j < n := by omega
  have hwCj : wC ⟨j, hj_lt⟩ = w₂ := by
    have h := hdW_tail ⟨j, hj_lt⟩
    dsimp [dW] at h
    rw [show 2 * j = m₂ by omega, hm₂_eq] at h
    exact Sum.inr.inj (h.symm.trans hd_w2_tail)
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have : w₁ = w₂ := hwC0.symm.trans (by rw [← hwCj]; congr 1; exact Fin.ext hj0.symm)
    exact hw12 this
  -- Apply exists_two_disjoint_dirPaths_in in H from uC 0 and uC j to u₀
  let f0 : Fin n := ⟨0, by omega⟩
  let fj : Fin n := ⟨j, hj_lt⟩
  have hu0j : uC f0 ≠ uC fj := fun h ↦ by
    have := congrArg Fin.val (huC_inj h); dsimp [f0, fj] at this; omega
  obtain ⟨P₁G, P₂G, hP1h_G, hP1l_G, huCj_notP1, hP2h_G, hP2l_G, huC0_notP2, hPdisj⟩ :=
    exists_two_disjoint_dirPaths_in hGbr pmG (uC f0) (uC fj) u₀ (huC_ne0 f0) (huC_ne0 fj) hu0j
  let liftDP : DirPath G pmG → DirPath H pmG := fun P ↦
    { verts := P.verts
      hne := P.hne
      hnodup := P.hnodup
      hstep := fun i hi ↦ by
        have hadjG := P.hstep i hi
        refine ⟨hadjG, ?_⟩
        rintro ⟨hu, hw⟩
        have hv : P.verts[i + 1]'(by omega) = u₀ := pmG.injective (hw.trans hpm0.symm)
        have heq := (List.Nodup.getElem_inj_iff P.hnodup).mp (hu.trans hv.symm)
        omega }
  let P₁ : DirPath H pmG := liftDP P₁G
  let P₂ : DirPath H pmG := liftDP P₂G
  have hP1h : P₁.head = uC f0 := hP1h_G
  have hP1l : P₁.last = u₀ := hP1l_G
  have hP2h : P₂.head = uC fj := hP2h_G
  have hP2l : P₂.last = u₀ := hP2l_G
  have hP1len : 2 ≤ P₁.verts.length := by
    by_contra hlt
    have h1 : P₁.verts.length = 1 := by have := List.length_pos_of_ne_nil P₁.hne; omega
    have ha : P₁.verts[0]'(by omega) = uC f0 := by simpa [DirPath.head, List.head_eq_getElem_zero] using hP1h
    have hb : P₁.verts[0]'(by omega) = u₀ := by
      have := hP1l; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [h1] using this
    exact huC_ne0 f0 (ha.symm.trans hb)
  have hP2len : 2 ≤ P₂.verts.length := by
    by_contra hlt
    have h1 : P₂.verts.length = 1 := by have := List.length_pos_of_ne_nil P₂.hne; omega
    have ha : P₂.verts[0]'(by omega) = uC fj := by simpa [DirPath.head, List.head_eq_getElem_zero] using hP2h
    have hb : P₂.verts[0]'(by omega) = u₀ := by
      have := hP2l; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [h1] using this
    exact huC_ne0 fj (ha.symm.trans hb)
  have hP1_0 : P₁.verts[0]'(by omega) = uC f0 := by simpa [DirPath.head, List.head_eq_getElem_zero] using hP1h
  have hP2_0 : P₂.verts[0]'(by omega) = uC fj := by simpa [DirPath.head, List.head_eq_getElem_zero] using hP2h
  -- Find last cycle hit t₁ of P₁ (at uC fi) and t₂ of P₂ (at uC fk)
  let S₁ : Finset (Fin (P₁.verts.length - 1)) :=
    Finset.univ.filter (fun s ↦ ∃ r : Fin n, P₁.verts[s.val]'(by omega) = uC r)
  have hS1_ne : S₁.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f0, hP1_0⟩⟩
  let t₁ : ℕ := (S₁.max' hS1_ne).val
  have ht₁_lt : t₁ + 1 < P₁.verts.length := by have := (S₁.max' hS1_ne).isLt; omega
  have ht₁_mem := Finset.mem_filter.mp (Finset.max'_mem S₁ hS1_ne)
  obtain ⟨fi, hfi_eq⟩ := ht₁_mem.2
  have ht₁_max : ∀ (s : ℕ) (hs : s + 1 < P₁.verts.length), t₁ < s →
      ∀ r : Fin n, P₁.verts[s]'(by omega) ≠ uC r := by
    intro s hs hgt r heq
    have hmem : (⟨s, by omega⟩ : Fin (P₁.verts.length - 1)) ∈ S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, heq⟩
    have hle := Finset.le_max' S₁ _ hmem
    exact absurd hle (not_le.mpr hgt)
  let S₂ : Finset (Fin (P₂.verts.length - 1)) :=
    Finset.univ.filter (fun s ↦ ∃ r : Fin n, P₂.verts[s.val]'(by omega) = uC r)
  have hS2_ne : S₂.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fj, hP2_0⟩⟩
  let t₂ : ℕ := (S₂.max' hS2_ne).val
  have ht₂_lt : t₂ + 1 < P₂.verts.length := by have := (S₂.max' hS2_ne).isLt; omega
  have ht₂_mem := Finset.mem_filter.mp (Finset.max'_mem S₂ hS2_ne)
  obtain ⟨fk, hfk_eq⟩ := ht₂_mem.2
  have ht₂_max : ∀ (s : ℕ) (hs : s + 1 < P₂.verts.length), t₂ < s →
      ∀ r : Fin n, P₂.verts[s]'(by omega) ≠ uC r := by
    intro s hs hgt r heq
    have hmem : (⟨s, by omega⟩ : Fin (P₂.verts.length - 1)) ∈ S₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, heq⟩
    have hle := Finset.le_max' S₂ _ hmem
    exact absurd hle (not_le.mpr hgt)
  -- Helper: segment properties on face none of M_U for any start d₁ = dW r₁ and length k_seg with 0 < k_seg < 2*n
  have hseg_props : ∀ (r₁ : Fin n) (k_seg : ℕ), 0 < k_seg → k_seg < 2 * n →
      let d₁ := dW r₁
      let d₂ := (M_U.φ^[k_seg]) d₁
      d₁ ≠ d₂ ∧
      (∀ m < k_seg, 0 < m → (M_U.φ^[m]) d₁ ≠ d₁ ∧ (M_U.φ^[m]) d₁ ≠ d₂) ∧
      (faceSegList M_U d₁ k_seg).Nodup ∧
      d₂ ∉ faceSegList M_U d₁ k_seg := by
    intro r₁ k_seg hk_pos hk_lt d₁ d₂
    have hiter_ne : ∀ m, 0 < m → m < 2 * n → (M_U.φ^[m]) d₁ ≠ d₁ := by
      intro m hm0 hm2n heq
      dsimp [d₁, dW] at heq
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at heq
      exact hmin m hm0 hm2n ((M_U.φ ^ (2 * r₁.val)).injective heq)
    have hd12 : d₁ ≠ d₂ := fun h ↦ hiter_ne k_seg hk_pos hk_lt h.symm
    have hmin_seg : ∀ m < k_seg, 0 < m → (M_U.φ^[m]) d₁ ≠ d₁ ∧ (M_U.φ^[m]) d₁ ≠ d₂ := by
      intro m hmk hm0
      refine ⟨hiter_ne m hm0 (by omega), fun heq ↦ ?_⟩
      have h1 : (M_U.φ^[m]) ((M_U.φ^[k_seg - m]) d₁) = (M_U.φ^[m]) d₁ := by
        rw [← Function.iterate_add_apply, show m + (k_seg - m) = k_seg by omega]; exact heq.symm
      exact hiter_ne (k_seg - m) (by omega) (by omega) ((M_U.φ ^ m).injective h1)
    have hnodup : (faceSegList M_U d₁ k_seg).Nodup := by
      dsimp [faceSegList]
      rw [List.nodup_map_iff_inj_on (List.nodup_range)]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      by_contra hne
      wlog hlt : a < b generalizing a b
      · exact this b hb a ha hab.symm (Ne.symm hne) (by omega)
      have h1 : (M_U.φ^[a]) ((M_U.φ^[b - a]) d₁) = (M_U.φ^[a]) d₁ := by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm
      exact hiter_ne (b - a) (by omega) (by omega) ((M_U.φ ^ a).injective h1)
    have hd2_not : d₂ ∉ faceSegList M_U d₁ k_seg := by
      intro hmem
      rcases (mem_faceSegList_iff M_U d₁ k_seg d₂).mp hmem with ⟨m, hm, hmeq⟩
      by_cases hm0 : m = 0
      · subst hm0; exact hd12 hmeq
      · exact (hmin_seg m hm (by omega)).2 hmeq
    exact ⟨hd12, hmin_seg, hnodup, hd2_not⟩
  -- Direction 1: Prove fi.val < j using Theorem 41 (SphereBipMap.no_crossing_paths_on_face)
  have hij : fi.val < j := by
    by_contra hge
    have hne_ij : fi.val ≠ j := fun h ↦ by
      have : uC fj ∈ P₁.verts := by
        rw [show fj = fi from Fin.ext h.symm, ← hfi_eq]; exact List.getElem_mem (by omega)
      exact huCj_notP1 this
    have hji : j < fi.val := by omega
    let k_seg := 2 * fi.val
    obtain ⟨hd12, hmin_seg, hnodup, hd2_not⟩ := hseg_props f0 k_seg (by omega) (by omega)
    have hd2_eq : (M_U.φ^[k_seg]) (dW f0) = dW fi := by simp [dW, f0, k_seg]
    obtain ⟨xR, hxR_bdry, hxR_supp⟩ := dirPath_delU_prefix_vec_local pmG hpmH P₁ hP1l t₁ ht₁_lt
    have hreach := dirPath_delU_reach_via_w0 pmG hpmH hpm0 P₁ P₂ hP1l hP2l hP2len hPdisj t₁ ht₁_lt
    let hP1ne : ∀ (s : ℕ) (hs : s + 1 < P₁.verts.length), P₁.verts[s]'(by omega) ≠ u₀ := fun s hs h ↦ by
      have hlast : P₁.verts[P₁.verts.length - 1]'(by omega) = u₀ := by
        simpa [DirPath.last, List.getLast_eq_getElem] using hP1l
      have := (List.Nodup.getElem_inj_iff P₁.hnodup).mp (h.trans hlast.symm); omega
    let B : Set ({u : U // u ≠ u₀} ⊕ W) :=
      { v | (∃ (s : ℕ) (hs : s < t₁), v = Sum.inl ⟨P₁.verts[s]'(by omega), hP1ne s (by omega)⟩) ∨
            (∃ (s : ℕ) (hs : s ≤ t₁), v = Sum.inr (pmG (P₁.verts[s]'(by omega)))) }
    have hd1_tail : (dW f0).tail = Sum.inr (pmG (P₁.verts[0]'(by omega))) := by
      rw [hdW_tail f0, hP1_0, hpmC f0]
    have hd2_tail : (dW fi).tail = Sum.inr (pmG (P₁.verts[t₁]'(by omega))) := by
      rw [hdW_tail fi, hfi_eq, hpmC fi]
    have ha1_mem : dW fj ∈ faceSegList M_U (dW f0) k_seg :=
      (mem_faceSegList_iff M_U (dW f0) k_seg (dW fj)).mpr ⟨2 * j, by omega, by simp [dW, f0, fj]⟩
    have hv1_notB : Sum.inr (pmG (P₂.verts[0]'(by omega))) ∉ B := by
      rintro (⟨_, _, heq⟩ | ⟨s, hs, heq⟩)
      · exact Sum.inr_ne_inl heq
      · have hval : uC fj = P₁.verts[s]'(by omega) := hP2_0.symm.trans (pmG.injective (Sum.inr.inj heq))
        exact huCj_notP1 (hval ▸ List.getElem_mem (l := P₁.verts) (n := s) (by omega))
    have hv2_notB : Sum.inl ⟨P₁.verts[t₁]'(by omega), hP1ne t₁ ht₁_lt⟩ ∉ B := by
      rintro (⟨s, hs, heq⟩ | ⟨_, _, heq⟩)
      · have := (List.Nodup.getElem_inj_iff P₁.hnodup).mp (congrArg Subtype.val (Sum.inl.inj heq)); omega
      · exact Sum.inl_ne_inr heq
    have hv1_inc : Sum.inr (pmG (P₂.verts[0]'(by omega))) = (dW fj).tail ∨
        Sum.inr (pmG (P₂.verts[0]'(by omega))) = (dW fj).head :=
      Or.inl (by rw [hdW_tail fj, hP2_0, hpmC fj])
    have hv2_inc : Sum.inl ⟨P₁.verts[t₁]'(by omega), hP1ne t₁ ht₁_lt⟩ = (dW fi).tail ∨
        Sum.inl ⟨P₁.verts[t₁]'(by omega), hP1ne t₁ ht₁_lt⟩ = (dW fi).head :=
      Or.inr (by rw [hdW_head fi]; congr 1; exact Subtype.ext hfi_eq)
    exact SphereBipMap.no_crossing_paths_on_face M_U h2_U (dW f0) (dW fi)
      (by rwa [← hd2_eq]) ((hdW_face f0).trans (hdW_face fi).symm)
      k_seg (by omega) hd2_eq (by simpa [hd2_eq] using hmin_seg) hnodup
      B (Or.inr ⟨0, Nat.zero_le _, hd1_tail⟩) (Or.inr ⟨t₁, le_rfl, hd2_tail⟩)
      xR (by rwa [hd1_tail, hd2_tail]) hxR_supp
      (dW fj) (dW fi) ha1_mem ((hdW_face fi).trans (hdW_face f0).symm) (by rwa [← hd2_eq])
      _ _ hv1_inc hv1_notB hv2_inc hv2_notB hreach.symm
  -- Direction 2: Prove j ≤ fk.val using Theorem 41
  have hjk : j ≤ fk.val := by
    by_contra hlt
    have hk_pos : 0 < fk.val := by
      by_contra h0
      have hk0 : fk = f0 := Fin.ext (by dsimp [f0]; omega)
      have : uC f0 ∈ P₂.verts := by rw [← hk0, ← hfk_eq]; exact List.getElem_mem (by omega)
      exact huC0_notP2 this
    let k_seg := 2 * (n - j + fk.val)
    obtain ⟨hd12, hmin_seg, hnodup, hd2_not⟩ := hseg_props fj k_seg (by omega) (by omega)
    have hd2_eq : (M_U.φ^[k_seg]) (dW fj) = dW fk := by
      dsimp [dW, fj, k_seg]
      rw [← Function.iterate_add_apply,
        show 2 * (n - j + fk.val) + 2 * j = 2 * fk.val + 2 * n by omega,
        Function.iterate_add_apply, hper]
    obtain ⟨xR, hxR_bdry, hxR_supp⟩ := dirPath_delU_prefix_vec_local pmG hpmH P₂ hP2l t₂ ht₂_lt
    have hdisj' : ∀ v ∈ P₂.verts, v ∈ P₁.verts → v = u₀ := fun v h2 h1 ↦ hPdisj v h1 h2
    have hreach := dirPath_delU_reach_via_w0 pmG hpmH hpm0 P₂ P₁ hP2l hP1l hP1len hdisj' t₂ ht₂_lt
    let hP2ne : ∀ (s : ℕ) (hs : s + 1 < P₂.verts.length), P₂.verts[s]'(by omega) ≠ u₀ := fun s hs h ↦ by
      have hlast : P₂.verts[P₂.verts.length - 1]'(by omega) = u₀ := by
        simpa [DirPath.last, List.getLast_eq_getElem] using hP2l
      have := (List.Nodup.getElem_inj_iff P₂.hnodup).mp (h.trans hlast.symm); omega
    let B : Set ({u : U // u ≠ u₀} ⊕ W) :=
      { v | (∃ (s : ℕ) (hs : s < t₂), v = Sum.inl ⟨P₂.verts[s]'(by omega), hP2ne s (by omega)⟩) ∨
            (∃ (s : ℕ) (hs : s ≤ t₂), v = Sum.inr (pmG (P₂.verts[s]'(by omega)))) }
    have hd1_tail : (dW fj).tail = Sum.inr (pmG (P₂.verts[0]'(by omega))) := by
      rw [hdW_tail fj, hP2_0, hpmC fj]
    have hd2_tail : (dW fk).tail = Sum.inr (pmG (P₂.verts[t₂]'(by omega))) := by
      rw [hdW_tail fk, hfk_eq, hpmC fk]
    have ha1_mem : dW f0 ∈ faceSegList M_U (dW fj) k_seg := by
      refine (mem_faceSegList_iff M_U (dW fj) k_seg (dW f0)).mpr ⟨2 * (n - j), by omega, ?_⟩
      dsimp [dW, f0, fj]
      rw [← Function.iterate_add_apply, show 2 * (n - j) + 2 * j = 2 * n by omega, hper]
    have hv1_notB : Sum.inr (pmG (P₁.verts[0]'(by omega))) ∉ B := by
      rintro (⟨_, _, heq⟩ | ⟨s, hs, heq⟩)
      · exact Sum.inr_ne_inl heq
      · have hval : uC f0 = P₂.verts[s]'(by omega) := hP1_0.symm.trans (pmG.injective (Sum.inr.inj heq))
        exact huC0_notP2 (hval ▸ List.getElem_mem (l := P₂.verts) (n := s) (by omega))
    have hv2_notB : Sum.inl ⟨P₂.verts[t₂]'(by omega), hP2ne t₂ ht₂_lt⟩ ∉ B := by
      rintro (⟨s, hs, heq⟩ | ⟨_, _, heq⟩)
      · have := (List.Nodup.getElem_inj_iff P₂.hnodup).mp (congrArg Subtype.val (Sum.inl.inj heq)); omega
      · exact Sum.inl_ne_inr heq
    have hv1_inc : Sum.inr (pmG (P₁.verts[0]'(by omega))) = (dW f0).tail ∨
        Sum.inr (pmG (P₁.verts[0]'(by omega))) = (dW f0).head :=
      Or.inl (by rw [hdW_tail f0, hP1_0, hpmC f0])
    have hv2_inc : Sum.inl ⟨P₂.verts[t₂]'(by omega), hP2ne t₂ ht₂_lt⟩ = (dW fk).tail ∨
        Sum.inl ⟨P₂.verts[t₂]'(by omega), hP2ne t₂ ht₂_lt⟩ = (dW fk).head :=
      Or.inr (by rw [hdW_head fk]; congr 1; exact Subtype.ext hfk_eq)
    exact SphereBipMap.no_crossing_paths_on_face M_U h2_U (dW fj) (dW fk)
      (by rwa [← hd2_eq]) ((hdW_face fj).trans (hdW_face fk).symm)
      k_seg (by omega) hd2_eq (by simpa [hd2_eq] using hmin_seg) hnodup
      B (Or.inr ⟨0, Nat.zero_le _, hd1_tail⟩) (Or.inr ⟨t₂, le_rfl, hd2_tail⟩)
      xR (by rwa [hd1_tail, hd2_tail]) hxR_supp
      (dW f0) (dW fk) ha1_mem ((hdW_face fk).trans (hdW_face fj).symm) (by rwa [← hd2_eq])
      _ _ hv1_inc hv1_notB hv2_inc hv2_notB hreach.symm
  -- Extract AltChain suffixes LP, LQ and invoke not_pfaffian_of_k33_on_cycle!
  obtain ⟨hLP_raw, hLP_mem, hLP_idx⟩ := dirPath_suffix_altChain_local pmG hpm0 P₁ hP1l t₁ ht₁_lt
  obtain ⟨hLQ_raw, hLQ_mem, hLQ_idx⟩ := dirPath_suffix_altChain_local pmG hpm0 P₂ hP2l t₂ ht₂_lt
  have hLP : AltChain G pmG (uC ⟨fi.val, fi.isLt⟩) w₀ ((P₁.verts.drop (t₁ + 1)).dropLast) := by
    rwa [← hfi_eq]
  have hLQ : AltChain G pmG (uC ⟨fk.val, fk.isLt⟩) w₀ ((P₂.verts.drop (t₂ + 1)).dropLast) := by
    rwa [← hfk_eq]
  exact not_pfaffian_of_k33_on_cycle hpf u₀ w₀ hadj pmG hpmG hpm0 n hn uC wC huC_inj hwC_inj
    huC_ne0 hpmC hadj_next fi.val j fk.val hij hjk fk.isLt
    (hwC0 ▸ hadj_w1.1) (hwCj ▸ hadj_w2.1)
    ((P₁.verts.drop (t₁ + 1)).dropLast) ((P₂.verts.drop (t₂ + 1)).dropLast)
    hLP hLQ
    (fun v hv ↦ (hLP_mem v hv).2) (fun v hv ↦ (hLQ_mem v hv).2)
    (fun v hv r ↦ by rcases hLP_idx v hv with ⟨s, hs, hgt, rfl⟩; exact ht₁_max s hs hgt r)
    (fun v hv r ↦ by rcases hLQ_idx v hv with ⟨s, hs, hgt, rfl⟩; exact ht₂_max s hs hgt r)
    (fun v hvP hvQ ↦ (hLP_mem v hvP).2 (hPdisj v (hLP_mem v hvP).1 (hLQ_mem v hvQ).1))



/-- Orientation reversal (mirror image) of a SphereBipMap: replaces σ with σ⁻¹.
Then φ' = σ⁻¹ ∘ rev = rev ∘ φ⁻¹ ∘ rev, so faceOf' d = faceOf (rev d). -/
noncomputable def SphereBipMap.mirror {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (M : SphereBipMap G) : SphereBipMap G := by
  classical
  let σ' : Equiv.Perm (Dart G) := M.σ.symm
  have hrev_inv : ∀ d : Dart G, Dart.rev (Dart.rev d) = d := fun ⟨⟨⟨u, w⟩, b⟩, _⟩ ↦ by cases b <;> rfl
  have hrev_symm : (Dart.rev : Equiv.Perm (Dart G)).symm = Dart.rev :=
    Equiv.ext fun d ↦ (Equiv.symm_apply_eq _).mpr (hrev_inv d).symm
  have hφ_symm : ∀ d : Dart G, (σ' * (Dart.rev : Equiv.Perm (Dart G))) d =
      Dart.rev (M.φ.symm (Dart.rev d)) := by
    intro d
    change M.σ.symm (Dart.rev d) = Dart.rev ((M.σ * (Dart.rev : Equiv.Perm (Dart G)))⁻¹ (Dart.rev d))
    rw [mul_inv_rev]
    change M.σ.symm (Dart.rev d) = Dart.rev ((Dart.rev : Equiv.Perm (Dart G)).symm (M.σ.symm (Dart.rev d)))
    rw [hrev_symm, hrev_inv]
  have hφ'_iter : ∀ (k : ℕ) (d : Dart G),
      ((σ' * (Dart.rev : Equiv.Perm (Dart G)))^[k]) d = Dart.rev ((M.φ.symm^[k]) (Dart.rev d)) := by
    intro k; induction k with
    | zero => intro d; simp [hrev_inv]
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hφ_symm, hrev_inv]
  have hinv_perm : ∀ (π : Equiv.Perm (Dart G)) (m : ℕ) (x : Dart G), (π.symm^[m]) ((π^[m]) x) = x := by
    intro π m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
      exact π.symm_apply_apply x
  have hinv_perm' : ∀ (π : Equiv.Perm (Dart G)) (m : ℕ) (x : Dart G), (π^[m]) ((π.symm^[m]) x) = x := by
    intro π m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
      exact π.apply_symm_apply x
  exact
    { σ := σ'
      tail_σ := fun d ↦ by
        have := M.tail_σ (M.σ.symm d)
        simpa [σ'] using this.symm
      σ_trans := fun d₁ d₂ ht ↦ by
        rcases M.σ_trans d₂ d₁ ht.symm with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [← hk]; exact hinv_perm M.σ k d₂
      F := M.F
      instFintypeF := M.instFintypeF
      instDecEqF := M.instDecEqF
      faceOf := fun d ↦ M.faceOf (Dart.rev d)
      faceOf_surj := fun f ↦ by
        rcases M.faceOf_surj f with ⟨d, rfl⟩
        exact ⟨Dart.rev d, by simp [hrev_inv]⟩
      faceOf_eq_iff := fun d₁ d₂ ↦ by
        rw [M.faceOf_eq_iff]
        have hord_pos : 0 < orderOf M.φ := orderOf_pos M.φ
        let p := orderOf M.φ
        constructor
        · rintro ⟨k, hk⟩
          let m := p - k % p
          have hpow : M.φ ^ (m + k) = 1 := by
            have h1 : (m + k) % p = 0 := by
              dsimp [m]
              have hlt : k % p < p := Nat.mod_lt k hord_pos
              have hdiv := Nat.div_add_mod k p
              have : p - k % p + k = p * (k / p + 1) := by rw [Nat.mul_add, mul_one]; omega
              rw [this, Nat.mul_mod_right]
            exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_of_mod_eq_zero h1)
          have hstep : (M.φ.symm^[m]) (Dart.rev d₁) = Dart.rev d₂ := by
            have h1 : (M.φ^[m]) (Dart.rev d₂) = Dart.rev d₁ := by
              rw [← hk]
              change (M.φ^[m]) ((M.φ^[k]) (Dart.rev d₁)) = Dart.rev d₁
              rw [← Function.iterate_add_apply]
              change (M.φ ^ (m + k)) (Dart.rev d₁) = Dart.rev d₁
              rw [hpow]; rfl
            rw [← h1, hinv_perm M.φ m (Dart.rev d₂)]
          exact ⟨m, by rw [hφ'_iter, hstep, hrev_inv]⟩
        · rintro ⟨k, hk⟩
          rw [hφ'_iter] at hk
          have h1 : (M.φ.symm^[k]) (Dart.rev d₁) = Dart.rev d₂ := by
            have := congrArg Dart.rev hk
            simpa [hrev_inv] using this
          let m := p - k % p
          have hpow : M.φ ^ (m + k) = 1 := by
            have hmod : (m + k) % p = 0 := by
              dsimp [m]
              have hlt : k % p < p := Nat.mod_lt k hord_pos
              have hdiv := Nat.div_add_mod k p
              have : p - k % p + k = p * (k / p + 1) := by rw [Nat.mul_add, mul_one]; omega
              rw [this, Nat.mul_mod_right]
            exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_of_mod_eq_zero hmod)
          refine ⟨m, ?_⟩
          have h2 : (M.φ^[k]) (Dart.rev d₂) = Dart.rev d₁ := by rw [← h1, hinv_perm' M.φ k (Dart.rev d₁)]
          change (M.φ^[m]) (Dart.rev d₁) = Dart.rev d₂
          rw [← h2, ← Function.iterate_add_apply]
          change (M.φ ^ (m + k)) (Dart.rev d₂) = Dart.rev d₂
          rw [hpow]; rfl
      euler := M.euler }


end Case4Helpers


section Case4Obs4BAndLemma45

open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **Forced shared-endpoint case obs4B1L:**
If u₂'s neighbors around v₁ lie in [d₁, d₂) with w_k = (σ⁻¹ d₂).w adjacent to u₂,
and u₁'s neighbors (other than w_k and d₁.w) lie in [d₂, d₁), AND u₂ is adjacent to d₁.w,
and G is a Pfaffian brace, then G admits a SphereBipMap!
(If deleting (u₁, d₁.w) makes u₁, d₁.w co-facial, add it back; otherwise not_pfaffian_addEdge_not_cofacing_of_isBrace gives False.) -/
theorem hbicW_caseB_obs4B1L
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (d₁ d₂ d_v0 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd1_tail : d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd2_tail : d₂.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd12_ne : d₁ ≠ d₂)
    (hv0_face : M'.faceOf d_v0 = M'.faceOf d₁)
    (hv0_head : d_v0.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (hd1_u1 : G.adj u₁ d₁.1.1.2.1)
    (hd1_u2 : G.adj u₂ d₁.1.1.2.1)
    (hwk_u2 : G.adj u₂ (M'.σ.symm d₂).1.1.2.1)
    (hsplit_u2 : ∀ w (hw : w ≠ w₀), G.adj u₂ w →
      ∃ (ha : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ ⟨w, hw⟩),
        inCyclicArc M'.σ d₁ d₂ ⟨((⟨u₁, hdeg.1⟩, ⟨w, hw⟩), false), ha⟩)
    (hsplit_u1 : ∀ w (hw : w ≠ w₀), G.adj u₁ w → w ≠ (M'.σ.symm d₂).1.1.2.1 → w ≠ d₁.1.1.2.1 →
      ∃ (ha : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ ⟨w, hw⟩),
        inCyclicArc M'.σ d₂ d₁ ⟨((⟨u₁, hdeg.1⟩, ⟨w, hw⟩), false), ha⟩) :
    Nonempty (SphereBipMap G) := by
  classical
  let w_first : W := d₁.1.1.2.1
  have hw_first_ne : w_first ≠ w₀ := d₁.1.1.2.2
  have hu0_ne_u1 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu1_ne_u2 : u₁ ≠ u₂ := hdeg.1
  let G' := deleteEdge G u₁ w_first
  have hadj' : G'.adj u₀ w₀ := ⟨hadj, fun h ↦ hu0_ne_u1 h.1⟩
  have hdeg' : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₁ u₂ := by
    refine ⟨hdeg.1, fun u ↦ ?_⟩
    have h := hdeg.2 u
    simp only [deleteEdge, G'] at h ⊢
    constructor
    · rintro ⟨⟨ha, _⟩, hne⟩; exact h.mp ⟨ha, hne⟩
    · intro hu; rcases h.mpr hu with ⟨ha, hne⟩; exact ⟨⟨ha, fun he ↦ hw_first_ne he.2.symm⟩, hne⟩
  have hbic_eq : ∀ (u : {u : U // u ≠ u₂}) (w : {w : W // w ≠ w₀}),
      (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂).adj u w ↔
      (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u w := by
    intro u w
    by_cases hu : u.1 = u₁
    · have hu_eq : u = ⟨u₁, hdeg.1⟩ := Subtype.ext hu
      subst hu_eq
      rw [bicontractW_adj_v1_iff hdeg' w, bicontractW_adj_v1_iff hdeg w]
      simp only [G', deleteEdge]
      by_cases hw : w.1 = w_first
      · rw [hw]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
          fun _ ↦ Or.inr ⟨hd1_u2, fun he ↦ hu1_ne_u2 he.1.symm⟩⟩
      · exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
          fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, fun he ↦ hw he.2⟩)
            (fun h2 ↦ Or.inr ⟨h2, fun he ↦ hu1_ne_u2 he.1.symm⟩)⟩
    · rw [bicontractW_adj_other_iff u hu w, bicontractW_adj_other_iff u hu w]
      simp only [G', deleteEdge]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun he ↦ hu he.1⟩⟩
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let H' := bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂
  have hH'br : H'.IsBrace := by
    refine ⟨hHbr.1, fun S hSne hSle ↦ ?_⟩
    convert hHbr.2 S hSne hSle using 2
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hbic_eq u w).mp h⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (hbic_eq u w).mpr h⟩⟩
  let eIso : BipGraph.Iso H H' :=
    { eU := Equiv.refl _, eW := Equiv.refl _, map_adj := fun u w ↦ hbic_eq u w }
  let M'' : SphereBipMap H' := SphereBipMap.iso M' eIso
  let castD : Dart H → Dart H' := fun d ↦ ⟨d.1, (hbic_eq d.1.1.1 d.1.1.2).mpr d.2⟩
  have hcast_σ : ∀ x : Dart H, M''.σ (castD x) = castD (M'.σ x) := fun x ↦ rfl
  have hcast_σ_symm : ∀ x : Dart H, M''.σ.symm (castD x) = castD (M'.σ.symm x) := fun x ↦ rfl
  have hcast_arc : ∀ a b c : Dart H, inCyclicArc M'.σ a b c →
      inCyclicArc M''.σ (castD a) (castD b) (castD c) := by
    intro a b c ⟨k, hk_eq, hk_ne⟩
    have hiter : ∀ m (x : Dart H), (M''.σ^[m]) (castD x) = castD ((M'.σ^[m]) x) := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcast_σ]
    exact ⟨k, by rw [hiter, hk_eq], fun i hi h ↦ hk_ne i hi (by
      have h1 : castD ((M'.σ^[i]) a) = castD b := (hiter i a).symm.trans h
      exact Subtype.ext (congrArg (fun d : Dart H' ↦ d.1) h1))⟩
  have hwk_eq : (M''.σ.symm (castD d₂)).1.1.2.1 = (M'.σ.symm d₂).1.1.2.1 := by rw [hcast_σ_symm]
  obtain ⟨MG'⟩ := hbicW_caseB_planar (G := G') h5 hH'br hadj' hdeg' M''
    (castD d₁) (castD d₂) (castD d_v0) hd1_tail hd2_tail
    (fun h ↦ hd12_ne (Subtype.ext (congrArg (fun d : Dart H' ↦ d.1) h)))
    hv0_face hv0_head
    (by rw [hwk_eq]; exact ⟨hwk_u2, fun he ↦ hu1_ne_u2 he.1.symm⟩)
    (fun w hw h2 ↦ by
      rcases hsplit_u2 w hw h2.1 with ⟨ha, harc⟩
      exact ⟨(hbic_eq _ _).mpr ha, hcast_arc _ _ _ harc⟩)
    (fun w hw h1 hwk ↦ by
      have hwne : w ≠ w_first := fun h ↦ h1.2 ⟨rfl, h⟩
      rw [hwk_eq] at hwk
      rcases hsplit_u1 w hw h1.1 hwk hwne with ⟨ha, harc⟩
      exact ⟨(hbic_eq _ _).mpr ha, hcast_arc _ _ _ harc⟩)
  by_cases hcof : ∃ d_u d_w : Dart G', MG'.faceOf d_u = MG'.faceOf d_w ∧
      d_u.head = Sum.inl u₁ ∧ d_w.head = Sum.inr w_first
  · rcases hcof with ⟨d_u, d_w, hface, hdu, hdw⟩
    have hnot : ¬ G'.adj u₁ w_first := fun h ↦ h.2 ⟨rfl, rfl⟩
    let MG := MG'.addEdge_cofacing hnot d_u d_w hface hdu hdw
    refine ⟨SphereBipMap.castAdj MG (fun u w ↦ ?_)⟩
    simp only [addEdge, G', deleteEdge]
    by_cases h : u = u₁ ∧ w = w_first
    · rcases h with ⟨rfl, rfl⟩; exact ⟨fun _ ↦ hd1_u1, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨fun hx ↦ hx.elim (fun ha ↦ ha.1) (fun ha ↦ False.elim (h ha)), fun ha ↦ Or.inl ⟨ha, h⟩⟩
  · exfalso
    exact not_pfaffian_addEdge_not_cofacing_of_isBrace (by omega) hpf hd1_u1 hGbr MG'
      (fun d_u d_w hface hdu hdw ↦ hcof ⟨d_u, d_w, hface, hdu, hdw⟩)

/-- **3-connectivity of braces:** Deleting any 2 vertices {a, b} from a brace with |U| ≥ 4
leaves a connected graph (via BipReachAvoiding). -/
lemma isBrace_no_two_cut {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (a b : U ⊕ W) (x y : U ⊕ W)
    (hx : x ∉ ({a, b} : Set (U ⊕ W))) (hy : y ∉ ({a, b} : Set (U ⊕ W))) :
    BipReachAvoiding H {a, b} x y := by
  classical
  by_contra hnot
  let B : Set (U ⊕ W) := {a, b}
  let XU : Finset U := Finset.univ.filter (fun u ↦ BipReachAvoiding H B x (Sum.inl u))
  let XW : Finset W := Finset.univ.filter (fun w ↦ BipReachAvoiding H B x (Sum.inr w))
  let YU : Finset U := Finset.univ.filter (fun u ↦ Sum.inl u ∉ B ∧ ¬ BipReachAvoiding H B x (Sum.inl u))
  let YW : Finset W := Finset.univ.filter (fun w ↦ Sum.inr w ∉ B ∧ ¬ BipReachAvoiding H B x (Sum.inr w))
  let BU : Finset U := Finset.univ.filter (fun u ↦ Sum.inl u ∈ B)
  let BW : Finset W := Finset.univ.filter (fun w ↦ Sum.inr w ∈ B)
  have hB_card : BU.card + BW.card ≤ 2 := by
    have h1 : (BU.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ BW.map ⟨Sum.inr, Sum.inr_injective⟩).card ≤ 2 := by
      have hsub : BU.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ BW.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ ({a, b} : Finset (U ⊕ W)) := by
        intro v hv
        simp only [BU, BW, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hv
        rcases hv with ⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩
        · simpa [B] using hu
        · simpa [B] using hw
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hdisj : Disjoint (BU.map ⟨Sum.inl, Sum.inl_injective⟩) (BW.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hv1 hv2
      rcases hv1 with ⟨u, _, rfl⟩; rcases hv2 with ⟨w, _, h⟩; exact Sum.inr_ne_inl h
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at h1
    exact h1
  have hU_part : XU.card + YU.card + BU.card = Fintype.card U := by
    have h1 : Disjoint XU YU := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (Finset.mem_filter.mp hu2).2.2 (Finset.mem_filter.mp hu1).2
    have h2 : Disjoint (XU ∪ YU) BU := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      have hB := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with h | h
      · exact (Finset.mem_filter.mp h).2.end_notMem hB
      · exact (Finset.mem_filter.mp h).2.1 hB
    have hunion : XU ∪ YU ∪ BU = Finset.univ := by
      ext u; simp only [XU, YU, BU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hB : Sum.inl u ∈ B
      · exact Or.inr hB
      · by_cases hr : BipReachAvoiding H B x (Sum.inl u)
        · exact Or.inl (Or.inl hr)
        · exact Or.inl (Or.inr ⟨hB, hr⟩)
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]
  have hW_part : XW.card + YW.card + BW.card = Fintype.card W := by
    have h1 : Disjoint XW YW := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      (Finset.mem_filter.mp hw2).2.2 (Finset.mem_filter.mp hw1).2
    have h2 : Disjoint (XW ∪ YW) BW := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have hB := (Finset.mem_filter.mp hw2).2
      rcases Finset.mem_union.mp hw1 with h | h
      · exact (Finset.mem_filter.mp h).2.end_notMem hB
      · exact (Finset.mem_filter.mp h).2.1 hB
    have hunion : XW ∪ YW ∪ BW = Finset.univ := by
      ext w; simp only [XW, YW, BW, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hB : Sum.inr w ∈ B
      · exact Or.inr hB
      · by_cases hr : BipReachAvoiding H B x (Sum.inr w)
        · exact Or.inl (Or.inl hr)
        · exact Or.inl (Or.inr ⟨hB, hr⟩)
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]
  have hX_ne : XU.Nonempty ∨ XW.Nonempty := by
    cases x with
    | inl u => exact Or.inl ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl hx⟩⟩
    | inr w => exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl hx⟩⟩
  have hY_ne : YU.Nonempty ∨ YW.Nonempty := by
    cases y with
    | inl u => exact Or.inl ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hnot⟩⟩
    | inr w => exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hnot⟩⟩
  -- No edges between X and Y!
  have hNX : ∀ u ∈ XU, ∀ w, H.adj u w → w ∈ XW ∪ BW := by
    intro u hu w hadj
    by_cases hwB : Sum.inr w ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        .stepU (Finset.mem_filter.mp hu).2 hadj hwB⟩)
  have hNY : ∀ u ∈ YU, ∀ w, H.adj u w → w ∈ YW ∪ BW := by
    intro u hu w hadj
    by_cases hwB : Sum.inr w ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB, fun hr ↦ ?_⟩)
      exact (Finset.mem_filter.mp hu).2.2 (.stepW hr hadj (Finset.mem_filter.mp hu).2.1)
  have hNXW : ∀ w ∈ XW, ∀ u, H.adj u w → u ∈ XU ∪ BU := by
    intro w hw u hadj
    by_cases huB : Sum.inl u ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        .stepW (Finset.mem_filter.mp hw).2 hadj huB⟩)
  have hNYW : ∀ w ∈ YW, ∀ u, H.adj u w → u ∈ YU ∪ BU := by
    intro w hw u hadj
    by_cases huB : Sum.inl u ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, fun hr ↦ ?_⟩)
      exact (Finset.mem_filter.mp hw).2.2 (.stepU hr hadj (Finset.mem_filter.mp hw).2.1)
  have hcard : Fintype.card U = Fintype.card W := hbr.1
  -- Brace inequalities on XU, YU, XW, YW!
  have hbrU : ∀ S : Finset U, S.Nonempty → S.card ≤ Fintype.card U - 2 →
      S.card + 2 ≤ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, H.adj u w)).card :=
    fun S hne hle ↦ hbr.2 S hne (by omega)
  have hbrW : ∀ T : Finset W, T.Nonempty → T.card ≤ Fintype.card W - 2 →
      T.card + 2 ≤ (Finset.univ.filter (fun u : U ↦ ∃ w ∈ T, H.adj u w)).card :=
    fun T hne hle ↦ (isBrace_dual hbr).2 T hne (by omega)
  -- Bound XU + 2 ≤ XW + BW when XU nonempty and ≤ n - 2
  have hXU_le : XU.Nonempty → XU.card ≤ Fintype.card U - 2 → XU.card + 2 ≤ XW.card + BW.card := fun hne hle ↦ by
    have h1 := hbrU XU hne hle
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u ∈ XU, H.adj u w) ⊆ XW ∪ BW := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, ha⟩; exact hNX u hu w ha
    exact h1.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le XW BW))
  have hYU_le : YU.Nonempty → YU.card ≤ Fintype.card U - 2 → YU.card + 2 ≤ YW.card + BW.card := fun hne hle ↦ by
    have h1 := hbrU YU hne hle
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u ∈ YU, H.adj u w) ⊆ YW ∪ BW := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, ha⟩; exact hNY u hu w ha
    exact h1.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le YW BW))
  have hXW_le : XW.Nonempty → XW.card ≤ Fintype.card W - 2 → XW.card + 2 ≤ XU.card + BU.card := fun hne hle ↦ by
    have h1 := hbrW XW hne hle
    have hsub : Finset.univ.filter (fun u : U ↦ ∃ w ∈ XW, H.adj u w) ⊆ XU ∪ BU := by
      intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨w, hw, ha⟩; exact hNXW w hw u ha
    exact h1.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le XU BU))
  have hYW_le : YW.Nonempty → YW.card ≤ Fintype.card W - 2 → YW.card + 2 ≤ YU.card + BU.card := fun hne hle ↦ by
    have h1 := hbrW YW hne hle
    have hsub : Finset.univ.filter (fun u : U ↦ ∃ w ∈ YW, H.adj u w) ⊆ YU ∪ BU := by
      intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨w, hw, ha⟩; exact hNYW w hw u ha
    exact h1.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le YU BU))
  -- Also if XU = ∅ then XW ≠ ∅ so every w ∈ XW has deg ≥ 3 into BU (card ≤ 2), impossible!
  have hXU_ne : XU.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rcases hX_ne with h1 | hXW_ne
    · exact h0 ▸ Finset.nonempty_iff_ne_empty.mp h1 <| rfl
    · rcases hXW_ne with ⟨w, hw⟩
      have h1 := hbrW {w} (Finset.singleton_nonempty w) (by simp; omega)
      have hsub : Finset.univ.filter (fun u : U ↦ ∃ w' ∈ ({w} : Finset W), H.adj u w') ⊆ BU := by
        intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨w', hw', ha⟩
        rw [Finset.mem_singleton.mp hw'] at ha
        have := hNXW w hw u ha; rw [h0, Finset.empty_union] at this; exact this
      have := h1.trans (Finset.card_le_card hsub)
      simp only [Finset.card_singleton] at this; omega
  have hYU_ne : YU.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rcases hY_ne with h1 | hYW_ne
    · exact h0 ▸ Finset.nonempty_iff_ne_empty.mp h1 <| rfl
    · rcases hYW_ne with ⟨w, hw⟩
      have h1 := hbrW {w} (Finset.singleton_nonempty w) (by simp; omega)
      have hsub : Finset.univ.filter (fun u : U ↦ ∃ w' ∈ ({w} : Finset W), H.adj u w') ⊆ BU := by
        intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨w', hw', ha⟩
        rw [Finset.mem_singleton.mp hw'] at ha
        have := hNYW w hw u ha; rw [h0, Finset.empty_union] at this; exact this
      have := h1.trans (Finset.card_le_card hsub)
      simp only [Finset.card_singleton] at this; omega
  have hXW_ne : XW.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rcases hXU_ne with ⟨u, hu⟩
    have h1 := hbrU {u} (Finset.singleton_nonempty u) (by simp; omega)
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u' ∈ ({u} : Finset U), H.adj u' w) ⊆ BW := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u', hu', ha⟩
      rw [Finset.mem_singleton.mp hu'] at ha
      have := hNX u hu w ha; rw [h0, Finset.empty_union] at this; exact this
    have := h1.trans (Finset.card_le_card hsub)
    simp only [Finset.card_singleton] at this; omega
  have hYW_ne : YW.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rcases hYU_ne with ⟨u, hu⟩
    have h1 := hbrU {u} (Finset.singleton_nonempty u) (by simp; omega)
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u' ∈ ({u} : Finset U), H.adj u' w) ⊆ BW := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u', hu', ha⟩
      rw [Finset.mem_singleton.mp hu'] at ha
      have := hNY u hu w ha; rw [h0, Finset.empty_union] at this; exact this
    have := h1.trans (Finset.card_le_card hsub)
    simp only [Finset.card_singleton] at this; omega
  -- Every single vertex in XU / YU has ≥ 3 neighbors, so XW + BW ≥ 3 and YW + BW ≥ 3!
  have hXW_ge3 : 3 ≤ XW.card + BW.card := by
    rcases hXU_ne with ⟨u, hu⟩
    have h1 := hbrU {u} (Finset.singleton_nonempty u) (by simp; omega)
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u' ∈ ({u} : Finset U), H.adj u' w) ⊆ XW ∪ BW := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u', hu', ha⟩
      rw [Finset.mem_singleton.mp hu'] at ha; exact hNX u hu w ha
    have := h1.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le XW BW))
    simp only [Finset.card_singleton] at this; omega
  have hYW_ge3 : 3 ≤ YW.card + BW.card := by
    rcases hYU_ne with ⟨u, hu⟩
    have h1 := hbrU {u} (Finset.singleton_nonempty u) (by simp; omega)
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u' ∈ ({u} : Finset U), H.adj u' w) ⊆ YW ∪ BW := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u', hu', ha⟩
      rw [Finset.mem_singleton.mp hu'] at ha; exact hNY u hu w ha
    have := h1.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le YW BW))
    simp only [Finset.card_singleton] at this; omega
  -- Now all four of XU, YU, XW, YW are nonempty!
  have h1 := Finset.card_pos.mpr hXU_ne
  have h2 := Finset.card_pos.mpr hYU_ne
  have h3 := Finset.card_pos.mpr hXW_ne
  have h4' := Finset.card_pos.mpr hYW_ne
  by_cases hXU_big : XU.card ≤ Fintype.card U - 2
  · have hA := hXU_le hXU_ne hXU_big
    by_cases hYU_big : YU.card ≤ Fintype.card U - 2
    · have hB := hYU_le hYU_ne hYU_big; omega
    · -- YU.card = n - 1, so XU.card = 1, BU.card = 0, BW.card ≤ 2
      by_cases hXW_big : XW.card ≤ Fintype.card W - 2
      · have hD := hXW_le hXW_ne hXW_big; omega
      · have hE := hYW_le hYW_ne (by omega); omega
  · -- XU.card = n - 1, so YU.card = 1, BU.card = 0
    have hYU_big : YU.card ≤ Fintype.card U - 2 := by omega
    have hB := hYU_le hYU_ne hYU_big
    by_cases hYW_big : YW.card ≤ Fintype.card W - 2
    · have hD := hYW_le hYW_ne hYW_big; omega
    · have hE := hXW_le hXW_ne (by omega); omega

/-- In any StrictHall bipartite graph with perfect matching pm, D(K, pm) is strongly connected:
there exists a simple DirPath from any a to any b. -/
lemma exists_dirPath_of_strictHall {U' W' : Type*} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {K : BipGraph U' W'}
    (hsh : StrictHall K) (pm : U' ≃ W') (hpm : ∀ u, K.adj u (pm u)) (a b : U') :
    ∃ P : DirPath K pm, P.head = a ∧ P.last = b := by
  classical
  let R : Finset U' := Finset.univ.filter (fun v ↦ ∃ P : DirPath K pm, P.head = a ∧ P.last = v)
  have haR : a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨{ verts := [a], hne := by simp, hnodup := by simp, hstep := fun i hi ↦ by simp at hi }, rfl, rfl⟩⟩
  have hR_univ : R = Finset.univ := by
    by_contra hne
    have hlt : R.card < Fintype.card U' := by
      have hle := Finset.card_le_univ R
      have hneq : R.card ≠ Fintype.card U' := fun h ↦ hne (Finset.eq_univ_of_card R h)
      omega
    have hN := hsh.2.1 R ⟨a, haR⟩ hlt
    have hpm_sub : R.image pm ⊆ nbrU K R := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hpm u⟩
    have hpm_card : (R.image pm).card = R.card := Finset.card_image_of_injective R pm.injective
    have hex : ∃ w ∈ nbrU K R, w ∉ R.image pm := by
      by_contra hall
      push_neg at hall
      have := Finset.card_le_card (show nbrU K R ⊆ R.image pm from hall)
      omega
    rcases hex with ⟨w, hwN, hwNot⟩
    rcases (Finset.mem_filter.mp hwN).2 with ⟨u, huR, hadj⟩
    let v : U' := pm.symm w
    have hvNotR : v ∉ R := fun hv ↦ hwNot (Finset.mem_image.mpr ⟨v, hv, pm.apply_symm_apply w⟩)
    rcases (Finset.mem_filter.mp huR).2 with ⟨P, hPh, hPl⟩
    have hvNotP : v ∉ P.verts := by
      intro hvP
      -- Prefix of P up to v would show v ∈ R!
      rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, hvk⟩
      let Q : DirPath K pm :=
        { verts := P.verts.take (k + 1)
          hne := by intro h; have hlen := congrArg List.length h; simp only [List.length_take, List.length_nil] at hlen; omega
          hnodup := P.hnodup.take
          hstep := fun i hi ↦ by
            have hi' : i + 1 < k + 1 := by simp [List.length_take] at hi; omega
            have h1 : (P.verts.take (k + 1))[i] = P.verts[i] := List.getElem_take
            have h2 : (P.verts.take (k + 1))[i + 1] = P.verts[i + 1] := List.getElem_take
            rw [h1, h2]; exact P.hstep i (by omega) }
      have hQh : Q.head = a := by
        simpa [Q, DirPath.head, List.head_eq_getElem_zero] using hPh
      have hQl : Q.last = v := by
        rw [DirPath.last, List.getLast_eq_getElem]
        have hlen : Q.verts.length = k + 1 := by simp [Q, List.length_take]; omega
        simp only [Q, hlen, Nat.add_sub_cancel, List.getElem_take, hvk]
      exact hvNotR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q, hQh, hQl⟩)
    let P' : DirPath K pm :=
      { verts := P.verts ++ [v]
        hne := by simp
        hnodup := List.nodup_append.mpr ⟨P.hnodup, List.nodup_singleton v, fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hy]; intro h; exact hvNotP (h ▸ hx)⟩
        hstep := fun i hi ↦ by
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt' : i + 1 < P.verts.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']
            exact P.hstep i hlt'
          · have hi_eq : i = P.verts.length - 1 := by omega
            have h1 : (P.verts ++ [v])[i] = u := by
              rw [List.getElem_append_left (by omega)]
              have := hPl; rw [DirPath.last, List.getLast_eq_getElem] at this
              simpa [hi_eq] using this
            have h2 : (P.verts ++ [v])[i + 1] = v := by
              rw [List.getElem_append_right (by omega)]
              have : i + 1 - P.verts.length = 0 := by omega
              simp [this]
            rw [h1, h2]; simpa [v] using hadj }
    have hP'h : P'.head = a := by
      simpa [P', DirPath.head, List.head_eq_getElem_zero, List.getElem_append_left (List.length_pos_of_ne_nil P.hne)] using hPh
    have hP'l : P'.last = v := by simp [P', DirPath.last]
    exact hvNotR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P', hP'h, hP'l⟩)
  have hbR : b ∈ R := by rw [hR_univ]; exact Finset.mem_univ b
  exact (Finset.mem_filter.mp hbR).2

end Case4Obs4BAndLemma45


section Corollary43

open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Inductively extract a ZMod 2 edge-chain xR from a BipReachAvoiding walk,
with boundary Pi.single v₁ 1 + Pi.single v₂ 1 and supported solely on edges with both endpoints
in the reachable set {v | BipReachAvoiding G B v₁ v}. -/
lemma bipReachAvoiding_to_bdryVec {G : BipGraph U W} {B : Set (U ⊕ W)} {v₁ v₂ : U ⊕ W}
    (h : BipReachAvoiding G B v₁ v₂) :
    ∃ xR : SphereMap.Edge G → ZMod 2,
      bdryMap G xR = Pi.single v₁ (1 : ZMod 2) + Pi.single v₂ 1 ∧
      ∀ a : Dart G, ¬ BipReachAvoiding G B v₁ a.tail → xR a.edge = 0 := by
  classical
  induction h with
  | refl hv =>
    refine ⟨0, ?_, fun _ _ ↦ rfl⟩
    ext v; simp [zmod2_add_self]
  | @stepU u w hreach hadj hw ih =>
    rcases ih with ⟨xR, hbdry, hsupp⟩
    let e : SphereMap.Edge G := ⟨(u, w), hadj⟩
    refine ⟨xR + Pi.single e 1, ?_, ?_⟩
    · rw [map_add, hbdry, bdryMap_single e]
      ext v; simp only [Pi.add_apply]
      exact (by decide : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c) _ _ _
    · intro a ha
      simp only [Pi.add_apply, hsupp a ha, zero_add]
      have hne : a.edge ≠ e := by
        intro heq
        rcases a with ⟨⟨⟨u', w'⟩, b'⟩, ha'⟩
        have hpair : (u', w') = (u, w) := congrArg Subtype.val heq
        rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
        cases b'
        · exact ha hreach
        · exact ha (.stepU hreach hadj hw)
      simp [Pi.single_apply, hne]
  | @stepW u w hreach hadj hu ih =>
    rcases ih with ⟨xR, hbdry, hsupp⟩
    let e : SphereMap.Edge G := ⟨(u, w), hadj⟩
    refine ⟨xR + Pi.single e 1, ?_, ?_⟩
    · rw [map_add, hbdry, bdryMap_single e]
      ext v; simp only [Pi.add_apply]
      exact (by decide : ∀ a b c : ZMod 2, (a + b) + (c + b) = a + c) _ _ _
    · intro a ha
      simp only [Pi.add_apply, hsupp a ha, zero_add]
      have hne : a.edge ≠ e := by
        intro heq
        rcases a with ⟨⟨⟨u', w'⟩, b'⟩, ha'⟩
        have hpair : (u', w') = (u, w) := congrArg Subtype.val heq
        rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
        cases b'
        · exact ha (.stepW hreach hadj hu)
        · exact ha hreach
      simp [Pi.single_apply, hne]

/-- Undirected adjacency predicate on U ⊕ W for a BipGraph. -/
def BipAdj (G : BipGraph U W) : U ⊕ W → U ⊕ W → Prop
  | Sum.inl u, Sum.inr w => G.adj u w
  | Sum.inr w, Sum.inl u => G.adj u w
  | _, _ => False

lemma BipAdj.symm {G : BipGraph U W} {a b : U ⊕ W} (h : BipAdj G a b) : BipAdj G b a := by
  cases a <;> cases b <;> exact h


lemma dart_edge_eq_tail_or_head {G : BipGraph U W} {a b : Dart G} (h : a.edge = b.edge) :
    (a.tail = b.tail ∧ a.head = b.head) ∨ (a.tail = b.head ∧ a.head = b.tail) := by
  have hp : a.1.1 = b.1.1 := congrArg Subtype.val h
  rcases a with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩; rcases b with ⟨⟨⟨u2, w2⟩, b2⟩, _⟩
  rcases Prod.ext_iff.mp hp with ⟨rfl, rfl⟩
  cases b1 <;> cases b2 <;> simp [Dart.tail, Dart.head]

lemma BipAdj.toDart {G : BipGraph U W} {a b : U ⊕ W} (h : BipAdj G a b) :
    ∃ d : Dart G, d.tail = a ∧ d.head = b := by
  cases a with
  | inl u =>
    cases b with
    | inl _ => exact False.elim h
    | inr w => exact ⟨⟨((u, w), false), h⟩, rfl, rfl⟩
  | inr w =>
    cases b with
    | inl u => exact ⟨⟨((u, w), true), h⟩, rfl, rfl⟩
    | inr _ => exact False.elim h

/-- One-sided crossing contradiction at a shared facial vertex d2:
if X connects d1 and d2 via dart eX, Y connects d2 and d3 via dart eY (i₁ < i₂ < i₃),
and eX precedes eY in the rotation M.σ starting at d2, then False! -/
lemma no_crossing_at_shared_face_vertex {H : BipGraph U W} (M : SphereBipMap H)
    (h2 : IsBip2Connected H) [Nonempty (U ⊕ W)]
    (F : M.F) (n : ℕ) (hn : 2 ≤ n) (d₀ : Dart H) (hd₀_face : M.faceOf d₀ = F)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀)
    (VF : Set (U ⊕ W)) (hVF_def : ∀ v, v ∈ VF ↔ ∃ i < 2 * n, v = ((M.φ^[i]) d₀).tail)
    (x y : U ⊕ W) (hxy : ¬ BipReachAvoiding H VF x y)
    (i₁ i₂ i₃ : ℕ) (hi1 : i₁ < i₂) (hi2 : i₂ < i₃) (hi3 : i₃ < 2 * n)
    (ux1 ux2 : U ⊕ W) (hux1 : BipReachAvoiding H VF x ux1) (hux2 : BipReachAvoiding H VF x ux2)
    (hadj_x1 : BipAdj H ((M.φ^[i₁]) d₀).tail ux1)
    (eX : Dart H) (heX_tail : eX.tail = ((M.φ^[i₂]) d₀).tail) (heX_head : eX.head = ux2)
    (uy2 uy3 : U ⊕ W) (huy2 : BipReachAvoiding H VF y uy2) (huy3 : BipReachAvoiding H VF y uy3)
    (eY : Dart H) (heY_tail : eY.tail = ((M.φ^[i₂]) d₀).tail) (heY_head : eY.head = uy2)
    (hadj_y3 : BipAdj H ((M.φ^[i₃]) d₀).tail uy3)
    (kX kY : ℕ) (hkX_pos : 0 < kX) (hXY : kX < kY)
    (hkX_eq : (M.σ^[kX]) ((M.φ^[i₂]) d₀) = eX)
    (hkY_eq : (M.σ^[kY]) ((M.φ^[i₂]) d₀) = eY)
    (hkY_min : ∀ i, 0 < i → i < kY → (M.σ^[i]) ((M.φ^[i₂]) d₀) ≠ eY) :
    False := by
  classical
  have hface_iter : ∀ k, M.faceOf ((M.φ^[k]) d₀) = F := fun k ↦ by
    induction k with
    | zero => exact hd₀_face
    | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  let d1 : Dart H := (M.φ^[i₁]) d₀
  let d2 : Dart H := (M.φ^[i₂]) d₀
  let d3 : Dart H := (M.φ^[i₃]) d₀
  have htail_inj : ∀ a b, a < 2 * n → b < 2 * n →
      ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb hteq
    have hdeq : (M.φ^[a]) d₀ = (M.φ^[b]) d₀ :=
      SphereBipMap.face_simple_tail M h2 _ _ ((hface_iter a).trans (hface_iter b).symm) hteq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.φ^[b - a]) d₀ = d₀ := by
        apply (M.φ ^ a).injective
        change (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hdeq]
      exact hmin (b - a) (by omega) (by omega) h1
    · have h1 : (M.φ^[a - b]) d₀ = d₀ := by
        apply (M.φ ^ b).injective
        change (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, hdeq.symm]
      exact hmin (a - b) (by omega) (by omega) h1
  let d_in : Dart H := (M.φ^[i₂ - 1]) d₀
  have hd_in_φ : M.φ d_in = d2 := by
    dsimp [d_in, d2]
    have h := Function.iterate_succ_apply' M.φ (i₂ - 1) d₀
    rw [show (i₂ - 1).succ = i₂ by omega] at h; exact h.symm
  have hσ_rev : M.σ (Dart.rev d_in) = d2 := hd_in_φ
  have heY_ne_d2 : eY ≠ d2 := by
    intro h; have : uy2 = d2.head := heY_head.symm.trans (congrArg Dart.head h)
    have hhead_VF : d2.head ∈ VF := (hVF_def _).mpr ⟨(i₂ + 1) % (2 * n), Nat.mod_lt _ (by omega), by
      have : ((M.φ^[i₂ + 1]) d₀).tail = d2.head := by rw [Function.iterate_succ_apply', M.tail_φ]
      by_cases hlt : i₂ + 1 < 2 * n
      · rw [Nat.mod_eq_of_lt hlt, this]
      · have heq : i₂ + 1 = 2 * n := by omega
        rw [heq, Nat.mod_self, ← this, heq, hper]; rfl⟩
    exact huy2.end_notMem (this ▸ hhead_VF)
  obtain ⟨eX1, heX1_tail, heX1_head⟩ := hadj_x1.toDart
  have hreachX : BipReachAvoiding H VF ux1 ux2 := hux1.symm.trans hux2
  obtain ⟨xR0, hxR0_bdry, hxR0_supp⟩ := bipReachAvoiding_to_bdryVec hreachX
  let Z : SphereMap.Edge H → ZMod 2 :=
    xR0 + Pi.single eX1.edge 1 + Pi.single eX.edge 1 + faceSegVec M d1 (i₂ - i₁)
  have hk_eq : (M.φ^[i₂ - i₁]) d1 = d2 := by
    dsimp [d1, d2]; rw [← Function.iterate_add_apply, show i₂ - i₁ + i₁ = i₂ by omega]
  have hnodup_seg : (faceSegList M d1 (i₂ - i₁)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    simp only [faceSegList, List.length_map, List.length_range] at ha hb
    simp only [faceSegList, List.getElem_map, List.getElem_range] at hab
    have h1 : ((M.φ^[a.val + i₁]) d₀).tail = ((M.φ^[b.val + i₁]) d₀).tail := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply]; exact congrArg Dart.tail hab
    have := htail_inj _ _ (by omega) (by omega) h1
    exact Fin.ext (by omega)
  have hZ_cyc : Z ∈ CycleSpace H := by
    change bdryMap H Z = 0
    simp only [Z, map_add, hxR0_bdry, bdryMap_single, bdryMap_faceSegVec M h2 d1 d2 (i₂ - i₁) hk_eq hnodup_seg]
    have hth1 : (Pi.single (Sum.inl eX1.edge.1.1) (1 : ZMod 2) : U ⊕ W → ZMod 2) +
        Pi.single (Sum.inr eX1.edge.1.2) 1 = Pi.single d1.tail 1 + Pi.single ux1 1 := by
      rw [← heX1_tail, ← heX1_head]
      rcases eX1 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail, Dart.head, Dart.edge, add_comm]
    have hth2 : (Pi.single (Sum.inl eX.edge.1.1) (1 : ZMod 2) : U ⊕ W → ZMod 2) +
        Pi.single (Sum.inr eX.edge.1.2) 1 = Pi.single d2.tail 1 + Pi.single ux2 1 := by
      rw [← heX_tail, ← heX_head]
      rcases eX with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail, Dart.head, Dart.edge, add_comm]
    rw [hth1, hth2]
    ext v; simp only [Pi.add_apply, Pi.zero_apply]
    exact (by decide : ∀ a b c d : ZMod 2, ((a + b) + (c + a) + (d + b)) + (c + d) = 0) _ _ _ _
  have hseg_tail : ∀ a ∈ faceSegList M d1 (i₂ - i₁), ∃ m, i₁ ≤ m ∧ m < i₂ ∧ a = (M.φ^[m]) d₀ := by
    intro a ha
    rcases (mem_faceSegList_iff M d1 (i₂ - i₁) a).mp ha with ⟨m, hm, rfl⟩
    exact ⟨m + i₁, by omega, by omega, by rw [Function.iterate_add_apply]⟩
  have hseg_not_edge : ∀ (a : Dart H), a.tail ∉ VF → ¬ ∃ d ∈ faceSegList M d1 (i₂ - i₁), d.edge = a.edge := by
    intro a ha ⟨d, hd, heq⟩
    rcases hseg_tail d hd with ⟨m, _, hm, hd_eq⟩
    have hor : d = a ∨ d = Dart.rev a := by
      have h1 : d.1.1 = a.1.1 := congrArg Subtype.val heq
      rcases Bool.eq_false_or_eq_true d.1.2 with hdb | hdb <;>
      rcases Bool.eq_false_or_eq_true a.1.2 with hab | hab
      · left; exact Subtype.ext (Prod.ext h1 (hdb.trans hab.symm))
      · right; exact Subtype.ext (Prod.ext h1 (by simp [Dart.rev, hdb, hab]))
      · right; exact Subtype.ext (Prod.ext h1 (by simp [Dart.rev, hdb, hab]))
      · left; exact Subtype.ext (Prod.ext h1 (hdb.trans hab.symm))
    rcases hor with rfl | hrev
    · exact ha ((hVF_def _).mpr ⟨m, by omega, congrArg Dart.tail hd_eq⟩)
    · have : a.tail = ((M.φ^[m + 1]) d₀).tail := by
        rw [Function.iterate_succ_apply', M.tail_φ, ← hd_eq, hrev, Dart.head_rev]
      exact ha ((hVF_def _).mpr ⟨m + 1, by omega, this⟩)
  -- Face 2-coloring c' with faceBdryMap M c' = Z and c' F = 0
  haveI : Nonempty M.F := ⟨F⟩
  have hZ_range : Z ∈ LinearMap.range (faceBdryMap M) := by
    rw [range_faceBdryMap_eq_cycleSpace M h2.1]; exact hZ_cyc
  rcases hZ_range with ⟨c, hc⟩
  let c' : M.F → ZMod 2 := fun f ↦ c f + c F
  have hc'_F : c' F = 0 := by simp [c', zmod2_add_self]
  have hflip : ∀ d : Dart H, c' (M.faceOf (Dart.rev d)) = c' (M.faceOf d) + Z d.edge := by
    intro d
    have h1 : faceBdryMap M c d.edge = c (M.faceOf d) + c (M.faceOf (Dart.rev d)) := by
      have hfb : faceBdryMap M c d.edge =
          c (M.faceOf ⟨(d.edge.1, false), d.edge.2⟩) + c (M.faceOf ⟨(d.edge.1, true), d.edge.2⟩) := rfl
      rw [hfb]
      rcases d with ⟨⟨⟨u, w⟩, b⟩, hadj⟩
      cases b
      · rfl
      · exact add_comm _ _
    rw [hc] at h1
    dsimp only [c']
    exact (by decide : ∀ a b e k : ZMod 2, e = a + b → b + k = (a + k) + e) _ _ _ _ h1
  have hσ_flip : ∀ d : Dart H, c' (M.faceOf (M.σ d)) = c' (M.faceOf d) + Z d.edge := by
    intro d
    have hface_σ : M.faceOf (M.σ d) = M.faceOf (Dart.rev d) := by
      have := M.faceOf_φ (Dart.rev d)
      have hrev : Dart.rev (Dart.rev d) = d := by rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> rfl
      change M.faceOf (M.σ (Dart.rev (Dart.rev d))) = M.faceOf (Dart.rev d) at this
      rwa [hrev] at this
    rw [hface_σ]; exact hflip d
  -- Values of Z at d2, eY, eX, d3, and Y:
  have hZ_d2 : Z d2.edge = 0 := by
    have hxR0 : xR0 d2.edge = 0 := hxR0_supp d2 (fun h ↦ h.end_notMem ((hVF_def _).mpr ⟨i₂, by omega, rfl⟩))
    have hne1 : d2.edge ≠ eX1.edge := fun h ↦ by
      have h1 : d2.tail = eX1.tail ∨ d2.tail = eX1.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1)
      rcases h1 with h1 | h1
      · exact absurd (htail_inj i₂ i₁ (by omega) (by omega) (h1.trans heX1_tail)) (by omega)
      · exact hux1.end_notMem (heX1_head ▸ h1 ▸ (hVF_def _).mpr ⟨i₂, by omega, rfl⟩)
    have hne2 : d2.edge ≠ eX.edge := fun h ↦ by
      have h1 : d2.head = eX.head ∨ d2.head = eX.tail :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inl p.2) (fun p ↦ Or.inr p.2)
      rcases h1 with h1 | h1
      · exact hux2.end_notMem (heX_head ▸ h1 ▸ (hVF_def _).mpr ⟨(i₂ + 1) % (2 * n), Nat.mod_lt _ (by omega), by
          have hstep : ((M.φ^[i₂ + 1]) d₀).tail = d2.head := by rw [Function.iterate_succ_apply', M.tail_φ]
          by_cases hlt : i₂ + 1 < 2 * n
          · rw [Nat.mod_eq_of_lt hlt, hstep]
          · have heq : i₂ + 1 = 2 * n := by omega
            rw [show (i₂ + 1) % (2 * n) = 0 by rw [heq, Nat.mod_self], ← hstep, heq, hper]; rfl⟩)
      · have hne_ht : d2.head ≠ d2.tail := by
          generalize d2 = dd; rcases dd with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail, Dart.head]
        exact hne_ht (h1.trans heX_tail)
    have hseg0 : faceSegVec M d1 (i₂ - i₁) d2.edge = 0 := by
      simp only [faceSegVec, ite_eq_right_iff]
      rintro ⟨d, hd, heq⟩
      rcases hseg_tail d hd with ⟨m, _, hm, hd_eq0⟩
      have h1 : d.tail = d2.tail ∨ d.head = d2.tail :=
        (dart_edge_eq_tail_or_head heq).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.2)
      rcases h1 with h1 | h1
      · exact absurd (htail_inj m i₂ (by omega) (by omega) ((congrArg Dart.tail hd_eq0).symm.trans h1)) (by omega)
      · have : ((M.φ^[m + 1]) d₀).tail = d2.tail := by rw [Function.iterate_succ_apply', M.tail_φ, ← hd_eq0]; exact h1
        have hm1 : m + 1 = i₂ := htail_inj (m + 1) i₂ (by omega) (by omega) this
        have hd_eq : d = d_in := hd_eq0.trans (by dsimp [d_in]; congr 1; omega)
        rw [hd_eq] at heq
        have ht2 : d_in.tail = d2.head := by
          have ht : d_in.head = d2.tail := by rw [← hd_in_φ, M.tail_φ]
          rcases dart_edge_eq_tail_or_head heq with ⟨h1', h2'⟩ | ⟨h1', _⟩
          · exfalso
            have hne_ht : d2.head ≠ d2.tail := by
              generalize d2 = dd; rcases dd with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail, Dart.head]
            exact hne_ht (h2'.symm.trans ht)
          · exact h1'
        have : ((M.φ^[i₂ - 1]) d₀).tail = ((M.φ^[i₂ + 1]) d₀).tail := by
          change d_in.tail = _; rw [ht2, Function.iterate_succ_apply', M.tail_φ]
        by_cases hlt : i₂ + 1 < 2 * n
        · exact absurd (htail_inj (i₂ - 1) (i₂ + 1) (by omega) hlt this) (by omega)
        · have heq' : i₂ + 1 = 2 * n := by omega
          rw [heq', hper] at this
          exact absurd (htail_inj (i₂ - 1) 0 (by omega) (by omega) this) (by omega)
    simp [Z, hxR0, hne1, hne2, hseg0]
  have hZ_eX : Z eX.edge = 1 := by
    have hxR0 : xR0 eX.edge = 0 := hxR0_supp eX (fun h ↦ h.end_notMem ((hVF_def _).mpr ⟨i₂, by omega, heX_tail⟩))
    have hne1 : eX.edge ≠ eX1.edge := fun h ↦ by
      have h1 : eX.tail = eX1.tail ∨ eX.tail = eX1.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1)
      rcases h1 with h1 | h1
      · exact absurd (htail_inj i₂ i₁ (by omega) (by omega) (heX_tail.symm.trans (h1.trans heX1_tail))) (by omega)
      · exact hux1.end_notMem (heX1_head ▸ h1 ▸ heX_tail ▸ (hVF_def _).mpr ⟨i₂, by omega, rfl⟩)
    have hseg0 : faceSegVec M d1 (i₂ - i₁) eX.edge = 0 := by
      simp only [faceSegVec, ite_eq_right_iff]
      intro hex; exfalso; exact hseg_not_edge (Dart.rev eX) (by rw [Dart.tail_rev, heX_head]; exact hux2.end_notMem) hex
    simp [Z, hxR0, hne1, hseg0]
  have hZ_eY : Z eY.edge = 0 := by
    have hxR0 : xR0 eY.edge = 0 := hxR0_supp eY (fun h ↦ h.end_notMem ((hVF_def _).mpr ⟨i₂, by omega, heY_tail⟩))
    have hne1 : eY.edge ≠ eX1.edge := fun h ↦ by
      have h1 : eY.head = eX1.tail ∨ eY.head = eX1.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inr p.2) (fun p ↦ Or.inl p.2)
      rcases h1 with h1 | h1
      · exact huy2.end_notMem (heY_head ▸ h1 ▸ heX1_tail ▸ (hVF_def _).mpr ⟨i₁, by omega, rfl⟩)
      · exact hxy (hux1.trans ((heX1_head.symm.trans (h1.symm.trans heY_head)) ▸ huy2.symm))
    have hne2 : eY.edge ≠ eX.edge := fun h ↦ by
      have h1 : eY.head = eX.tail ∨ eY.head = eX.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inr p.2) (fun p ↦ Or.inl p.2)
      rcases h1 with h1 | h1
      · exact huy2.end_notMem (heY_head ▸ h1 ▸ heX_tail ▸ (hVF_def _).mpr ⟨i₂, by omega, rfl⟩)
      · exact hxy (hux2.trans ((heX_head.symm.trans (h1.symm.trans heY_head)) ▸ huy2.symm))
    have hseg0 : faceSegVec M d1 (i₂ - i₁) eY.edge = 0 := by
      simp only [faceSegVec, ite_eq_right_iff]
      intro hex; exfalso; exact hseg_not_edge (Dart.rev eY) (by rw [Dart.tail_rev, heY_head]; exact huy2.end_notMem) hex
    simp [Z, hxR0, hne1, hne2, hseg0]
  have hZ_at_d2 : ∀ d : Dart H, d.tail = d2.tail → Z d.edge = 1 → d = eX ∨ d = Dart.rev d_in := by
    intro d hdt hZ1
    have hxR0 : xR0 d.edge = 0 := hxR0_supp d (fun h ↦ h.end_notMem ((hVF_def _).mpr ⟨i₂, by omega, hdt⟩))
    have hne1 : d.edge ≠ eX1.edge := fun h ↦ by
      have h1 : d.tail = eX1.tail ∨ d.tail = eX1.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1)
      rcases h1 with h1 | h1
      · exact absurd (htail_inj i₂ i₁ (by omega) (by omega) (hdt.symm.trans (h1.trans heX1_tail))) (by omega)
      · exact hux1.end_notMem (heX1_head ▸ h1 ▸ hdt ▸ (hVF_def _).mpr ⟨i₂, by omega, rfl⟩)
    by_cases heqX : d.edge = eX.edge
    · left
      have h1 : d = eX ∨ d = Dart.rev eX := by
        have hpair : d.1.1 = eX.1.1 := congrArg Subtype.val heqX
        rcases Bool.eq_false_or_eq_true d.1.2 with hdb | hdb <;>
        rcases Bool.eq_false_or_eq_true eX.1.2 with hab | hab
        · left; exact Subtype.ext (Prod.ext hpair (hdb.trans hab.symm))
        · right; exact Subtype.ext (Prod.ext hpair (by simp [Dart.rev, hdb, hab]))
        · right; exact Subtype.ext (Prod.ext hpair (by simp [Dart.rev, hdb, hab]))
        · left; exact Subtype.ext (Prod.ext hpair (hdb.trans hab.symm))
      rcases h1 with rfl | rfl
      · rfl
      · exfalso; exact hux2.end_notMem (heX_head ▸ (Dart.tail_rev eX).symm ▸ hdt ▸ (hVF_def _).mpr ⟨i₂, by omega, rfl⟩)
    · right
      have hseg1 : faceSegVec M d1 (i₂ - i₁) d.edge = 1 := by
        simp [Z, hxR0, hne1, Ne.symm hne1, heqX, Ne.symm heqX] at hZ1; exact hZ1
      have hex : ∃ a ∈ faceSegList M d1 (i₂ - i₁), a.edge = d.edge := by
        by_contra hnot; simp [faceSegVec, hnot] at hseg1; exact (by decide : (0 : ZMod 2) ≠ 1) hseg1
      rcases hex with ⟨a, ha, heqa⟩
      rcases hseg_tail a ha with ⟨m, _, hm, ha_eq⟩
      have h1 : a = d ∨ a = Dart.rev d := by
        have hpair : a.1.1 = d.1.1 := congrArg Subtype.val heqa
        rcases Bool.eq_false_or_eq_true a.1.2 with hdb | hdb <;>
        rcases Bool.eq_false_or_eq_true d.1.2 with hab | hab
        · left; exact Subtype.ext (Prod.ext hpair (hdb.trans hab.symm))
        · right; exact Subtype.ext (Prod.ext hpair (by simp [Dart.rev, hdb, hab]))
        · right; exact Subtype.ext (Prod.ext hpair (by simp [Dart.rev, hdb, hab]))
        · left; exact Subtype.ext (Prod.ext hpair (hdb.trans hab.symm))
      rcases h1 with h1 | h1
      · exfalso; exact absurd (htail_inj m i₂ (by omega) (by omega) ((congrArg Dart.tail ha_eq).symm.trans ((congrArg Dart.tail h1).trans hdt))) (by omega)
      · have hmt : ((M.φ^[m + 1]) d₀).tail = d2.tail := by
          rw [Function.iterate_succ_apply', M.tail_φ, ← ha_eq, h1, Dart.head_rev, hdt]
        have hm1 : m + 1 = i₂ := htail_inj (m + 1) i₂ (by omega) (by omega) hmt
        have hd_in_eq' : (M.φ^[m]) d₀ = d_in := by dsimp [d_in]; congr 1; omega
        have ha_in : a = d_in := ha_eq.trans hd_in_eq'
        rw [ha_in] at h1
        have := congrArg Dart.rev h1
        simpa [Dart.rev_rev] using this.symm
  have hno_hit : ∀ i, 0 < i → i < kY → (M.σ^[i]) d2 ≠ d2 ∧ (M.σ^[i]) d2 ≠ Dart.rev d_in := by
    intro i hi0 hilt
    refine ⟨?_, ?_⟩
    · intro h
      have : (M.σ^[kY - i]) d2 = eY := by
        have hsum : (M.σ^[kY - i]) ((M.σ^[i]) d2) = (M.σ^[kY]) d2 := by
          rw [← Function.iterate_add_apply, show kY - i + i = kY by omega]
        rw [h, hkY_eq] at hsum; exact hsum
      exact hkY_min (kY - i) (by omega) (by omega) this
    · intro h
      have h1 : (M.σ^[i + 1]) d2 = d2 := by rw [Function.iterate_succ_apply', h, hσ_rev]
      by_cases hlt : i + 1 < kY
      · have : (M.σ^[kY - (i + 1)]) d2 = eY := by
          have hsum : (M.σ^[kY - (i + 1)]) ((M.σ^[i + 1]) d2) = (M.σ^[kY]) d2 := by
            rw [← Function.iterate_add_apply, show kY - (i + 1) + (i + 1) = kY by omega]
          rw [h1, hkY_eq] at hsum; exact hsum
        exact hkY_min (kY - (i + 1)) (by omega) (by omega) this
      · have : i + 1 = kY := by omega
        exact heY_ne_d2 (hkY_eq.symm.trans (this ▸ h1))
  -- Walk around d2.tail from d2 to eX (c' = 0) and then to eY (c' = 1)!
  have hwalk1 : ∀ i ≤ kX, c' (M.faceOf ((M.σ^[i]) d2)) = 0 := by
    intro i; induction i with
    | zero => intro _; change c' (M.faceOf d2) = 0; rw [hface_iter i₂, hc'_F]
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', hσ_flip, ih (by omega)]
      have hZ0 : Z ((M.σ^[i]) d2).edge = 0 := by
        by_cases hi0 : i = 0
        · subst hi0; exact hZ_d2
        · by_contra hne
          have hZ1 : Z ((M.σ^[i]) d2).edge = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hne
          have htail_i : ((M.σ^[i]) d2).tail = d2.tail := by
            have hiter_t : ∀ m, ((M.σ^[m]) d2).tail = d2.tail := fun m ↦ by
              induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', M.tail_σ, ihm]
            exact hiter_t i
          rcases hZ_at_d2 _ htail_i hZ1 with heq | heq
          · have h1 : (M.σ^[kX - i]) d2 = d2 := by
              apply (M.σ ^ i).injective
              change (M.σ^[i]) ((M.σ^[kX - i]) d2) = (M.σ^[i]) d2
              rw [← Function.iterate_add_apply, show i + (kX - i) = kX by omega, hkX_eq, heq]
            exact (hno_hit (kX - i) (by omega) (by omega)).1 h1
          · exact (hno_hit i (by omega) (by omega)).2 heq
      rw [hZ0, add_zero]
  have hwalk2 : ∀ i, kX < i → i ≤ kY → c' (M.faceOf ((M.σ^[i]) d2)) = 1 := by
    intro i; induction i with
    | zero => intro hlt _; omega
    | succ i ih =>
      intro hgt hle
      rw [Function.iterate_succ_apply', hσ_flip]
      by_cases heq_k : i = kX
      · rw [heq_k, hwalk1 kX le_rfl, hkX_eq, hZ_eX, zero_add]
      · rw [ih (by omega) (by omega)]
        have hZ0 : Z ((M.σ^[i]) d2).edge = 0 := by
          by_contra hne
          have hZ1 : Z ((M.σ^[i]) d2).edge = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hne
          have htail_i : ((M.σ^[i]) d2).tail = d2.tail := by
            have hiter_t : ∀ m, ((M.σ^[m]) d2).tail = d2.tail := fun m ↦ by
              induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', M.tail_σ, ihm]
            exact hiter_t i
          rcases hZ_at_d2 _ htail_i hZ1 with heq | heq
          · have h1 : (M.σ^[i - kX]) d2 = d2 := by
              apply (M.σ ^ kX).injective
              change (M.σ^[kX]) ((M.σ^[i - kX]) d2) = (M.σ^[kX]) d2
              rw [← Function.iterate_add_apply, show kX + (i - kX) = i by omega, heq, hkX_eq]
            exact (hno_hit (i - kX) (by omega) (by omega)).1 h1
          · exact (hno_hit i (by omega) (by omega)).2 heq
        rw [hZ0, add_zero]
  have hc'_eY : c' (M.faceOf eY) = 1 := by rw [← hkY_eq]; exact hwalk2 kY hXY le_rfl
  have hc'_rev_eY : c' (M.faceOf (Dart.rev eY)) = 1 := by rw [hflip, hc'_eY, hZ_eY, add_zero]
  -- Z = 0 on all darts with tail in Y or at d3.tail
  have hZ_Y : ∀ v, BipReachAvoiding H VF uy2 v → ∀ d : Dart H, d.tail = v → Z d.edge = 0 := by
    intro v hv d hdt
    have hv_notX : ¬ BipReachAvoiding H VF ux1 v := fun h ↦
      hxy (hux1.trans (h.trans (hv.symm.trans huy2.symm)))
    have hxR0 : xR0 d.edge = 0 := hxR0_supp d (hdt ▸ hv_notX)
    have hne1 : d.edge ≠ eX1.edge := fun h ↦ by
      have h1 : d.tail = eX1.tail ∨ d.tail = eX1.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1)
      rcases h1 with h1 | h1
      · exact hv.end_notMem (hdt ▸ h1 ▸ heX1_tail ▸ (hVF_def _).mpr ⟨i₁, by omega, rfl⟩)
      · exact hv_notX (by rw [← hdt, h1, heX1_head]; exact .refl hux1.end_notMem)
    have hne2 : d.edge ≠ eX.edge := fun h ↦ by
      have h1 : d.tail = eX.tail ∨ d.tail = eX.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1)
      rcases h1 with h1 | h1
      · exact hv.end_notMem (hdt ▸ h1 ▸ heX_tail ▸ (hVF_def _).mpr ⟨i₂, by omega, rfl⟩)
      · exact hv_notX (by rw [← hdt, h1, heX_head]; exact hreachX)
    have hseg0 : faceSegVec M d1 (i₂ - i₁) d.edge = 0 := by
      simp only [faceSegVec, ite_eq_right_iff]
      intro hex; exfalso; exact hseg_not_edge d (hdt ▸ hv.end_notMem) hex
    simp [Z, hxR0, hne1, hne2, hseg0]
  have hZ_d3 : ∀ d : Dart H, d.tail = d3.tail → Z d.edge = 0 := by
    intro d hdt
    have hxR0 : xR0 d.edge = 0 := hxR0_supp d (fun h ↦ h.end_notMem ((hVF_def _).mpr ⟨i₃, by omega, hdt⟩))
    have hne1 : d.edge ≠ eX1.edge := fun h ↦ by
      have h1 : d.tail = eX1.tail ∨ d.tail = eX1.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1)
      rcases h1 with h1 | h1
      · exact absurd (htail_inj i₃ i₁ (by omega) (by omega) (hdt.symm.trans (h1.trans heX1_tail))) (by omega)
      · exact hux1.end_notMem (heX1_head ▸ h1 ▸ hdt ▸ (hVF_def _).mpr ⟨i₃, by omega, rfl⟩)
    have hne2 : d.edge ≠ eX.edge := fun h ↦ by
      have h1 : d.tail = eX.tail ∨ d.tail = eX.head :=
        (dart_edge_eq_tail_or_head h).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1)
      rcases h1 with h1 | h1
      · exact absurd (htail_inj i₃ i₂ (by omega) (by omega) (hdt.symm.trans (h1.trans heX_tail))) (by omega)
      · exact hux2.end_notMem (heX_head ▸ h1 ▸ hdt ▸ (hVF_def _).mpr ⟨i₃, by omega, rfl⟩)
    have hseg0 : faceSegVec M d1 (i₂ - i₁) d.edge = 0 := by
      simp only [faceSegVec, ite_eq_right_iff]
      rintro ⟨a, ha, heqa⟩
      rcases hseg_tail a ha with ⟨m, _, hm, ha_eq⟩
      have h1 : a.tail = d.tail ∨ a.head = d.tail :=
        (dart_edge_eq_tail_or_head heqa).elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.2)
      rcases h1 with h1 | h1
      · exact absurd (htail_inj m i₃ (by omega) (by omega) ((congrArg Dart.tail ha_eq).symm.trans (h1.trans hdt))) (by omega)
      · have : ((M.φ^[m + 1]) d₀).tail = d3.tail := by rw [Function.iterate_succ_apply', M.tail_φ, ← ha_eq, h1, hdt]
        exact absurd (htail_inj (m + 1) i₃ (by omega) (by omega) this) (by omega)
    simp [Z, hxR0, hne1, hne2, hseg0]
  have hprop_v : ∀ (v : U ⊕ W), (∀ d : Dart H, d.tail = v → Z d.edge = 0) →
      ∀ d₁ d₂ : Dart H, d₁.tail = v → d₂.tail = v → c' (M.faceOf d₁) = c' (M.faceOf d₂) := by
    intro v hZv d₁ d₂ ht1 ht2
    rcases M.σ_trans d₁ d₂ (ht1.trans ht2.symm) with ⟨m, rfl⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', hσ_flip]
      have ht : ((M.σ^[m]) d₁).tail = v := by
        have hiter_t : ∀ k, ((M.σ^[k]) d₁).tail = d₁.tail := fun k ↦ by
          induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply', M.tail_σ, ihk]
        exact (hiter_t m).trans ht1
      rw [hZv _ ht, add_zero]; exact ih ht
  have hprop_reach : ∀ v, BipReachAvoiding H VF uy2 v →
      ∀ d : Dart H, d.tail = v → c' (M.faceOf d) = 1 := by
    intro v hr
    induction hr with
    | refl _ =>
      intro d hd
      rw [← hprop_v uy2 (hZ_Y uy2 (.refl huy2.end_notMem)) (Dart.rev eY) d (by rw [Dart.tail_rev, heY_head]) hd]
      exact hc'_rev_eY
    | @stepU u w hprev hadj hw ih =>
      intro d hd
      let du : Dart H := ⟨((u, w), false), hadj⟩
      have h1 : c' (M.faceOf du) = 1 := ih du rfl
      have h2 : c' (M.faceOf (Dart.rev du)) = 1 := by rw [hflip, h1, hZ_Y _ hprev du rfl, add_zero]
      rw [← hprop_v (Sum.inr w) (hZ_Y _ (.stepU hprev hadj hw)) (Dart.rev du) d rfl hd, h2]
    | @stepW u w hprev hadj hu ih =>
      intro d hd
      let dw : Dart H := ⟨((u, w), true), hadj⟩
      have h1 : c' (M.faceOf dw) = 1 := ih dw rfl
      have h2 : c' (M.faceOf (Dart.rev dw)) = 1 := by rw [hflip, h1, hZ_Y _ hprev dw rfl, add_zero]
      rw [← hprop_v (Sum.inl u) (hZ_Y _ (.stepW hprev hadj hu)) (Dart.rev dw) d rfl hd, h2]
  obtain ⟨d_last, hd_last_tail, hd_last_head⟩ := hadj_y3.symm.toDart
  have hc'_last : c' (M.faceOf d_last) = 1 := hprop_reach uy3 (huy2.symm.trans huy3) d_last hd_last_tail
  have hc'_rev_last : c' (M.faceOf (Dart.rev d_last)) = 1 := by
    rw [hflip, hc'_last, hZ_Y uy3 (huy2.symm.trans huy3) d_last hd_last_tail, add_zero]
  have hc'_d3 : c' (M.faceOf d3) = 1 := by
    rw [← hprop_v d3.tail hZ_d3 (Dart.rev d_last) d3 (by rw [Dart.tail_rev, hd_last_head]) rfl, hc'_rev_last]
  rw [hface_iter i₃, hc'_F] at hc'_d3
  exact (by decide : (0 : ZMod 2) ≠ 1) hc'_d3

/-- **No shared triple on a facial cycle:**
Two disjoint components X (reachable from x avoiding VF) and Y (reachable from y avoiding VF)
cannot BOTH be adjacent to all three of d1, d2, d3 on face F! -/
lemma no_shared_triple_on_face {H : BipGraph U W} (M : SphereBipMap H)
    (h2 : IsBip2Connected H) [Nonempty (U ⊕ W)]
    (F : M.F) (n : ℕ) (hn : 2 ≤ n) (d₀ : Dart H) (hd₀_face : M.faceOf d₀ = F)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀)
    (VF : Set (U ⊕ W)) (hVF_def : ∀ v, v ∈ VF ↔ ∃ i < 2 * n, v = ((M.φ^[i]) d₀).tail)
    (x y : U ⊕ W) (hxy : ¬ BipReachAvoiding H VF x y)
    (i₁ i₂ i₃ : ℕ) (hi1 : i₁ < i₂) (hi2 : i₂ < i₃) (hi3 : i₃ < 2 * n)
    (ux1 ux2 ux3 : U ⊕ W)
    (hux1 : BipReachAvoiding H VF x ux1) (hux2 : BipReachAvoiding H VF x ux2) (hux3 : BipReachAvoiding H VF x ux3)
    (hadj_x1 : BipAdj H ((M.φ^[i₁]) d₀).tail ux1)
    (hadj_x2 : BipAdj H ((M.φ^[i₂]) d₀).tail ux2)
    (hadj_x3 : BipAdj H ((M.φ^[i₃]) d₀).tail ux3)
    (uy1 uy2 uy3 : U ⊕ W)
    (huy1 : BipReachAvoiding H VF y uy1) (huy2 : BipReachAvoiding H VF y uy2) (huy3 : BipReachAvoiding H VF y uy3)
    (hadj_y1 : BipAdj H ((M.φ^[i₁]) d₀).tail uy1)
    (hadj_y2 : BipAdj H ((M.φ^[i₂]) d₀).tail uy2)
    (hadj_y3 : BipAdj H ((M.φ^[i₃]) d₀).tail uy3) :
    False := by
  classical
  let d2 : Dart H := (M.φ^[i₂]) d₀
  obtain ⟨eX, heX_tail, heX_head⟩ := hadj_x2.toDart
  obtain ⟨eY, heY_tail, heY_head⟩ := hadj_y2.toDart
  have hd2_head_VF : d2.head ∈ VF := (hVF_def _).mpr ⟨(i₂ + 1) % (2 * n), Nat.mod_lt _ (by omega), by
    have : ((M.φ^[i₂ + 1]) d₀).tail = d2.head := by rw [Function.iterate_succ_apply', M.tail_φ]
    by_cases hlt : i₂ + 1 < 2 * n
    · rw [Nat.mod_eq_of_lt hlt, this]
    · have heq : i₂ + 1 = 2 * n := by omega
      rw [show (i₂ + 1) % (2 * n) = 0 by rw [heq, Nat.mod_self], ← this, heq, hper]; rfl⟩
  have heX_ne_d2 : eX ≠ d2 := fun h ↦ hux2.end_notMem ((heX_head.symm.trans (congrArg Dart.head h)) ▸ hd2_head_VF)
  have heY_ne_d2 : eY ≠ d2 := fun h ↦ huy2.end_notMem ((heY_head.symm.trans (congrArg Dart.head h)) ▸ hd2_head_VF)
  have heX_ne_eY : eX ≠ eY := fun h ↦ hxy (hux2.trans ((heX_head.symm.trans ((congrArg Dart.head h).trans heY_head)) ▸ huy2.symm))
  have hexX : ∃ k : ℕ, 0 < k ∧ (M.σ^[k]) d2 = eX := by
    rcases M.σ_trans d2 eX heX_tail.symm with ⟨k, hk⟩
    cases k with | zero => exact absurd hk.symm heX_ne_d2 | succ k' => exact ⟨k' + 1, Nat.succ_pos _, hk⟩
  have hexY : ∃ k : ℕ, 0 < k ∧ (M.σ^[k]) d2 = eY := by
    rcases M.σ_trans d2 eY heY_tail.symm with ⟨k, hk⟩
    cases k with | zero => exact absurd hk.symm heY_ne_d2 | succ k' => exact ⟨k' + 1, Nat.succ_pos _, hk⟩
  let kX := Nat.find hexX
  let kY := Nat.find hexY
  have hkX := Nat.find_spec hexX
  have hkY := Nat.find_spec hexY
  have hkX_ne_kY : kX ≠ kY := fun h ↦ heX_ne_eY (by dsimp [kX, kY] at h; rw [← hkX.2, ← hkY.2, h])
  rcases lt_or_gt_of_ne hkX_ne_kY with hXY | hYX
  · exact no_crossing_at_shared_face_vertex M h2 F n hn d₀ hd₀_face hper hmin VF hVF_def
      x y hxy i₁ i₂ i₃ hi1 hi2 hi3 ux1 ux2 hux1 hux2 hadj_x1 eX heX_tail heX_head
      uy2 uy3 huy2 huy3 eY heY_tail heY_head hadj_y3 kX kY hkX.1 hXY hkX.2 hkY.2
      (fun i hi0 hilt h ↦ Nat.find_min hexY hilt ⟨hi0, h⟩)
  · exact no_crossing_at_shared_face_vertex M h2 F n hn d₀ hd₀_face hper hmin VF hVF_def
      y x (fun h ↦ hxy h.symm) i₁ i₂ i₃ hi1 hi2 hi3 uy1 uy2 huy1 huy2 hadj_y1 eY heY_tail heY_head
      ux2 ux3 hux2 hux3 eX heX_tail heX_head hadj_x3 kY kX hkY.1 hYX hkY.2 hkX.2
      (fun i hi0 hilt h ↦ Nat.find_min hexX hilt ⟨hi0, h⟩)


/-- **Connectedness of the complement of a facial cycle in a planar brace:**
If H is a brace (4 ≤ |U|) with a 2-connected SphereBipMap M and F is a facial cycle of M
with vertex set VF, then H - VF is connected! -/
lemma face_complement_connected {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    (h2 : IsBip2Connected H) [Nonempty (U ⊕ W)]
    (F : M.F) (n : ℕ) (hn : 2 ≤ n) (d₀ : Dart H) (hd₀_face : M.faceOf d₀ = F)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀)
    (VF : Set (U ⊕ W)) (hVF_def : ∀ v, v ∈ VF ↔ ∃ i < 2 * n, v = ((M.φ^[i]) d₀).tail)
    (x y : U ⊕ W) (hx : x ∉ VF) (hy : y ∉ VF) :
    BipReachAvoiding H VF x y := by
  classical
  by_contra hxy
  have hstep_reach : ∀ {B : Set (U ⊕ W)} {a b c : U ⊕ W},
      BipReachAvoiding H B a b → BipAdj H b c → c ∉ B → BipReachAvoiding H B a c := by
    intro B a b c hab hbc hc
    cases b with
    | inl u => cases c with
      | inl _ => exact absurd hbc id
      | inr w => exact .stepU hab hbc hc
    | inr w => cases c with
      | inl u => exact .stepW hab hbc hc
      | inr _ => exact absurd hbc id
  -- Helper: any component X of H - VF avoiding y has ≥ 3 attachments on F
  have hcard_ge3 : ∀ (z w₀ : U ⊕ W), z ∉ VF → w₀ ∉ VF → ¬ BipReachAvoiding H VF z w₀ →
      3 ≤ (Finset.univ.filter (fun i : Fin (2 * n) ↦
        ∃ u, BipReachAvoiding H VF z u ∧ BipAdj H ((M.φ^[i.val]) d₀).tail u)).card := by
    intro z w₀ hz hw0 hzw
    let S := Finset.univ.filter (fun i : Fin (2 * n) ↦
      ∃ u, BipReachAvoiding H VF z u ∧ BipAdj H ((M.φ^[i.val]) d₀).tail u)
    by_contra hlt
    have hle2 : S.card ≤ 2 := by dsimp [S] at *; omega
    have hpair : ∃ a b : U ⊕ W, a ∈ VF ∧ b ∈ VF ∧
        ∀ i ∈ S, ((M.φ^[i.val]) d₀).tail = a ∨ ((M.φ^[i.val]) d₀).tail = b := by
      by_cases h0 : S = ∅
      · exact ⟨d₀.tail, d₀.tail, (hVF_def _).mpr ⟨0, by omega, rfl⟩,
          (hVF_def _).mpr ⟨0, by omega, rfl⟩, fun i hi ↦ by simp [h0] at hi⟩
      · obtain ⟨i₁, hi₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        by_cases h1 : S.erase i₁ = ∅
        · refine ⟨((M.φ^[i₁.val]) d₀).tail, ((M.φ^[i₁.val]) d₀).tail,
            (hVF_def _).mpr ⟨i₁.val, i₁.2, rfl⟩, (hVF_def _).mpr ⟨i₁.val, i₁.2, rfl⟩, ?_⟩
          intro i hi
          have heq : i = i₁ := by
            by_contra hne
            have : i ∈ S.erase i₁ := Finset.mem_erase.mpr ⟨hne, hi⟩
            simp [h1] at this
          left; rw [heq]
        · obtain ⟨i₂, hi₂⟩ := Finset.nonempty_iff_ne_empty.mpr h1
          have hi₂_ne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
          have hi₂_S : i₂ ∈ S := (Finset.mem_erase.mp hi₂).2
          refine ⟨((M.φ^[i₁.val]) d₀).tail, ((M.φ^[i₂.val]) d₀).tail,
            (hVF_def _).mpr ⟨i₁.val, i₁.2, rfl⟩, (hVF_def _).mpr ⟨i₂.val, i₂.2, rfl⟩, ?_⟩
          intro i hi
          by_cases he1 : i = i₁
          · left; rw [he1]
          · by_cases he2 : i = i₂
            · right; rw [he2]
            · exfalso
              have hsub : ({i₁, i₂, i} : Finset (Fin (2 * n))) ⊆ S := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl <;> assumption
              have h3 : 3 ≤ ({i₁, i₂, i} : Finset (Fin (2 * n))).card := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [Ne.symm he2]
                · simp [hi₂_ne.symm, Ne.symm he1]
              have := Finset.card_le_card hsub; omega
    obtain ⟨a, b, haVF, hbVF, hcov⟩ := hpair
    have hz_ab : z ∉ ({a, b} : Set (U ⊕ W)) := fun h ↦ by
      rcases h with rfl | rfl
      · exact hz haVF
      · exact hz hbVF
    have hw0_ab : w₀ ∉ ({a, b} : Set (U ⊕ W)) := fun h ↦ by
      rcases h with rfl | rfl
      · exact hw0 haVF
      · exact hw0 hbVF
    have hpath := isBrace_no_two_cut hbr h4 a b z w₀ hz_ab hw0_ab
    -- Walk along hpath: it stays inside {v | BipReachAvoiding H VF z v}, contradicting hzw!
    have hstay : ∀ v, BipReachAvoiding H {a, b} z v → BipReachAvoiding H VF z v := by
      intro v hv
      induction hv with
      | refl _ => exact .refl hz
      | @stepU u w hprev hadj hw_ab ih =>
        by_cases hwVF : Sum.inr w ∈ VF
        · exfalso
          obtain ⟨i, hi_lt, hi_eq⟩ := (hVF_def _).mp hwVF
          have hiS : ⟨i, hi_lt⟩ ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Sum.inl u, ih, hi_eq ▸ hadj⟩
          rcases hcov ⟨i, hi_lt⟩ hiS with h | h
          · exact hw_ab (Or.inl (hi_eq.trans h))
          · exact hw_ab (Or.inr (hi_eq.trans h))
        · exact .stepU ih hadj hwVF
      | @stepW u w hprev hadj hu_ab ih =>
        by_cases huVF : Sum.inl u ∈ VF
        · exfalso
          obtain ⟨i, hi_lt, hi_eq⟩ := (hVF_def _).mp huVF
          have hiS : ⟨i, hi_lt⟩ ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Sum.inr w, ih, hi_eq ▸ hadj⟩
          rcases hcov ⟨i, hi_lt⟩ hiS with h | h
          · exact hu_ab (Or.inl (hi_eq.trans h))
          · exact hu_ab (Or.inr (hi_eq.trans h))
        · exact .stepW ih hadj huVF
    exact hzw (hstay w₀ hpath)
  let SX := Finset.univ.filter (fun i : Fin (2 * n) ↦
    ∃ u, BipReachAvoiding H VF x u ∧ BipAdj H ((M.φ^[i.val]) d₀).tail u)
  let SY := Finset.univ.filter (fun i : Fin (2 * n) ↦
    ∃ u, BipReachAvoiding H VF y u ∧ BipAdj H ((M.φ^[i.val]) d₀).tail u)
  have hSX3 : 3 ≤ SX.card := hcard_ge3 x y hx hy hxy
  have hSY3 : 3 ≤ SY.card := hcard_ge3 y x hy hx (fun h ↦ hxy h.symm)
  -- SY  SX must be nonempty, otherwise SY ⊆ SX gives 3 shared attachments on F!
  have hSY_diff : (SY \ SX).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    -- Pick 3 distinct elements of SY (all also in SX) and sort them
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < SY.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
      have := Finset.card_erase_of_mem ha; omega : 0 < (SY.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbS : b ∈ SY := (Finset.mem_erase.mp hb).2
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
      have h1 := Finset.card_erase_of_mem ha
      have h2 := Finset.card_erase_of_mem hb; omega : 0 < ((SY.erase a).erase b).card)
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcS : c ∈ SY := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    -- Helper: given any three ordered indices in SY (hence in SX), apply no_shared_triple_on_face
    have hcontra : ∀ p q r : Fin (2 * n), p ∈ SY → q ∈ SY → r ∈ SY →
        p.val < q.val → q.val < r.val → False := by
      intro p q r hp hq hr hpq hqr
      obtain ⟨ux1, hux1, hadj_x1⟩ := (Finset.mem_filter.mp (hemp hp)).2
      obtain ⟨ux2, hux2, hadj_x2⟩ := (Finset.mem_filter.mp (hemp hq)).2
      obtain ⟨ux3, hux3, hadj_x3⟩ := (Finset.mem_filter.mp (hemp hr)).2
      obtain ⟨uy1, huy1, hadj_y1⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨uy2, huy2, hadj_y2⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨uy3, huy3, hadj_y3⟩ := (Finset.mem_filter.mp hr).2
      exact no_shared_triple_on_face M h2 F n hn d₀ hd₀_face hper hmin VF hVF_def
        x y hxy p.val q.val r.val hpq hqr r.2
        ux1 ux2 ux3 hux1 hux2 hux3 hadj_x1 hadj_x2 hadj_x3
        uy1 uy2 uy3 huy1 huy2 huy3 hadj_y1 hadj_y2 hadj_y3
    have hab' : a.val ≠ b.val := fun h ↦ hba (Fin.ext h.symm)
    have hbc' : b.val ≠ c.val := fun h ↦ hcb (Fin.ext h.symm)
    have hac' : a.val ≠ c.val := fun h ↦ hca (Fin.ext h.symm)
    rcases lt_or_gt_of_ne hab' with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc' with h2' | h2' <;>
    rcases lt_or_gt_of_ne hac' with h3' | h3'
    · exact hcontra a b c ha hbS hcS h1 h2'
    · omega
    · exact hcontra a c b ha hcS hbS h3' h2'
    · exact hcontra c a b hcS ha hbS h3' h1
    · exact hcontra b a c hbS ha hcS h1 h3'
    · exact hcontra b c a hbS hcS ha h2' h3'
    · omega
    · exact hcontra c b a hcS hbS ha h2' h1
  obtain ⟨i₀, hi₀⟩ := hSY_diff
  have hi₀_SY : i₀ ∈ SY := (Finset.mem_sdiff.mp hi₀).1
  have hi₀_notSX : i₀ ∉ SX := (Finset.mem_sdiff.mp hi₀).2
  -- Rotate d₀ to d_rot := (M.φ^[i₀.val]) d₀ so 0 ∈ SY_rot  SX_rot
  let d_rot : Dart H := (M.φ^[i₀.val]) d₀
  have hface_iter_d0 : ∀ m, M.faceOf ((M.φ^[m]) d₀) = F := fun m ↦ by
    induction m with | zero => exact hd₀_face | succ m ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hd_rot_face : M.faceOf d_rot = F := hface_iter_d0 i₀.val
  have hper_rot : (M.φ^[2 * n]) d_rot = d_rot := by
    dsimp [d_rot]; rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have hmin_rot : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d_rot ≠ d_rot := by
    intro i hi0 hilt h
    dsimp [d_rot] at h
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at h
    exact hmin i hi0 hilt ((M.φ ^ i₀.val).injective h)
  have hVF_rot : ∀ v, v ∈ VF ↔ ∃ i < 2 * n, v = ((M.φ^[i]) d_rot).tail := by
    intro v; rw [hVF_def]; constructor
    · rintro ⟨i, hilt, rfl⟩
      by_cases hle : i₀.val ≤ i
      · refine ⟨i - i₀.val, by omega, ?_⟩
        dsimp [d_rot]; rw [← Function.iterate_add_apply, show i - i₀.val + i₀.val = i by omega]
      · refine ⟨2 * n + i - i₀.val, by omega, ?_⟩
        dsimp [d_rot]
        rw [← Function.iterate_add_apply, show 2 * n + i - i₀.val + i₀.val = i + 2 * n by omega,
          Function.iterate_add_apply, hper]
    · rintro ⟨i, hilt, rfl⟩
      by_cases hlt : i + i₀.val < 2 * n
      · refine ⟨i + i₀.val, hlt, congrArg Dart.tail ?_⟩
        dsimp [d_rot]; rw [← Function.iterate_add_apply]
      · refine ⟨i + i₀.val - 2 * n, by have := i₀.2; omega, congrArg Dart.tail ?_⟩
        conv_lhs => dsimp only [d_rot]; rw [← Function.iterate_add_apply,
          show i + i₀.val = (i + i₀.val - 2 * n) + 2 * n by have := i₀.2; omega,
          Function.iterate_add_apply, hper]
  -- Define SX_rot : Finset (Fin (2 * n)) relative to d_rot
  let SX_rot := Finset.univ.filter (fun j : Fin (2 * n) ↦
    ∃ u, BipReachAvoiding H VF x u ∧ BipAdj H ((M.φ^[j.val]) d_rot).tail u)
  have h0_notSX_rot : (⟨0, by omega⟩ : Fin (2 * n)) ∉ SX_rot := by
    intro h; apply hi₀_notSX
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  have hSX_rot_card : SX_rot.card = SX.card := by
    refine Finset.card_bij (fun j _ ↦ ⟨(j.val + i₀.val) % (2 * n), Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨u, hu, hadj⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ?_⟩
      have hmod : (M.φ^[(j.val + i₀.val) % (2 * n)]) d₀ = (M.φ^[j.val]) d_rot := by
        dsimp [d_rot]; rw [← Function.iterate_add_apply]
        by_cases hlt : j.val + i₀.val < 2 * n
        · rw [Nat.mod_eq_of_lt hlt]
        · have h1 : (j.val + i₀.val) % (2 * n) = j.val + i₀.val - 2 * n := by
            have := Nat.mod_eq_sub_mod (by omega : 2 * n ≤ j.val + i₀.val)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : j.val + i₀.val = (j.val + i₀.val - 2 * n) + 2 * n := by omega
          conv_rhs => rw [h2, Function.iterate_add_apply, hper]
      rwa [hmod]
    · intro j₁ _ j₂ _ heq
      have hv : (j₁.val + i₀.val) % (2 * n) = (j₂.val + i₀.val) % (2 * n) := congrArg Fin.val heq
      have hj1 := j₁.2; have hj2 := j₂.2; have hi0 := i₀.2
      have hmod_eval : ∀ a < 2 * n, (a + i₀.val) % (2 * n) = if a + i₀.val < 2 * n then a + i₀.val else a + i₀.val - 2 * n := by
        intro a ha; split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod_eval j₁.val hj1, hmod_eval j₂.val hj2] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    · intro j hj
      let j' : Fin (2 * n) := if hle : i₀.val ≤ j.val then ⟨j.val - i₀.val, by omega⟩
        else ⟨2 * n + j.val - i₀.val, by omega⟩
      have hmod1 : (j'.val + i₀.val) % (2 * n) = j.val := by
        dsimp [j']; split_ifs with hle
        · rw [show j.val - i₀.val + i₀.val = j.val by omega, Nat.mod_eq_of_lt j.2]
        · rw [show 2 * n + j.val - i₀.val + i₀.val = j.val + 2 * n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      refine ⟨j', ?_, Fin.ext hmod1⟩
      obtain ⟨u, hu, hadj⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ?_⟩
      have hmod2 : (M.φ^[j'.val]) d_rot = (M.φ^[j.val]) d₀ := by
        dsimp [d_rot, j']; split_ifs with hle
        · rw [← Function.iterate_add_apply, show j.val - i₀.val + i₀.val = j.val by omega]
        · rw [← Function.iterate_add_apply, show 2 * n + j.val - i₀.val + i₀.val = j.val + 2 * n by omega,
            Function.iterate_add_apply, hper]
      rwa [hmod2]
  have hSX_rot_ne : SX_rot.Nonempty := Finset.card_pos.mp (by omega)
  let j_min : Fin (2 * n) := SX_rot.min' hSX_rot_ne
  let j_max : Fin (2 * n) := SX_rot.max' hSX_rot_ne
  have hj_min_mem : j_min ∈ SX_rot := Finset.min'_mem SX_rot hSX_rot_ne
  have hj_max_mem : j_max ∈ SX_rot := Finset.max'_mem SX_rot hSX_rot_ne
  have hj_min_pos : 0 < j_min.val := by
    by_contra h0; apply h0_notSX_rot
    have : j_min = ⟨0, by omega⟩ := Fin.ext (by change j_min.val = 0; omega)
    rwa [← this]
  have hj_min_lt_max : j_min.val < j_max.val := by
    have hle : j_min.val ≤ j_max.val := Finset.min'_le SX_rot j_max hj_max_mem
    by_contra hge
    have heq : j_min = j_max := Fin.ext (by omega)
    have hsub : SX_rot ⊆ {j_min} := fun t ht ↦ by
      rw [Finset.mem_singleton]
      have h1 : j_min ≤ t := Finset.min'_le SX_rot t ht
      have h2 : t ≤ j_max := Finset.le_max' SX_rot t ht
      exact le_antisymm (heq ▸ h2) h1
    have := Finset.card_le_card hsub
    simp at this; omega
  -- Now rotate to d₁ := (M.φ^[j_max.val]) d_rot, and set k := (2 * n - j_max.val) + j_min.val
  let d₁ : Dart H := (M.φ^[j_max.val]) d_rot
  let k : ℕ := (2 * n - j_max.val) + j_min.val
  let d₂ : Dart H := (M.φ^[k]) d₁
  have hk_pos : 0 < k := by omega
  have hk_lt : k < 2 * n := by omega
  have hd₁_face : M.faceOf d₁ = F := by
    have hiter : ∀ m, M.faceOf ((M.φ^[m]) d_rot) = F := fun m ↦ by
      induction m with | zero => exact hd_rot_face | succ m ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
    exact hiter j_max.val
  have hper₁ : (M.φ^[2 * n]) d₁ = d₁ := by
    dsimp [d₁]; rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper_rot]
  have hmin₁ : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₁ ≠ d₁ := by
    intro i hi0 hilt h
    dsimp [d₁] at h
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at h
    exact hmin_rot i hi0 hilt ((M.φ ^ j_max.val).injective h)
  have hface_iter1 : ∀ m, M.faceOf ((M.φ^[m]) d₁) = F := fun m ↦ by
    induction m with | zero => exact hd₁_face | succ m ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hd₂_eq : d₂ = (M.φ^[j_min.val]) d_rot := by
    dsimp [d₂, d₁, k]
    rw [← Function.iterate_add_apply, show (2 * n - j_max.val) + j_min.val + j_max.val = j_min.val + 2 * n by omega,
      Function.iterate_add_apply, hper_rot]
  have hd₁_ne_d₂ : d₁ ≠ d₂ := fun h ↦ hmin₁ k hk_pos hk_lt h.symm
  have htail_inj1 : ∀ a b, a < 2 * n → b < 2 * n →
      ((M.φ^[a]) d₁).tail = ((M.φ^[b]) d₁).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M.φ^[a]) d₁ ≠ (M.φ^[b]) d₁ := by
      intro h
      rcases lt_or_gt_of_ne hne with hab | hba
      · apply hmin₁ (b - a) (by omega) (by omega)
        apply (M.φ ^ a).injective
        change (M.φ^[a]) ((M.φ^[b - a]) d₁) = (M.φ^[a]) d₁
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, h]
      · apply hmin₁ (a - b) (by omega) (by omega)
        apply (M.φ ^ b).injective
        change (M.φ^[b]) ((M.φ^[a - b]) d₁) = (M.φ^[b]) d₁
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, h.symm]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M h2 _ _ ((hface_iter1 a).trans (hface_iter1 b).symm) ht)
  have hVF_1 : ∀ v, v ∈ VF ↔ ∃ i < 2 * n, v = ((M.φ^[i]) d₁).tail := by
    have hjmax := j_max.2
    intro v; rw [hVF_rot]; constructor
    · rintro ⟨i, hilt, rfl⟩
      by_cases hle : j_max.val ≤ i
      · refine ⟨i - j_max.val, by omega, congrArg Dart.tail ?_⟩
        conv_rhs => dsimp only [d₁]; rw [← Function.iterate_add_apply, show i - j_max.val + j_max.val = i by omega]
      · refine ⟨2 * n + i - j_max.val, by omega, congrArg Dart.tail ?_⟩
        conv_rhs => dsimp only [d₁]; rw [← Function.iterate_add_apply,
          show 2 * n + i - j_max.val + j_max.val = i + 2 * n by omega,
          Function.iterate_add_apply, hper_rot]
    · rintro ⟨i, hilt, rfl⟩
      by_cases hlt : i + j_max.val < 2 * n
      · refine ⟨i + j_max.val, hlt, congrArg Dart.tail ?_⟩
        conv_lhs => dsimp only [d₁]; rw [← Function.iterate_add_apply]
      · refine ⟨i + j_max.val - 2 * n, by omega, congrArg Dart.tail ?_⟩
        conv_lhs => dsimp only [d₁]; rw [← Function.iterate_add_apply,
          show i + j_max.val = (i + j_max.val - 2 * n) + 2 * n by omega,
          Function.iterate_add_apply, hper_rot]
  -- Key property: NO index m with 0 < m < k has an attachment to X!
  have hno_SX_in_open : ∀ m, 0 < m → m < k →
      ¬ ∃ u, BipReachAvoiding H VF x u ∧ BipAdj H ((M.φ^[m]) d₁).tail u := by
    intro m hm0 hmk ⟨u, hu, hadj⟩
    by_cases hlt1 : m + j_max.val < 2 * n
    · have hmem : (⟨m + j_max.val, hlt1⟩ : Fin (2 * n)) ∈ SX_rot := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ?_⟩
        simpa [d₁, ← Function.iterate_add_apply] using hadj
      have hle := Finset.le_max' SX_rot ⟨m + j_max.val, hlt1⟩ hmem
      change m + j_max.val ≤ j_max.val at hle; omega
    · by_cases heq1 : m + j_max.val = 2 * n
      · apply h0_notSX_rot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ?_⟩
        have : (M.φ^[m]) d₁ = d_rot := by
          dsimp [d₁]; rw [← Function.iterate_add_apply, heq1, hper_rot]
        simpa [this] using hadj
      · have hjmax := j_max.2
        have hlt2 : m + j_max.val - 2 * n < j_min.val := by omega
        have hmem : (⟨m + j_max.val - 2 * n, by omega⟩ : Fin (2 * n)) ∈ SX_rot := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ?_⟩
          have : (M.φ^[m]) d₁ = (M.φ^[m + j_max.val - 2 * n]) d_rot := by
            conv_lhs => dsimp only [d₁]; rw [← Function.iterate_add_apply,
              show m + j_max.val = (m + j_max.val - 2 * n) + 2 * n by omega,
              Function.iterate_add_apply, hper_rot]
          simpa [this] using hadj
        have hge := Finset.min'_le SX_rot ⟨m + j_max.val - 2 * n, by omega⟩ hmem
        change j_min.val ≤ m + j_max.val - 2 * n at hge; omega
  -- Construct B = X ∪ {d₁.tail, d₂.tail} and xR from d₁.tail to d₂.tail
  let B : Set (U ⊕ W) := {v | BipReachAvoiding H VF x v} ∪ {d₁.tail, d₂.tail}
  obtain ⟨ux1, hux1, hadj_x1⟩ := (Finset.mem_filter.mp hj_max_mem).2
  obtain ⟨ux2, hux2, hadj_x2⟩ := (Finset.mem_filter.mp hj_min_mem).2
  obtain ⟨e1, he1_tail, he1_head⟩ := hadj_x1.toDart
  obtain ⟨e2, he2_tail, he2_head⟩ := hadj_x2.toDart
  obtain ⟨xR0, hxR0_bdry, hxR0_supp⟩ := bipReachAvoiding_to_bdryVec (hux1.symm.trans hux2)
  let xR : SphereMap.Edge H → ZMod 2 :=
    xR0 + Pi.single e1.edge 1 + Pi.single e2.edge 1
  have hxR_bdry : bdryMap H xR = Pi.single d₁.tail (1 : ZMod 2) + Pi.single d₂.tail 1 := by
    have hbdry_dart : ∀ d : Dart H, bdryMap H (Pi.single d.edge (1 : ZMod 2)) =
        Pi.single d.tail 1 + Pi.single d.head 1 := by
      intro d; rcases d with ⟨⟨⟨u, w⟩, b⟩, ha⟩
      rw [bdryMap_single]; cases b <;> simp [Dart.edge, Dart.tail, Dart.head, add_comm]
    have hb1 : bdryMap H (Pi.single e1.edge (1 : ZMod 2)) =
        Pi.single d₁.tail 1 + Pi.single ux1 1 := by
      rw [hbdry_dart, he1_tail, he1_head]
    have hb2 : bdryMap H (Pi.single e2.edge (1 : ZMod 2)) =
        Pi.single d₂.tail 1 + Pi.single ux2 1 := by
      rw [hbdry_dart, he2_tail, ← hd₂_eq, he2_head]
    dsimp [xR]
    rw [map_add, map_add, hxR0_bdry, hb1, hb2]
    ext v; simp only [Pi.add_apply]
    exact (by decide : ∀ a b c d : ZMod 2, a + b + (c + a) + (d + b) = c + d) _ _ _ _
  have hxR_supp : ∀ a : Dart H, a.tail ∉ B → xR a.edge = 0 := by
    intro a ha
    have ha_notX : ¬ BipReachAvoiding H VF x a.tail := fun h ↦ ha (Or.inl h)
    have ha_ne1 : a.tail ≠ d₁.tail := fun h ↦ ha (Or.inr (Or.inl h))
    have ha_ne2 : a.tail ≠ d₂.tail := fun h ↦ ha (Or.inr (Or.inr h))
    have h0 : xR0 a.edge = 0 := hxR0_supp a (fun h ↦ ha_notX (hux1.trans h))
    have h1 : a.edge ≠ e1.edge := fun h ↦ by
      rcases dart_edge_eq_tail_or_head h with ⟨ht, _⟩ | ⟨ht, _⟩
      · exact ha_ne1 (ht.trans he1_tail)
      · exact ha_notX (by rw [ht, he1_head]; exact hux1)
    have h2' : a.edge ≠ e2.edge := fun h ↦ by
      rcases dart_edge_eq_tail_or_head h with ⟨ht, _⟩ | ⟨ht, _⟩
      · exact ha_ne2 (ht.trans (he2_tail.trans (congrArg Dart.tail hd₂_eq.symm)))
      · exact ha_notX (by rw [ht, he2_head]; exact hux2)
    simp [xR, h0, h1, h2']
  -- By isBrace_no_two_cut, there is a path P in H - {d₁.tail, d₂.tail} from y to x
  have hy_ab : y ∉ ({d₁.tail, d₂.tail} : Set (U ⊕ W)) := fun h ↦ by
    rcases h with h | h
    · exact hy (h ▸ (hVF_1 _).mpr ⟨0, by omega, rfl⟩)
    · exact hy (h ▸ (hVF_1 _).mpr ⟨k, hk_lt, rfl⟩)
  have hx_ab : x ∉ ({d₁.tail, d₂.tail} : Set (U ⊕ W)) := fun h ↦ by
    rcases h with h | h
    · exact hx (h ▸ (hVF_1 _).mpr ⟨0, by omega, rfl⟩)
    · exact hx (h ▸ (hVF_1 _).mpr ⟨k, hk_lt, rfl⟩)
  have hy_notB : y ∉ B := by
    rintro (hyX | hyab)
    · exact hxy hyX
    · exact hy_ab hyab
  have hP := isBrace_no_two_cut hbr h4 d₁.tail d₂.tail y x hy_ab hx_ab
  -- Extract the first edge of P entering B (hence entering X): w ∉ B → u ∈ X
  have hex_exit : ∀ v, BipReachAvoiding H {d₁.tail, d₂.tail} y v →
      BipReachAvoiding H B y v ∨
      ∃ w u, BipReachAvoiding H B y w ∧ BipAdj H w u ∧ BipReachAvoiding H VF x u := by
    intro v hv
    induction hv with
    | refl _ => exact Or.inl (.refl hy_notB)
    | @stepU u' w' hprev hadj hw'_ab ih =>
      rcases ih with hreach | hex
      · by_cases hwB : Sum.inr w' ∈ B
        · rcases hwB with hwX | hwab
          · exact Or.inr ⟨Sum.inl u', Sum.inr w', hreach, hadj, hwX⟩
          · exact absurd hwab hw'_ab
        · exact Or.inl (.stepU hreach hadj hwB)
      · exact Or.inr hex
    | @stepW u' w' hprev hadj hu'_ab ih =>
      rcases ih with hreach | hex
      · by_cases huB : Sum.inl u' ∈ B
        · rcases huB with huX | huab
          · exact Or.inr ⟨Sum.inr w', Sum.inl u', hreach, hadj, huX⟩
          · exact absurd huab hu'_ab
        · exact Or.inl (.stepW hreach hadj huB)
      · exact Or.inr hex
  have hex_wu : ∃ w u, BipReachAvoiding H B y w ∧ BipAdj H w u ∧ BipReachAvoiding H VF x u := by
    rcases hex_exit x hP with hreach | hex
    · exact absurd (.refl hx) (fun h ↦ hreach.end_notMem (Or.inl h))
    · exact hex
  obtain ⟨w, u, hreach_yw, hadj_wu, huX⟩ := hex_wu
  have hw_notB : w ∉ B := hreach_yw.end_notMem
  have hw_VF : w ∈ VF := by
    by_contra hw_notVF
    exact hw_notB (Or.inl (hstep_reach huX hadj_wu.symm hw_notVF))
  obtain ⟨j, hj_lt, hj_eq⟩ := (hVF_1 w).mp hw_VF
  have hj_ne0 : j ≠ 0 := fun h ↦ hw_notB (Or.inr (Or.inl (hj_eq.trans (by rw [h]; rfl))))
  have hj_nek : j ≠ k := fun h ↦ hw_notB (Or.inr (Or.inr (hj_eq.trans (by rw [h]))))
  have hj_gt_k : k < j := by
    by_contra hle
    have hlt : j < k := by omega
    exact hno_SX_in_open j (by omega) hlt ⟨u, huX, hj_eq ▸ hadj_wu⟩
  -- Now a₁ := (M.φ^[2*n - j_max.val]) d₁ = d_rot ∈ faceSegList M d₁ k,
  -- and a₂ := (M.φ^[j]) d₁ ∉ faceSegList M d₁ k!
  let i₁ : ℕ := 2 * n - j_max.val
  have hi₁_pos : 0 < i₁ := by omega
  have hi₁_lt_k : i₁ < k := by omega
  let a₁ : Dart H := (M.φ^[i₁]) d₁
  let a₂ : Dart H := (M.φ^[j]) d₁
  have ha₁_eq : a₁ = d_rot := by
    dsimp [a₁, d₁, i₁]; rw [← Function.iterate_add_apply,
      show 2 * n - j_max.val + j_max.val = 2 * n by omega, hper_rot]
  have ha₁_mem : a₁ ∈ faceSegList M d₁ k := by
    simp only [faceSegList, List.mem_map, List.mem_range]
    exact ⟨i₁, hi₁_lt_k, rfl⟩
  have ha₂_face : M.faceOf a₂ = M.faceOf d₁ := (hface_iter1 j).trans hd₁_face.symm
  have ha₂_not : a₂ ∉ faceSegList M d₁ k := by
    simp only [faceSegList, List.mem_map, List.mem_range, not_exists, not_and]
    intro m hm heq
    exact absurd (htail_inj1 m j (by omega) hj_lt (congrArg Dart.tail heq)) (by omega)
  have ha₁_notB : a₁.tail ∉ B := by
    rintro (hX | (h1 | h2'))
    · exact hX.end_notMem ((hVF_1 _).mpr ⟨i₁, by omega, rfl⟩)
    · exact absurd (htail_inj1 i₁ 0 (by omega) (by omega) h1) (by omega)
    · exact absurd (htail_inj1 i₁ k (by omega) hk_lt h2') (by omega)
  -- Connect a₁.tail to y through Y avoiding B!
  obtain ⟨uy0, huy0, hadj_y0⟩ := (Finset.mem_filter.mp hi₀_SY).2
  have hY_to_B : ∀ v, BipReachAvoiding H VF y v → BipReachAvoiding H B y v := by
    intro v hv
    induction hv with
    | refl _ => exact .refl hy_notB
    | @stepU u' w' hprev hadj hw' ih =>
      refine .stepU ih hadj ?_
      rintro (hwX | (h1 | h2'))
      · exact hxy (hwX.trans (BipReachAvoiding.stepU hprev hadj hw').symm)
      · exact hw' (h1 ▸ (hVF_1 _).mpr ⟨0, by omega, rfl⟩)
      · exact hw' (h2' ▸ (hVF_1 _).mpr ⟨k, hk_lt, rfl⟩)
    | @stepW u' w' hprev hadj hu' ih =>
      refine .stepW ih hadj ?_
      rintro (huX | (h1 | h2'))
      · exact hxy (huX.trans (BipReachAvoiding.stepW hprev hadj hu').symm)
      · exact hu' (h1 ▸ (hVF_1 _).mpr ⟨0, by omega, rfl⟩)
      · exact hu' (h2' ▸ (hVF_1 _).mpr ⟨k, hk_lt, rfl⟩)
  have hreach_a1_w : BipReachAvoiding H B a₁.tail w := by
    have h1 : BipReachAvoiding H B y a₁.tail :=
      hstep_reach (hY_to_B uy0 huy0) (ha₁_eq ▸ hadj_y0.symm) ha₁_notB
    exact h1.symm.trans hreach_yw
  have hk_min : ∀ i < k, 0 < i → (M.φ^[i]) d₁ ≠ d₁ ∧ (M.φ^[i]) d₁ ≠ d₂ := by
    intro i hi hi0
    refine ⟨hmin₁ i hi0 (by omega), fun h ↦ hmin₁ (k - i) (by omega) (by omega) ?_⟩
    apply (M.φ ^ i).injective
    change (M.φ^[i]) ((M.φ^[k - i]) d₁) = (M.φ^[i]) d₁
    rw [← Function.iterate_add_apply, show i + (k - i) = k by omega]; exact h.symm
  have hk_nodup : (faceSegList M d₁ k).Nodup := by
    rw [faceSegList, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    exact htail_inj1 a b (by omega) (by omega) (congrArg Dart.tail heq)
  exact SphereBipMap.no_crossing_paths_on_face M h2 d₁ d₂ hd₁_ne_d₂
    (hd₁_face.trans (hface_iter1 k).symm) k hk_pos rfl hk_min hk_nodup
    B (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) xR hxR_bdry hxR_supp
    a₁ a₂ ha₁_mem ha₂_face ha₂_not a₁.tail w (Or.inl rfl) ha₁_notB (Or.inl hj_eq) hw_notB
    hreach_a1_w

/-- Deleting a U-vertex u₀ NOT on face F₀ preserves the facial cycle of F₀ in SphereBipMap.deleteU. -/
lemma deleteU_preserves_face_cycle {H : BipGraph U W}
    (M : SphereBipMap H) (h2 : IsBip2Connected H)
    (u₀ : U) (F₀ : M.F)
    (havoid : ∀ d : Dart H, M.faceOf d = F₀ → d.1.1.1 ≠ u₀)
    (n : ℕ) (hn : 2 ≤ n) (d₀ : Dart H)
    (hd₀_face : M.faceOf d₀ = F₀)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀) :
    let M_U := CaseB2.SphereBipMap.deleteU M h2 u₀
    let d₀' : Dart (CaseB2.deleteU H u₀) :=
      ⟨((⟨d₀.1.1.1, havoid d₀ hd₀_face⟩, d₀.1.1.2), d₀.1.2), d₀.2⟩
    (∀ k : ℕ, ((M_U.φ^[k]) d₀').1.1.1.1 = ((M.φ^[k]) d₀).1.1.1 ∧
              ((M_U.φ^[k]) d₀').1.1.2 = ((M.φ^[k]) d₀).1.1.2 ∧
              ((M_U.φ^[k]) d₀').1.2 = ((M.φ^[k]) d₀).1.2) ∧
    (M_U.φ^[2 * n]) d₀' = d₀' ∧
    (∀ i, 0 < i → i < 2 * n → (M_U.φ^[i]) d₀' ≠ d₀') ∧
    (∀ d : Dart (CaseB2.deleteU H u₀), M_U.faceOf d = M_U.faceOf d₀' →
      ∃ k < 2 * n, (M_U.φ^[k]) d₀' = d) := by
  classical
  let M_U := CaseB2.SphereBipMap.deleteU M h2 u₀
  let embU : Dart (CaseB2.deleteU H u₀) → Dart H :=
    fun d ↦ ⟨((d.1.1.1.1, d.1.1.2), d.1.2), d.2⟩
  have hemb_inj : Function.Injective embU := fun d₁ d₂ h ↦ by
    apply Subtype.ext; apply Prod.ext
    · apply Prod.ext
      · exact Subtype.ext (congrArg (fun x : Dart H ↦ x.1.1.1) h)
      · exact congrArg (fun x : Dart H ↦ x.1.1.2) h
    · exact congrArg (fun x : Dart H ↦ x.1.2) h
  have hstep : ∀ d' : Dart (CaseB2.deleteU H u₀),
      M.faceOf (embU d') = F₀ → embU (M_U.φ d') = M.φ (embU d') := by
    intro d' hf
    have hnext_face : M.faceOf (M.φ (embU d')) = F₀ := by rw [M.faceOf_φ, hf]
    have hnext_ne : (M.φ (embU d')).1.1.1 ≠ u₀ := havoid _ hnext_face
    change embU (M_U.σ (Dart.rev d')) = M.σ (Dart.rev (embU d'))
    apply Subtype.ext
    dsimp only [M_U, CaseB2.SphereBipMap.deleteU, Equiv.coe_fn_mk, embU, Dart.rev]
    rw [dif_neg]
    exact hnext_ne
  let d₀' : Dart (CaseB2.deleteU H u₀) :=
    ⟨((⟨d₀.1.1.1, havoid d₀ hd₀_face⟩, d₀.1.1.2), d₀.1.2), d₀.2⟩
  have hiter : ∀ k : ℕ, embU ((M_U.φ^[k]) d₀') = (M.φ^[k]) d₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hfk : M.faceOf (embU ((M_U.φ^[k]) d₀')) = F₀ := by
        rw [ih]
        have hf : ∀ m, M.faceOf ((M.φ^[m]) d₀) = F₀ := fun m ↦ by
          induction m with | zero => exact hd₀_face | succ m ihm => rw [Function.iterate_succ_apply', M.faceOf_φ, ihm]
        exact hf k
      rw [Function.iterate_succ_apply', hstep _ hfk, ih, ← Function.iterate_succ_apply' M.φ]
  have hper' : (M_U.φ^[2 * n]) d₀' = d₀' := hemb_inj (by rw [hiter, hper])
  have hmin' : ∀ i, 0 < i → i < 2 * n → (M_U.φ^[i]) d₀' ≠ d₀' := fun i hi0 hilt h ↦
    hmin i hi0 hilt (by rw [← hiter, h])
  have hsurj' : ∀ d : Dart (CaseB2.deleteU H u₀), M_U.faceOf d = M_U.faceOf d₀' →
      ∃ k < 2 * n, (M_U.φ^[k]) d₀' = d := by
    intro d hd
    obtain ⟨m, hm⟩ := (M_U.faceOf_eq_iff d₀' d).mp hd.symm
    change (M_U.φ^[m]) d₀' = d at hm
    subst hm
    refine ⟨m % (2 * n), Nat.mod_lt _ (by omega), ?_⟩
    have hdiv := Nat.div_add_mod m (2 * n)
    have hiter_per : ∀ q, (M_U.φ^[2 * n * q]) d₀' = d₀' := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper', ih]
    conv_rhs => rw [← hdiv, Nat.add_comm, Function.iterate_add_apply, hiter_per]
  exact ⟨fun k ↦ ⟨congrArg (fun x : Dart H ↦ x.1.1.1) (hiter k),
    congrArg (fun x : Dart H ↦ x.1.1.2) (hiter k),
    congrArg (fun x : Dart H ↦ x.1.2) (hiter k)⟩, hper', hmin', hsurj'⟩

/-- **McCuaig Corollary 43 (StrictHall on the complement of a facial cycle):**
If H is a brace (4 ≤ |U|) with a 2-connected SphereBipMap M and F is a facial cycle of M
with vertex set VF, then the induced subgraph H - VF satisfies StrictHall! -/
theorem strictHall_face_complement {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    (h2 : IsBip2Connected H) [Nonempty (U ⊕ W)]
    (F : M.F) (n : ℕ) (hn : 2 ≤ n) (d₀ : Dart H) (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀)
    (hsurj : ∀ d : Dart H, M.faceOf d = F → ∃ i < 2 * n, (M.φ^[i]) d₀ = d)
    (VF : Set (U ⊕ W)) [DecidablePred (· ∈ VF)]
    (hVF_def : ∀ v, v ∈ VF ↔ ∃ i < 2 * n, v = ((M.φ^[i]) d₀).tail) :
    let H' : BipGraph {u : U // Sum.inl u ∉ VF} {w : W // Sum.inr w ∉ VF} :=
      { adj := fun u w ↦ H.adj u.1 w.1, decAdj := fun u w ↦ H.decAdj u.1 w.1 }
    StrictHall H' := by
  classical
  let U' := {u : U // Sum.inl u ∉ VF}
  let W' := {w : W // Sum.inr w ∉ VF}
  let H' : BipGraph U' W' := { adj := fun u w ↦ H.adj u.1 w.1, decAdj := fun u w ↦ H.decAdj u.1 w.1 }
  have hface_iter : ∀ m, M.faceOf ((M.φ^[m]) d₀) = F := fun m ↦ by
    induction m with | zero => exact hd₀_face | succ m ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have htail_inj : ∀ a b, a < 2 * n → b < 2 * n →
      ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M.φ^[a]) d₀ ≠ (M.φ^[b]) d₀ := by
      intro h
      rcases lt_or_gt_of_ne hne with hab | hba
      · apply hmin (b - a) (by omega) (by omega)
        apply (M.φ ^ a).injective
        change (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, h]
      · apply hmin (a - b) (by omega) (by omega)
        apply (M.φ ^ b).injective
        change (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, h.symm]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M h2 _ _ ((hface_iter a).trans (hface_iter b).symm) ht)
  -- Facial U-vertices and W-vertices
  let uF : Fin n → U := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → W := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  have hdir_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).dir = true := fun r ↦ by
    rw [φ_iter_dir, hd₀_dir]; simp
  have hdir_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d₀).dir = false := fun r ↦ by
    rw [φ_iter_dir, hd₀_dir]; simp
  have htail_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).tail = Sum.inr (wF r) := fun r ↦ by
    have hd := hdir_even r; rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.tail, wF, h]
  have htail_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := fun r ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ]
    have hd := hdir_even r; rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.head, uF, h]
  have huF_inj : Function.Injective uF := fun r₁ r₂ h ↦ by
    have h1 := htail_inj (2 * r₁.val + 1) (2 * r₂.val + 1) (by omega) (by omega)
      (by rw [htail_odd, htail_odd, h])
    exact Fin.ext (by omega)
  have hwF_inj : Function.Injective wF := fun r₁ r₂ h ↦ by
    have h1 := htail_inj (2 * r₁.val) (2 * r₂.val) (by omega) (by omega)
      (by rw [htail_even, htail_even, h])
    exact Fin.ext (by omega)
  have huF_mem : ∀ u : U, Sum.inl u ∈ VF ↔ ∃ r : Fin n, uF r = u := by
    intro u; rw [hVF_def]; constructor
    · rintro ⟨i, hilt, hi⟩
      by_cases hev : i % 2 = 0
      · have h1 := htail_even ⟨i / 2, by omega⟩
        rw [show 2 * (i / 2) = i by omega] at h1
        rw [h1] at hi; exact absurd hi (by simp)
      · refine ⟨⟨i / 2, by omega⟩, ?_⟩
        have h1 := htail_odd ⟨i / 2, by omega⟩
        rw [show 2 * (i / 2) + 1 = i by omega] at h1
        rw [h1] at hi; exact (Sum.inl.inj hi).symm
    · rintro ⟨r, rfl⟩
      exact ⟨2 * r.val + 1, by omega, (htail_odd r).symm⟩
  have hwF_mem : ∀ w : W, Sum.inr w ∈ VF ↔ ∃ r : Fin n, wF r = w := by
    intro w; rw [hVF_def]; constructor
    · rintro ⟨i, hilt, hi⟩
      by_cases hev : i % 2 = 0
      · refine ⟨⟨i / 2, by omega⟩, ?_⟩
        have h1 := htail_even ⟨i / 2, by omega⟩
        rw [show 2 * (i / 2) = i by omega] at h1
        rw [h1] at hi; exact (Sum.inr.inj hi).symm
      · have h1 := htail_odd ⟨i / 2, by omega⟩
        rw [show 2 * (i / 2) + 1 = i by omega] at h1
        rw [h1] at hi; exact absurd hi (by simp)
    · rintro ⟨r, rfl⟩
      exact ⟨2 * r.val, by omega, (htail_even r).symm⟩
  -- Card U' = Card W'
  have hcard_UF : (Finset.univ.filter (fun u : U ↦ Sum.inl u ∈ VF)).card = n := by
    have heq : Finset.univ.filter (fun u : U ↦ Sum.inl u ∈ VF) = Finset.univ.image uF := by
      ext u; simp [huF_mem]
    rw [heq, Finset.card_image_of_injective _ huF_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_WF : (Finset.univ.filter (fun w : W ↦ Sum.inr w ∈ VF)).card = n := by
    have heq : Finset.univ.filter (fun w : W ↦ Sum.inr w ∈ VF) = Finset.univ.image wF := by
      ext w; simp [hwF_mem]
    rw [heq, Finset.card_image_of_injective _ hwF_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_eq : Fintype.card U' = Fintype.card W' := by
    have hU' : Fintype.card U' = Fintype.card U - n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype, hcard_UF]
    have hW' : Fintype.card W' = Fintype.card W - n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype, hcard_WF]
    rw [hU', hW', hbr.1]
  -- Key step: every edge (u₀, w₀) of H' extends to a PM of H'!
  have hextend : ∀ (u₀ : U') (w₀ : W'), H'.adj u₀ w₀ →
      ∃ pm' : U' ≃ W', (∀ u : U', H'.adj u (pm' u)) ∧ pm' u₀ = w₀ := by
    intro u₀ w₀ hadj0
    have hsh_UW : StrictHall (deleteUW H u₀.1 w₀.1) := strictHall_deleteUW_of_isBrace hbr h4 u₀.1 w₀.1
    have hU_UW : 3 ≤ Fintype.card {u : U // u ≠ u₀.1} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have h2_UW : IsBip2Connected (deleteUW H u₀.1 w₀.1) :=
      isBip2Connected_of_strictHall hsh_UW (by omega)
    -- Show w₀.1 has ≥ 2 neighbors in deleteU H u₀.1 (since H is a brace, deg ≥ 3)
    have hdeg_w0 : ∃ a b : {u : U // u ≠ u₀.1}, a ≠ b ∧
        (deleteU H u₀.1).adj a w₀.1 ∧ (deleteU H u₀.1).adj b w₀.1 := by
      have hbr_w := (strictHall_of_isBrace hbr h4).2.2 {w₀.1} (Finset.singleton_nonempty _) (by rw [← hbr.1]; simp; omega)
      -- Even better: isBrace gives |N(w₀)| ≥ 3!
      have hge3 : 3 ≤ (nbrW H {w₀.1}).card := by
        have hdual := isBrace_dual hbr
        have h1 := hdual.2 {w₀.1} (Finset.singleton_nonempty _) (by rw [← hbr.1]; simp; omega)
        simpa [nbrW, BipGraph.dual] using h1
      have hge2 : 2 ≤ ((nbrW H {w₀.1}).erase u₀.1).card := by
        have := Finset.card_erase_le (s := nbrW H {w₀.1}) (a := u₀.1)
        by_cases hm : u₀.1 ∈ nbrW H {w₀.1}
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < ((nbrW H {w₀.1}).erase u₀.1).card)
      have ha_ne : a ≠ u₀.1 := (Finset.mem_erase.mp ha).1
      have hb_ne : b ≠ u₀.1 := (Finset.mem_erase.mp hb).1
      have ha_adj : H.adj a w₀.1 := by
        have := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
        simpa using this
      have hb_adj : H.adj b w₀.1 := by
        have := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
        simpa using this
      exact ⟨⟨a, ha_ne⟩, ⟨b, hb_ne⟩, fun h ↦ hab (congrArg Subtype.val h), ha_adj, hb_adj⟩
    have h2_U : IsBip2Connected (deleteU H u₀.1) := isBip2Connected_of_deleteW h2_UW hdeg_w0
    have havoid_u0 : ∀ d : Dart H, M.faceOf d = F → d.1.1.1 ≠ u₀.1 := by
      intro d hd heq
      obtain ⟨i, hilt, rfl⟩ := hsurj d hd
      apply u₀.2
      by_cases hev : i % 2 = 0
      · refine (huF_mem _).mpr ⟨⟨i / 2, by omega⟩, ?_⟩
        dsimp [uF]; rwa [show 2 * (i / 2) = i by omega]
      · have h1 : ((M.φ^[i]) d₀).tail = Sum.inl u₀.1 := by
          have hd_f := hdir_odd ⟨i / 2, by omega⟩
          rw [show 2 * (i / 2) + 1 = i by omega] at hd_f
          rcases h : (M.φ^[i]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [h] at hd_f heq; simp [Dart.dir] at hd_f; subst hd_f; exact congrArg Sum.inl heq
        exact (hVF_def _).mpr ⟨i, hilt, h1.symm⟩
    let M_U := CaseB2.SphereBipMap.deleteU M h2 u₀.1
    let d₀U : Dart (deleteU H u₀.1) := ⟨((⟨d₀.1.1.1, havoid_u0 d₀ hd₀_face⟩, d₀.1.1.2), d₀.1.2), d₀.2⟩
    obtain ⟨hiterU, hperU, hminU, hsurjU⟩ :=
      deleteU_preserves_face_cycle M h2 u₀.1 F havoid_u0 n hn d₀ hd₀_face hper hmin
    have havoid_w0 : ∀ d : Dart (deleteU H u₀.1), M_U.faceOf d = M_U.faceOf d₀U → d.1.1.2 ≠ w₀.1 := by
      intro d hd heq
      obtain ⟨i, hilt, rfl⟩ := hsurjU d hd
      have hw_eq : ((M.φ^[i]) d₀).1.1.2 = w₀.1 := (hiterU i).2.1.symm.trans heq
      apply w₀.2
      by_cases hev : i % 2 = 0
      · refine (hwF_mem _).mpr ⟨⟨i / 2, by omega⟩, ?_⟩
        dsimp [wF]; rwa [show 2 * (i / 2) = i by omega]
      · have htail_next : ((M.φ^[i + 1]) d₀).tail = Sum.inr w₀.1 := by
          rw [Function.iterate_succ_apply', M.tail_φ]
          have hd_f := hdir_odd ⟨i / 2, by omega⟩
          rw [show 2 * (i / 2) + 1 = i by omega] at hd_f
          rcases h : (M.φ^[i]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [h] at hd_f hw_eq; simp [Dart.dir] at hd_f; subst hd_f; exact congrArg Sum.inr hw_eq
        have hmod_eq : (M.φ^[(i + 1) % (2 * n)]) d₀ = (M.φ^[i + 1]) d₀ := by
          by_cases hlt : i + 1 < 2 * n
          · rw [Nat.mod_eq_of_lt hlt]
          · have heq2 : i + 1 = 2 * n := by omega
            rw [heq2, Nat.mod_self, hper]; rfl
        exact (hVF_def _).mpr ⟨(i + 1) % (2 * n), Nat.mod_lt _ (by omega), by rw [hmod_eq, htail_next]⟩
    let M_UW := CaseB2.SphereBipMap.deleteW M_U h2_U w₀.1
    let d₀UW : Dart (deleteUW H u₀.1 w₀.1) :=
      ⟨((d₀U.1.1.1, ⟨d₀U.1.1.2, havoid_w0 d₀U rfl⟩), d₀U.1.2), d₀U.2⟩
    have hd₀U_dir : d₀U.dir = true := hd₀_dir
    obtain ⟨hiterUW, hperUW, hminUW⟩ :=
      deleteW_preserves_face_cycle M_U h2_U w₀.1 (M_U.faceOf d₀U) havoid_w0 n hn d₀U rfl hd₀U_dir hperU hminU
    obtain ⟨pm_UW, hpm_UW, hpm_UW_face⟩ :=
      exists_pm_fitting_face M_UW hsh_UW hU_UW (M_UW.faceOf d₀UW) n hn d₀UW rfl hd₀_dir hperUW hminUW
    -- pm_UW maps facial U-vertices to facial W-vertices, hence preserves non-VF!
    have hpm_uF : ∀ r : Fin n, ∀ hu : uF r ≠ u₀.1, (pm_UW ⟨uF r, hu⟩).1 = wF r := by
      intro r hu
      have h1 := hpm_UW_face r
      have hu_eq : ((M_UW.φ^[2 * r.val]) d₀UW).1.1.1 = ⟨uF r, hu⟩ :=
        Subtype.ext ((congrArg Subtype.val (hiterUW (2 * r.val)).1).trans (hiterU (2 * r.val)).1)
      have hw_eq : ((M_UW.φ^[2 * r.val]) d₀UW).1.1.2.1 = wF r :=
        (hiterUW (2 * r.val)).2.1.trans (hiterU (2 * r.val)).2.1
      rw [hu_eq] at h1
      exact (congrArg Subtype.val h1).trans hw_eq
    have hpm_notVF : ∀ u : U', ∀ hu : u.1 ≠ u₀.1, Sum.inr (pm_UW ⟨u.1, hu⟩).1 ∉ VF := by
      intro u hu hmem
      obtain ⟨r, hr⟩ := (hwF_mem _).mp hmem
      have hur_ne : uF r ≠ u₀.1 := fun h ↦ u₀.2 (h ▸ (huF_mem _).mpr ⟨r, rfl⟩)
      have heq_u : (⟨u.1, hu⟩ : {x : U // x ≠ u₀.1}) = ⟨uF r, hur_ne⟩ :=
        pm_UW.injective (Subtype.ext (hr.symm.trans (hpm_uF r hur_ne).symm))
      exact u.2 ((congrArg Subtype.val heq_u) ▸ (huF_mem _).mpr ⟨r, rfl⟩)
    have hpmsym_notVF : ∀ w : W', ∀ hw : w.1 ≠ w₀.1, Sum.inl (pm_UW.symm ⟨w.1, hw⟩).1 ∉ VF := by
      intro w hw hmem
      obtain ⟨r, hr⟩ := (huF_mem _).mp hmem
      have hur_ne : uF r ≠ u₀.1 := fun h ↦ u₀.2 (h ▸ (huF_mem _).mpr ⟨r, rfl⟩)
      have heq_w : (⟨w.1, hw⟩ : {x : W // x ≠ w₀.1}) = pm_UW ⟨uF r, hur_ne⟩ := by
        rw [← pm_UW.apply_symm_apply ⟨w.1, hw⟩]
        congr 1; exact Subtype.ext hr.symm
      have : w.1 = wF r := (congrArg Subtype.val heq_w).trans (hpm_uF r hur_ne)
      exact w.2 (this ▸ (hwF_mem _).mpr ⟨r, rfl⟩)
    let pm' : U' ≃ W' :=
      { toFun := fun u ↦ if h : u = u₀ then w₀
          else ⟨(pm_UW ⟨u.1, fun he ↦ h (Subtype.ext he)⟩).1, hpm_notVF u (fun he ↦ h (Subtype.ext he))⟩
        invFun := fun w ↦ if h : w = w₀ then u₀
          else ⟨(pm_UW.symm ⟨w.1, fun he ↦ h (Subtype.ext he)⟩).1, hpmsym_notVF w (fun he ↦ h (Subtype.ext he))⟩
        left_inv := fun u ↦ by
          by_cases h : u = u₀
          · simp [h]
          · have hne_w : (⟨(pm_UW ⟨u.1, fun he ↦ h (Subtype.ext he)⟩).1,
                hpm_notVF u (fun he ↦ h (Subtype.ext he))⟩ : W') ≠ w₀ :=
              fun heq ↦ (pm_UW ⟨u.1, fun he ↦ h (Subtype.ext he)⟩).2 (congrArg Subtype.val heq)
            simp [h, hne_w]
        right_inv := fun w ↦ by
          by_cases h : w = w₀
          · simp [h]
          · have hne_u : (⟨(pm_UW.symm ⟨w.1, fun he ↦ h (Subtype.ext he)⟩).1,
                hpmsym_notVF w (fun he ↦ h (Subtype.ext he))⟩ : U') ≠ u₀ :=
              fun heq ↦ (pm_UW.symm ⟨w.1, fun he ↦ h (Subtype.ext he)⟩).2 (congrArg Subtype.val heq)
            simp [h, hne_u] }
    refine ⟨pm', fun u ↦ ?_, by simp [pm']⟩
    by_cases h : u = u₀
    · subst h; simpa [pm'] using hadj0
    · simp only [pm', Equiv.coe_fn_mk, dif_neg h]
      exact hpm_UW ⟨u.1, fun he ↦ h (Subtype.ext he)⟩
  -- Now deduce StrictHall H' from hcard_eq + face_complement_connected + hextend!
  refine ⟨hcard_eq, ?_, ?_⟩
  · intro S hSne hSlt
    obtain ⟨u₁, hu₁⟩ := hSne
    obtain ⟨u₂, hu₂⟩ : ∃ u₂ : U', u₂ ∉ S := by
      by_contra hall; push_neg at hall
      have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [this, Finset.card_univ] at hSlt; exact lt_irrefl _ hSlt
    have hreach := face_complement_connected hbr h4 M h2 F n hn d₀ hd₀_face hper hmin VF hVF_def
      (Sum.inl u₁.1) (Sum.inl u₂.1) u₁.2 u₂.2
    -- Walk along hreach to find an edge (u_out, w_in) with u_out ∉ S and w_in ∈ nbrU H' S!
    have hex_cross : ∀ v, BipReachAvoiding H VF (Sum.inl u₁.1) v →
        (∃ u : U', v = Sum.inl u.1 ∧ u ∈ S) ∨
        (∃ w : W', v = Sum.inr w.1 ∧ w ∈ nbrU H' S) ∨
        (∃ u : U', ∃ w : W', u ∉ S ∧ w ∈ nbrU H' S ∧ H'.adj u w) := by
      intro v hv
      induction hv with
      | refl _ => exact Or.inl ⟨u₁, rfl, hu₁⟩
      | @stepU u w hprev hadj hw ih =>
        rcases ih with ⟨u', hu'eq, hu'S⟩ | ⟨w', hw'eq, _⟩ | hex
        · have hu_eq : u = u'.1 := Sum.inl.inj hu'eq
          refine Or.inr (Or.inl ⟨⟨w, hw⟩, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u', hu'S, ?_⟩⟩)
          change H.adj u'.1 w; rwa [← hu_eq]
        · exact absurd hw'eq (by simp)
        · exact Or.inr (Or.inr hex)
      | @stepW u w hprev hadj hu ih =>
        rcases ih with ⟨u', hu'eq, _⟩ | ⟨w', hw'eq, hw'N⟩ | hex
        · exact absurd hu'eq (by simp)
        · have hw_eq : w = w'.1 := Sum.inr.inj hw'eq
          by_cases huS : (⟨u, hu⟩ : U') ∈ S
          · exact Or.inl ⟨⟨u, hu⟩, rfl, huS⟩
          · exact Or.inr (Or.inr ⟨⟨u, hu⟩, w', huS, hw'N, by change H.adj u w'.1; rwa [← hw_eq]⟩)
        · exact Or.inr (Or.inr hex)
    have hcross : ∃ u : U', ∃ w : W', u ∉ S ∧ w ∈ nbrU H' S ∧ H'.adj u w := by
      rcases hex_cross (Sum.inl u₂.1) hreach with ⟨u', hu'eq, hu'S⟩ | ⟨w', hw'eq, _⟩ | hex
      · exact absurd (Subtype.ext (Sum.inl.inj hu'eq) ▸ hu'S) hu₂
      · exact absurd hw'eq (by simp)
      · exact hex
    obtain ⟨u_out, w_in, hu_out, hw_in, hadj_ow⟩ := hcross
    obtain ⟨pm', hpm', hpm_ow⟩ := hextend u_out w_in hadj_ow
    have hsub : insert w_in (S.image pm') ⊆ nbrU H' S := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hw_in
      · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hw'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, hpm' u⟩
    have hnotmem : w_in ∉ S.image pm' := by
      intro h; obtain ⟨u, huS, huw⟩ := Finset.mem_image.mp h
      exact hu_out (pm'.injective (huw.trans hpm_ow.symm) ▸ huS)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ pm'.injective] at hcard
    exact hcard
  · intro T hTne hTlt
    obtain ⟨w₁, hw₁⟩ := hTne
    obtain ⟨w₂, hw₂⟩ : ∃ w₂ : W', w₂ ∉ T := by
      by_contra hall; push_neg at hall
      have : T = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [this, Finset.card_univ] at hTlt; exact lt_irrefl _ hTlt
    have hreach := face_complement_connected hbr h4 M h2 F n hn d₀ hd₀_face hper hmin VF hVF_def
      (Sum.inr w₁.1) (Sum.inr w₂.1) w₁.2 w₂.2
    have hex_cross : ∀ v, BipReachAvoiding H VF (Sum.inr w₁.1) v →
        (∃ w : W', v = Sum.inr w.1 ∧ w ∈ T) ∨
        (∃ u : U', v = Sum.inl u.1 ∧ u ∈ nbrW H' T) ∨
        (∃ u : U', ∃ w : W', u ∈ nbrW H' T ∧ w ∉ T ∧ H'.adj u w) := by
      intro v hv
      induction hv with
      | refl _ => exact Or.inl ⟨w₁, rfl, hw₁⟩
      | @stepW u w hprev hadj hu ih =>
        rcases ih with ⟨w', hw'eq, hw'T⟩ | ⟨u', hu'eq, _⟩ | hex
        · have hw_eq : w = w'.1 := Sum.inr.inj hw'eq
          refine Or.inr (Or.inl ⟨⟨u, hu⟩, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', hw'T, ?_⟩⟩)
          change H.adj u w'.1; rwa [← hw_eq]
        · exact absurd hu'eq (by simp)
        · exact Or.inr (Or.inr hex)
      | @stepU u w hprev hadj hw ih =>
        rcases ih with ⟨w', hw'eq, _⟩ | ⟨u', hu'eq, hu'N⟩ | hex
        · exact absurd hw'eq (by simp)
        · have hu_eq : u = u'.1 := Sum.inl.inj hu'eq
          by_cases hwT : (⟨w, hw⟩ : W') ∈ T
          · exact Or.inl ⟨⟨w, hw⟩, rfl, hwT⟩
          · exact Or.inr (Or.inr ⟨u', ⟨w, hw⟩, hu'N, hwT, by change H.adj u'.1 w; rwa [← hu_eq]⟩)
        · exact Or.inr (Or.inr hex)
    have hcross : ∃ u : U', ∃ w : W', u ∈ nbrW H' T ∧ w ∉ T ∧ H'.adj u w := by
      rcases hex_cross (Sum.inr w₂.1) hreach with ⟨w', hw'eq, hw'T⟩ | ⟨u', hu'eq, _⟩ | hex
      · exact absurd (Subtype.ext (Sum.inr.inj hw'eq) ▸ hw'T) hw₂
      · exact absurd hu'eq (by simp)
      · exact hex
    obtain ⟨u_in, w_out, hu_in, hw_out, hadj_io⟩ := hcross
    obtain ⟨pm', hpm', hpm_io⟩ := hextend u_in w_out hadj_io
    have hsub : insert u_in (T.image pm'.symm) ⊆ nbrW H' T := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hu_in
      · obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hu'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwT, ?_⟩
        simpa using hpm' (pm'.symm w)
    have hnotmem : u_in ∉ T.image pm'.symm := by
      intro h; obtain ⟨w, hwT, hwu⟩ := Finset.mem_image.mp h
      have : w = w_out := by
        rw [← pm'.apply_symm_apply w, hwu, hpm_io]
      exact hw_out (this ▸ hwT)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ pm'.symm.injective] at hcard
    exact hcard

end Corollary43


section Lemma45

open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **Facial cycles of a planar brace are chordless:**
If H is a brace (4 ≤ |U|) with a 2-connected SphereBipMap M and F is a facial cycle of M
of length 2*n, then any edge (u, w) of H with both u and w on F must be an edge of F
(i.e., their indices on F are adjacent mod 2*n)! -/
lemma face_chordless {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    (h2 : IsBip2Connected H) [Nonempty (U ⊕ W)]
    (F : M.F) (n : ℕ) (hn : 2 ≤ n) (d₀ : Dart H) (hd₀_face : M.faceOf d₀ = F)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀)
    (i₁ i₂ : ℕ) (hi1 : i₁ < i₂) (hi2 : i₂ < 2 * n)
    (hadj : BipAdj H ((M.φ^[i₁]) d₀).tail ((M.φ^[i₂]) d₀).tail) :
    i₂ = i₁ + 1 ∨ (i₁ = 0 ∧ i₂ = 2 * n - 1) := by
  classical
  by_contra hnot
  have hface_iter : ∀ m, M.faceOf ((M.φ^[m]) d₀) = F := fun m ↦ by
    induction m with | zero => exact hd₀_face | succ m ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have htail_inj : ∀ a b, a < 2 * n → b < 2 * n →
      ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M.φ^[a]) d₀ ≠ (M.φ^[b]) d₀ := by
      intro h
      rcases lt_or_gt_of_ne hne with hab | hba
      · apply hmin (b - a) (by omega) (by omega)
        apply (M.φ ^ a).injective
        change (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, h]
      · apply hmin (a - b) (by omega) (by omega)
        apply (M.φ ^ b).injective
        change (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, h.symm]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M h2 _ _ ((hface_iter a).trans (hface_iter b).symm) ht)
  -- There is a vertex strictly between i₁ and i₂ (at i₁ + 1) and a vertex strictly outside [i₁, i₂]
  have hgap1 : i₁ + 1 < i₂ := by omega
  have hgap2 : ∃ j_out < 2 * n, j_out < i₁ ∨ i₂ < j_out := by
    by_cases h0 : 0 < i₁
    · exact ⟨0, by omega, Or.inl h0⟩
    · refine ⟨2 * n - 1, by omega, Or.inr ?_⟩; omega
  obtain ⟨j_out, hj_out_lt, hj_out⟩ := hgap2
  let d₁ : Dart H := (M.φ^[i₁]) d₀
  let k : ℕ := i₂ - i₁
  let d₂ : Dart H := (M.φ^[k]) d₁
  have hd₂_eq : d₂ = (M.φ^[i₂]) d₀ := by
    dsimp [d₂, d₁, k]; rw [← Function.iterate_add_apply, show i₂ - i₁ + i₁ = i₂ by omega]
  have hk_pos : 0 < k := by omega
  have hd12_ne : d₁ ≠ d₂ := fun h ↦ by
    have := htail_inj i₁ i₂ (by omega) hi2 (congrArg Dart.tail (h.trans hd₂_eq))
    omega
  have hface12 : M.faceOf d₁ = M.faceOf d₂ := (hface_iter i₁).trans (by rw [hd₂_eq, hface_iter i₂])
  have hk_min : ∀ i < k, 0 < i → (M.φ^[i]) d₁ ≠ d₁ ∧ (M.φ^[i]) d₁ ≠ d₂ := by
    intro i hi hi0
    have heq_d : (M.φ^[i]) d₁ = (M.φ^[i + i₁]) d₀ := by
      dsimp [d₁]; rw [← Function.iterate_add_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd (htail_inj (i + i₁) i₁ (by omega) (by omega) (congrArg Dart.tail (heq_d.symm.trans h))) (by omega)
    · exact absurd (htail_inj (i + i₁) i₂ (by omega) hi2 (congrArg Dart.tail (heq_d.symm.trans (h.trans hd₂_eq)))) (by omega)
  have hk_nodup : (faceSegList M d₁ k).Nodup := by
    rw [faceSegList, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    have ha_eq : (M.φ^[a]) d₁ = (M.φ^[a + i₁]) d₀ := by dsimp [d₁]; rw [← Function.iterate_add_apply]
    have hb_eq : (M.φ^[b]) d₁ = (M.φ^[b + i₁]) d₀ := by dsimp [d₁]; rw [← Function.iterate_add_apply]
    have := htail_inj (a + i₁) (b + i₁) (by omega) (by omega) (congrArg Dart.tail (ha_eq.symm.trans (heq.trans hb_eq)))
    omega
  obtain ⟨e, he_tail, he_head⟩ := hadj.toDart
  let B : Set (U ⊕ W) := {d₁.tail, d₂.tail}
  let xR : SphereMap.Edge H → ZMod 2 := Pi.single e.edge 1
  have hxR_bdry : bdryMap H xR = Pi.single d₁.tail (1 : ZMod 2) + Pi.single d₂.tail 1 := by
    have hbdry_dart : ∀ d : Dart H, bdryMap H (Pi.single d.edge (1 : ZMod 2)) =
        Pi.single d.tail 1 + Pi.single d.head 1 := by
      intro d; rcases d with ⟨⟨⟨u, w⟩, b⟩, ha⟩
      rw [bdryMap_single]; cases b <;> simp [Dart.edge, Dart.tail, Dart.head, add_comm]
    dsimp [xR]; rw [hbdry_dart, he_tail, he_head, ← hd₂_eq]
  have hxR_supp : ∀ a : Dart H, a.tail ∉ B → xR a.edge = 0 := by
    intro a ha
    have hne : a.edge ≠ e.edge := fun h ↦ by
      rcases dart_edge_eq_tail_or_head h with ⟨ht, _⟩ | ⟨ht, _⟩
      · exact ha (Or.inl (ht.trans he_tail))
      · exact ha (Or.inr (ht.trans (he_head.trans (congrArg Dart.tail hd₂_eq.symm))))
    simp [xR, hne]
  let a₁ : Dart H := (M.φ^[1]) d₁
  let a₂ : Dart H := (M.φ^[j_out]) d₀
  have ha₁_mem : a₁ ∈ faceSegList M d₁ k := by
    simp only [faceSegList, List.mem_map, List.mem_range]; exact ⟨1, by omega, rfl⟩
  have ha₂_face : M.faceOf a₂ = M.faceOf d₁ := (hface_iter j_out).trans (hface_iter i₁).symm
  have ha₂_not : a₂ ∉ faceSegList M d₁ k := by
    simp only [faceSegList, List.mem_map, List.mem_range, not_exists, not_and]
    intro m hm heq
    have hm_eq : (M.φ^[m]) d₁ = (M.φ^[m + i₁]) d₀ := by dsimp [d₁]; rw [← Function.iterate_add_apply]
    have := htail_inj (m + i₁) j_out (by omega) hj_out_lt (congrArg Dart.tail (hm_eq.symm.trans heq))
    omega
  have ha₁_notB : a₁.tail ∉ B := by
    have ha1_eq : a₁ = (M.φ^[1 + i₁]) d₀ := by dsimp only [a₁, d₁]; rw [← Function.iterate_add_apply]
    rintro (h1 | h2')
    · exact absurd (htail_inj (1 + i₁) i₁ (by omega) (by omega) (congrArg Dart.tail ha1_eq.symm |>.trans h1)) (by omega)
    · exact absurd (htail_inj (1 + i₁) i₂ (by omega) hi2 (congrArg Dart.tail ha1_eq.symm |>.trans (h2'.trans (congrArg Dart.tail hd₂_eq)))) (by omega)
  have ha₂_notB : a₂.tail ∉ B := by
    rintro (h1 | h2')
    · exact absurd (htail_inj j_out i₁ hj_out_lt (by omega) h1) (by omega)
    · exact absurd (htail_inj j_out i₂ hj_out_lt hi2 (h2'.trans (congrArg Dart.tail hd₂_eq))) (by omega)
  exact SphereBipMap.no_crossing_paths_on_face M h2 d₁ d₂ hd12_ne hface12 k hk_pos rfl hk_min hk_nodup
    B (Or.inl rfl) (Or.inr rfl) xR hxR_bdry hxR_supp a₁ a₂ ha₁_mem ha₂_face ha₂_not
    a₁.tail a₂.tail (Or.inl rfl) ha₁_notB (Or.inl rfl) ha₂_notB
    (isBrace_no_two_cut hbr h4 d₁.tail d₂.tail a₁.tail a₂.tail ha₁_notB ha₂_notB)

/-- **Cyclic order on the merged face none of M_U = M.deleteU v₁:**
Given a facial cycle F of length 2*n starting at d₀ = Dart.rev d_{m-1} (tail = wC 0, head = v₁),
and darts d_r := (M.σ^[r]) (M.φ d₀) around v₁ for 0 ≤ r < m (with d_0 = M.φ d₀ on F, d_{m-1} = M.σ.symm d_0),
in M_U = M.deleteU v₁, starting at d_start_U = unemb (M.φ d_0) on face none (of period 2*N_U):
- For 0 ≤ s < 2*n - 2, (M_U.φ^[s]) d_start_U lifts (M.φ^[s + 2]) d₀
- At s = 2*n - 2, (M_U.φ^[2*n - 2]) d_start_U has tail = Sum.inr (wC 0)
- For 1 ≤ i < j < m - 1, there exist k_j < k_i with 2*n - 2 < k_j < k_i < 2*N_U such that
  ((M_U.φ^[k_j]) d_start_U).tail = Sum.inr w_j and ((M_U.φ^[k_i]) d_start_U).tail = Sum.inr w_i! -/
lemma deleteU_merged_face_order {H : BipGraph U W} (M : SphereBipMap H)
    (h2 : IsBip2Connected H) (v₁ : U) (h2_U : IsBip2Connected (deleteU H v₁))
    [Nonempty ({u : U // u ≠ v₁} ⊕ W)]
    (F : M.F) (n : ℕ) (hn : 2 ≤ n) (d₀ : Dart H) (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hd₀_head : d₀.head = Sum.inl v₁)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀)
    (m : ℕ) (hm : 3 ≤ m)
    (hσ_per : (M.σ^[m]) (M.φ d₀) = M.φ d₀)
    (hσ_min : ∀ r, 0 < r → r < m → (M.σ^[r]) (M.φ d₀) ≠ M.φ d₀)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j + 1 < m) :
    let M_U := CaseB2.SphereBipMap.deleteU M h2 v₁
    ∃ (N_U : ℕ) (hNU : 2 ≤ N_U) (d_start : Dart (deleteU H v₁))
      (hd_start_face : M_U.faceOf d_start = none),
      (M_U.φ^[2 * N_U]) d_start = d_start ∧
      (∀ s, 0 < s → s < 2 * N_U → (M_U.φ^[s]) d_start ≠ d_start) ∧
      (∀ s < 2 * n - 2, ((M_U.φ^[s]) d_start).1.1.1.1 = ((M.φ^[s + 2]) d₀).1.1.1 ∧
                         ((M_U.φ^[s]) d_start).1.1.2 = ((M.φ^[s + 2]) d₀).1.1.2 ∧
                         ((M_U.φ^[s]) d_start).1.2 = ((M.φ^[s + 2]) d₀).1.2) ∧
      ((M_U.φ^[2 * n - 2]) d_start).tail = Sum.inr d₀.1.1.2 ∧
      ∃ k_j k_i : ℕ, 2 * n - 2 < k_j ∧ k_j < k_i ∧ k_i < 2 * N_U ∧
        ((M_U.φ^[k_j]) d_start).tail = Sum.inr ((M.σ^[j]) (M.φ d₀)).1.1.2 ∧
        ((M_U.φ^[k_i]) d_start).tail = Sum.inr ((M.σ^[i]) (M.φ d₀)).1.1.2 := by
  classical
  haveI : Nonempty (U ⊕ W) := ⟨Sum.inl v₁⟩
  let M_U := CaseB2.SphereBipMap.deleteU M h2 v₁
  let emb : Dart (deleteU H v₁) → Dart H := fun d ↦ ⟨((d.1.1.1.1, d.1.1.2), d.1.2), d.2⟩
  have hemb_inj : Function.Injective emb := fun d₁ d₂ h ↦ by
    apply Subtype.ext; apply Prod.ext
    · apply Prod.ext
      · exact Subtype.ext (congrArg (fun x : Dart H ↦ x.1.1.1) h)
      · exact congrArg (fun x : Dart H ↦ x.1.1.2) h
    · exact congrArg (fun x : Dart H ↦ x.1.2) h
  let d_v : ℕ → Dart H := fun r ↦ (M.σ^[r]) (M.φ d₀)
  have hd_v_tail : ∀ r, (d_v r).tail = Sum.inl v₁ := fun r ↦ by
    induction r with
    | zero => dsimp [d_v]; rw [M.tail_φ, hd₀_head]
    | succ r ih => dsimp only [d_v]; rw [Function.iterate_succ_apply', M.tail_σ]; exact ih
  have hd_v_u : ∀ r, (d_v r).1.1.1 = v₁ := fun r ↦ by
    have ht := hd_v_tail r
    rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at ht; cases b <;> simp [Dart.tail] at ht; exact ht
  have hd_v_dir : ∀ r, (d_v r).dir = false := fun r ↦ by
    have ht := hd_v_tail r
    rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
  -- Helper: for any r, (M.φ (d_v r)).1.1.1 ≠ v₁
  have hφ_dv_ne : ∀ r, (M.φ (d_v r)).1.1.1 ≠ v₁ := by
    intro r heq
    have htail : (M.φ (d_v r)).tail = Sum.inr (d_v r).1.1.2 := by
      rw [M.tail_φ]
      have hd := hd_v_dir r; rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at hd; simp [Dart.dir] at hd; subst hd; rfl
    have hrev : M.φ (d_v r) = Dart.rev (d_v r) := by
      have hu := hd_v_u r; have hd := hd_v_dir r
      rcases h2' : M.φ (d_v r) with ⟨⟨⟨u2, w2⟩, b2⟩, ha2⟩
      rw [h2'] at heq htail
      rcases h1 : d_v r with ⟨⟨⟨u1, w1⟩, b1⟩, ha1⟩
      rw [h1] at hu hd htail
      dsimp only at hu heq; simp [Dart.dir] at hd; subst hu; subst heq; subst hd
      cases b2
      · simp [Dart.tail] at htail
      · simp only [Dart.tail, ↓reduceIte, Sum.inr.injEq] at htail; subst htail; rfl
    have hfix : M.σ (Dart.rev (d_v r)) = Dart.rev (d_v r) := hrev
    rcases h2.2.2.2 (d_v r).1.1.2 with ⟨u₁, u₂, hne12, ha1, ha2⟩
    obtain ⟨u', hu', hadj'⟩ : ∃ u', u' ≠ v₁ ∧ H.adj u' (d_v r).1.1.2 :=
      if h : u₁ = v₁ then ⟨u₂, fun h' ↦ hne12 (h.trans h'.symm), ha2⟩ else ⟨u₁, h, ha1⟩
    let a' : Dart H := ⟨((u', (d_v r).1.1.2), true), hadj'⟩
    have htail_rev : (Dart.rev (d_v r)).tail = a'.tail := by
      have hd := hd_v_dir r; rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [a', Dart.tail, Dart.rev, h]
    rcases M.σ_trans (Dart.rev (d_v r)) a' htail_rev with ⟨k, hk⟩
    have hiter : ∀ t, (M.σ^[t]) (Dart.rev (d_v r)) = Dart.rev (d_v r) := fun t ↦ by
      induction t with | zero => rfl | succ t ih => rw [Function.iterate_succ_apply', ih, hfix]
    rw [hiter k] at hk
    exact hu' ((congrArg (fun x : Dart H ↦ x.1.1.1) hk).symm.trans (hd_v_u r))
  let e_U : ℕ → Dart (deleteU H v₁) := fun r ↦
    ⟨((⟨(M.φ (d_v r)).1.1.1, hφ_dv_ne r⟩, (M.φ (d_v r)).1.1.2), (M.φ (d_v r)).1.2), (M.φ (d_v r)).2⟩
  have he_U_emb : ∀ r, emb (e_U r) = M.φ (d_v r) := fun _ ↦ rfl
  have he_U_tail : ∀ r, (e_U r).tail = Sum.inr (d_v r).1.1.2 := fun r ↦ by
    have ht : (M.φ (d_v r)).tail = Sum.inr (d_v r).1.1.2 := by
      rw [M.tail_φ]; have hd := hd_v_dir r; rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at hd; simp [Dart.dir] at hd; subst hd; rfl
    rcases h : M.φ (d_v r) with ⟨⟨⟨u, w⟩, b⟩, ha⟩
    rw [h] at ht; simp only [e_U, h]
    cases b <;> simp [Dart.tail] at ht ⊢; exact ht
  have he_U_face : ∀ r, M_U.faceOf (e_U r) = none := fun r ↦ by
    change (if _ : ∃ b : Dart H, b.tail = Sum.inl v₁ ∧ M.faceOf b = M.faceOf (M.φ (d_v r)) then none else _) = none
    rw [dif_pos ⟨d_v r, hd_v_tail r, (M.faceOf_φ (d_v r)).symm⟩]
  -- For any dart d' of M_U, characterize emb (M_U.φ d')
  have hMU_step_normal : ∀ d' : Dart (deleteU H v₁),
      (M.φ (emb d')).1.1.1 ≠ v₁ → emb (M_U.φ d') = M.φ (emb d') := by
    intro d' hne
    change emb (M_U.σ (Dart.rev d')) = M.σ (Dart.rev (emb d'))
    apply Subtype.ext
    dsimp only [M_U, CaseB2.SphereBipMap.deleteU, Equiv.coe_fn_mk, emb, Dart.rev]
    rw [dif_neg]
    exact hne
  have hMU_step_jump : ∀ d' : Dart (deleteU H v₁), ∀ r : ℕ,
      M.φ (emb d') = Dart.rev (d_v r) → M_U.φ d' = e_U r := by
    intro d' r hrev
    apply hemb_inj
    rw [he_U_emb]
    change emb (M_U.σ (Dart.rev d')) = M.σ (Dart.rev (d_v r))
    have hcond : (M.σ (Dart.rev (emb d'))).1.1.1 = v₁ := by
      change (M.φ (emb d')).1.1.1 = v₁; rw [hrev]; exact hd_v_u r
    apply Subtype.ext
    dsimp only [M_U, CaseB2.SphereBipMap.deleteU, Equiv.coe_fn_mk, emb, Dart.rev]
    rw [dif_pos]
    · change (M.σ (M.φ (emb d'))).1 = (M.σ (Dart.rev (d_v r))).1; rw [hrev]
    · exact hcond
  -- Note: d₀ = Dart.rev (d_v (m - 1))!
  have hd0_eq_rev : d₀ = Dart.rev (d_v (m - 1)) := by
    have h1 : M.σ (d_v (m - 1)) = M.φ d₀ := by
      dsimp only [d_v]; rw [← Function.iterate_succ_apply' M.σ, Nat.succ_eq_add_one, show m - 1 + 1 = m by omega, hσ_per]
    have h2' : M.σ (d_v (m - 1)) = M.σ (Dart.rev d₀) := h1
    have h3 : d_v (m - 1) = Dart.rev d₀ := M.σ.injective h2'
    rw [h3, Dart.rev_rev]
  -- Helper: for any r with 0 < r ≤ m, walking M_U.φ from e_U r hits e_U (r - 1) in L_r ≥ 1 steps
  -- while staying on face (M.faceOf (d_v r)) during 0 ≤ s < L_r!
  have hwalk_face : ∀ r, 0 < r → r ≤ m →
      ∃ L_r : ℕ, 0 < L_r ∧ (M_U.φ^[L_r]) (e_U r) = e_U (r - 1) ∧
        ∀ s < L_r, M.faceOf (emb ((M_U.φ^[s]) (e_U r))) = M.faceOf (d_v r) := by
    intro r hr0 hrm
    obtain ⟨n_r, hn_r, d_f, hd_f_face, _, hper_f, hmin_f, hsurj_f⟩ :=
      exists_face_cycle_data M h2 (M.faceOf (d_v r))
    -- Rotate d_f to start at M.φ (d_v r)
    obtain ⟨m0, hm0_lt, hm0_eq⟩ := hsurj_f (M.φ (d_v r)) (M.faceOf_φ (d_v r))
    have hper_r : (M.φ^[2 * n_r]) (M.φ (d_v r)) = M.φ (d_v r) := by
      rw [← hm0_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper_f]
    have hmin_r : ∀ t, 0 < t → t < 2 * n_r → (M.φ^[t]) (M.φ (d_v r)) ≠ M.φ (d_v r) := by
      intro t ht0 htlt h
      rw [← hm0_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at h
      exact hmin_f t ht0 htlt ((M.φ ^ m0).injective h)
    -- Dart.rev (d_v (r - 1)) is on the SAME face as d_v r, since M.φ (Dart.rev (d_v (r-1))) = d_v r!
    have hφ_rev_prev : M.φ (Dart.rev (d_v (r - 1))) = d_v r := by
      change M.σ (Dart.rev (Dart.rev (d_v (r - 1)))) = d_v r
      rw [Dart.rev_rev]; dsimp only [d_v]; rw [← Function.iterate_succ_apply' M.σ, Nat.succ_eq_add_one, show r - 1 + 1 = r by omega]
    -- So (M.φ^[2*n_r - 2]) (M.φ (d_v r)) = Dart.rev (d_v (r - 1))!
    have hhit : (M.φ^[2 * n_r - 2]) (M.φ (d_v r)) = Dart.rev (d_v (r - 1)) := by
      apply (M.φ ^ 2).injective
      change (M.φ^[2]) ((M.φ^[2 * n_r - 2]) (M.φ (d_v r))) = M.φ (M.φ (Dart.rev (d_v (r - 1))))
      rw [← Function.iterate_add_apply, show 2 + (2 * n_r - 2) = 2 * n_r by omega, hper_r, hφ_rev_prev]
    -- For 0 ≤ s < 2*n_r - 2, ((M.φ^[s]) (M.φ (d_v r))).1.1.1 ≠ v₁!
    have hne_v1 : ∀ s < 2 * n_r - 2, ((M.φ^[s]) (M.φ (d_v r))).1.1.1 ≠ v₁ := by
      intro s hs heq
      have hface_s : M.faceOf ((M.φ^[s]) (M.φ (d_v r))) = M.faceOf (d_v r) := by
        have hf : ∀ t, M.faceOf ((M.φ^[t]) (M.φ (d_v r))) = M.faceOf (d_v r) := fun t ↦ by
          induction t with
          | zero => exact M.faceOf_φ _
          | succ t ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
        exact hf s
      -- Either tail = Sum.inl v₁ (so it equals d_v r) or head = Sum.inl v₁ (so its φ has tail Sum.inl v₁, hence equals d_v r)
      rcases hds : (M.φ^[s]) (M.φ (d_v r)) with ⟨⟨⟨u', w'⟩, b'⟩, ha'⟩
      rw [hds] at heq; dsimp only at heq; subst heq
      cases b'
      · have htail_eq : ((M.φ^[s]) (M.φ (d_v r))).tail = (d_v r).tail := by
          rw [hds, hd_v_tail]; rfl
        have hdeq := CaseB2.SphereBipMap.face_simple_tail M h2 _ _ hface_s htail_eq
        -- Then (M.φ^[s + 1]) (M.φ (d_v r)) = M.φ (d_v r), contradicting hmin_r!
        exact hmin_r (s + 1) (by omega) (by omega) (by rw [Function.iterate_succ_apply', hdeq])
      · have htail_next : ((M.φ^[s + 1]) (M.φ (d_v r))).tail = (d_v r).tail := by
          rw [Function.iterate_succ_apply', M.tail_φ, hds, hd_v_tail]; rfl
        have hface_next : M.faceOf ((M.φ^[s + 1]) (M.φ (d_v r))) = M.faceOf (d_v r) := by
          rw [Function.iterate_succ_apply', M.faceOf_φ, hface_s]
        have hdeq := CaseB2.SphereBipMap.face_simple_tail M h2 _ _ hface_next htail_next
        exact hmin_r (s + 2) (by omega) (by omega) (by rw [Function.iterate_succ_apply', hdeq])
    have hiter_U : ∀ s < 2 * n_r - 2, emb ((M_U.φ^[s]) (e_U r)) = (M.φ^[s]) (M.φ (d_v r)) := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [Function.iterate_succ_apply', hMU_step_normal _ (by rw [ih (by omega), ← Function.iterate_succ_apply' M.φ]; exact hne_v1 (s + 1) hs),
          ih (by omega), ← Function.iterate_succ_apply' M.φ]
    refine ⟨2 * n_r - 2, by omega, ?_, ?_⟩
    · have hprev := hiter_U (2 * n_r - 3) (by omega)
      rw [show 2 * n_r - 2 = (2 * n_r - 3) + 1 by omega, Function.iterate_succ_apply']
      apply hMU_step_jump _ (r - 1)
      rw [hprev, ← Function.iterate_succ_apply' M.φ, Nat.succ_eq_add_one, show 2 * n_r - 3 + 1 = 2 * n_r - 2 by omega, hhit]
    · intro s hs; rw [hiter_U s hs]
      have hf : ∀ t, M.faceOf ((M.φ^[t]) (M.φ (d_v r))) = M.faceOf (d_v r) := fun t ↦ by
        induction t with
        | zero => exact M.faceOf_φ _
        | succ t ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
      exact hf s
  -- Also specialize face F (= M.faceOf (d_v 0) = M.faceOf (d_v m)) directly using n, d₀!
  have hdv_m : d_v m = d_v 0 := hσ_per
  have he_U_m : e_U m = e_U 0 := by apply hemb_inj; simp [he_U_emb, hdv_m]
  have hface_iter_d0 : ∀ t, M.faceOf ((M.φ^[t]) d₀) = F := fun t ↦ by
    induction t with | zero => exact hd₀_face | succ t ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hne_v1_F : ∀ s < 2 * n - 2, ((M.φ^[s + 2]) d₀).1.1.1 ≠ v₁ := by
    intro s hs heq
    rcases hds : (M.φ^[s + 2]) d₀ with ⟨⟨⟨u', w'⟩, b'⟩, ha'⟩
    rw [hds] at heq; dsimp only at heq; subst heq
    cases b'
    · have htail_eq : ((M.φ^[s + 2]) d₀).tail = (M.φ d₀).tail := by
        rw [hds, M.tail_φ, hd₀_head]; rfl
      have hdeq := CaseB2.SphereBipMap.face_simple_tail M h2 _ _
        ((hface_iter_d0 (s + 2)).trans (hface_iter_d0 1).symm) htail_eq
      apply hmin (s + 1) (by omega) (by omega)
      apply M.φ.injective; change M.φ ((M.φ^[s + 1]) d₀) = M.φ d₀
      rw [← Function.iterate_succ_apply' M.φ, Nat.succ_eq_add_one, show s + 1 + 1 = s + 2 by omega]; exact hdeq
    · have htail_next : ((M.φ^[s + 3]) d₀).tail = (M.φ d₀).tail := by
        rw [Function.iterate_succ_apply', M.tail_φ, hds, M.tail_φ, hd₀_head]; rfl
      have hdeq := CaseB2.SphereBipMap.face_simple_tail M h2 _ _
        ((hface_iter_d0 (s + 3)).trans (hface_iter_d0 1).symm) htail_next
      apply hmin (s + 2) (by omega) (by omega)
      apply M.φ.injective; change M.φ ((M.φ^[s + 2]) d₀) = M.φ d₀
      rw [← Function.iterate_succ_apply' M.φ, Nat.succ_eq_add_one, show s + 2 + 1 = s + 3 by omega]; exact hdeq
  have hiter_F : ∀ s < 2 * n - 2, emb ((M_U.φ^[s]) (e_U 0)) = (M.φ^[s + 2]) d₀ := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply',
        hMU_step_normal _ (by rw [ih (by omega), ← Function.iterate_succ_apply' M.φ]; exact hne_v1_F (s + 1) hs),
        ih (by omega), ← Function.iterate_succ_apply' M.φ]
  have hjump_F : (M_U.φ^[2 * n - 2]) (e_U 0) = e_U (m - 1) := by
    have hprev := hiter_F (2 * n - 3) (by omega)
    rw [show 2 * n - 2 = (2 * n - 3) + 1 by omega, Function.iterate_succ_apply']
    apply hMU_step_jump _ (m - 1)
    rw [hprev, ← Function.iterate_succ_apply' M.φ, Nat.succ_eq_add_one, show 2 * n - 3 + 2 + 1 = 2 * n by omega, hper, hd0_eq_rev]
  -- Now chain hwalk_face downwards from m - 1 to j, then j to i, then i to 0!
  have hchain : ∀ a b : ℕ, a ≤ b → b < m →
      ∃ L : ℕ, (a < b → 0 < L) ∧ (M_U.φ^[L]) (e_U b) = e_U a := by
    intro a b hab hbm
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact ⟨0, fun h ↦ absurd h (by omega), rfl⟩
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact ⟨0, fun h ↦ absurd h (by omega), rfl⟩
      · obtain ⟨L1, hL1_pos, hL1_eq, _⟩ := hwalk_face (b + 1) (by omega) (by omega)
        obtain ⟨L2, _, hL2_eq⟩ := ih (by omega) (by omega)
        refine ⟨L2 + L1, fun _ ↦ by omega, ?_⟩
        rw [Function.iterate_add_apply, hL1_eq, Nat.add_sub_cancel, hL2_eq]
  obtain ⟨L_mj, hL_mj_pos, hL_mj_eq⟩ := hchain j (m - 1) (by omega) (by omega)
  obtain ⟨L_ji, hL_ji_pos, hL_ji_eq⟩ := hchain i j (by omega) (by omega)
  obtain ⟨L_i0, hL_i0_pos, hL_i0_eq⟩ := hchain 0 i (by omega) (by omega)
  have hL_mj_p : 0 < L_mj := hL_mj_pos (by omega)
  have hL_ji_p : 0 < L_ji := hL_ji_pos (by omega)
  have hL_i0_p : 0 < L_i0 := hL_i0_pos (by omega)
  -- Get the true minimal period 2*N_U of face none in M_U, rotated to d_start = e_U 0!
  obtain ⟨N_U, hNU, d_raw, hd_raw_face, _, hper_raw, hmin_raw, hsurj_raw⟩ :=
    exists_face_cycle_data M_U h2_U none
  obtain ⟨mU, hmU_lt, hmU_eq⟩ := hsurj_raw (e_U 0) (he_U_face 0)
  have hper_U : (M_U.φ^[2 * N_U]) (e_U 0) = e_U 0 := by
    rw [← hmU_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper_raw]
  have hmin_U : ∀ s, 0 < s → s < 2 * N_U → (M_U.φ^[s]) (e_U 0) ≠ e_U 0 := by
    intro s hs0 hslt h
    rw [← hmU_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at h
    exact hmin_raw s hs0 hslt ((M_U.φ ^ mU).injective h)
  -- Show (2*n - 2) + L_mj + L_ji + L_i0 = 2 * N_U? Wait: we only need it to be ≤ 2 * N_U!
  -- Actually, e_U r for 0 ≤ r < m are pairwise distinct (because d_v r are pairwise distinct darts at v₁,
  -- hence have distinct W-endpoints in a simple BipGraph!), and the walk from e_U 0 around face none
  -- returns to e_U 0 at T := (2*n - 2) + L_mj + L_ji + L_i0; if T > 2*N_U, then e_U 0 would be visited
  -- strictly between 0 and T — impossible because we can also show each intermediate step is ≠ e_U 0!
  -- Even simpler: let's prove EVERY step s with 0 < s < T has (M_U.φ^[s]) (e_U 0) ≠ e_U 0!
  -- Wait: for 0 < s < 2*n - 2, emb ((M_U.φ^[s]) (e_U 0)) = (M.φ^[s+2]) d₀ ≠ (M.φ^[2]) d₀ = emb (e_U 0) by hmin!
  -- For s = 2*n - 2, it's e_U (m - 1) ≠ e_U 0 (since d_v (m-1) ≠ d_v 0).
  -- For steps in the chain from r down to r - 1 (1 ≤ r ≤ m - 1): their M.faceOf is M.faceOf (d_v r),
  -- which is ≠ F = M.faceOf (d_v 0) because M.face_simple_tail says each face has at most one dart with tail v₁!
  have hface_ne_F : ∀ r, 0 < r → r < m → M.faceOf (d_v r) ≠ F := by
    intro r hr0 hrm hfeq
    have hd_eq := CaseB2.SphereBipMap.face_simple_tail M h2 (d_v r) (d_v 0)
      (hfeq.trans (hface_iter_d0 1).symm) ((hd_v_tail r).trans (hd_v_tail 0).symm)
    exact hσ_min r hr0 hrm hd_eq
  -- Stronger hchain that also records non-equality with e_U 0 on [0, L)!
  have hchain_ne : ∀ a b : ℕ, a ≤ b → b < m →
      ∃ L : ℕ, (a < b → 0 < L) ∧ (M_U.φ^[L]) (e_U b) = e_U a ∧
        ∀ s < L, (M_U.φ^[s]) (e_U b) ≠ e_U 0 := by
    intro a b hab hbm
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact ⟨0, fun h ↦ absurd h (by omega), rfl, fun s hs ↦ by omega⟩
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact ⟨0, fun h ↦ absurd h (by omega), rfl, fun s hs ↦ by omega⟩
      · obtain ⟨L1, hL1_pos, hL1_eq, hL1_face⟩ := hwalk_face (b + 1) (by omega) (by omega)
        obtain ⟨L2, _, hL2_eq, hL2_ne⟩ := ih (by omega) (by omega)
        refine ⟨L2 + L1, fun _ ↦ by omega, ?_, ?_⟩
        · rw [Function.iterate_add_apply, hL1_eq, Nat.add_sub_cancel, hL2_eq]
        · intro s hs h0
          by_cases hs1 : s < L1
          · have hf1 := hL1_face s hs1
            rw [h0, he_U_emb] at hf1
            have hf0 : M.faceOf (M.φ (d_v 0)) = F := by rw [M.faceOf_φ]; exact hface_iter_d0 1
            exact hface_ne_F (b + 1) (by omega) hbm (hf1.symm.trans hf0)
          · apply hL2_ne (s - L1) (by omega)
            rw [show b = b + 1 - 1 from rfl, ← hL1_eq, ← Function.iterate_add_apply, show s - L1 + L1 = s by omega, h0]
  obtain ⟨L1, hL1_p, hL1_eq, hL1_ne⟩ := hchain_ne j (m - 1) (by omega) (by omega)
  obtain ⟨L2, hL2_p, hL2_eq, hL2_ne⟩ := hchain_ne i j (by omega) (by omega)
  obtain ⟨L3, hL3_p, hL3_eq, hL3_ne⟩ := hchain_ne 0 i (by omega) (by omega)
  have hL1_pos : 0 < L1 := hL1_p (by omega)
  have hL2_pos : 0 < L2 := hL2_p (by omega)
  have hL3_pos : 0 < L3 := hL3_p (by omega)
  let T : ℕ := (2 * n - 2) + L1 + L2 + L3
  have hT_no_hit : ∀ s, 0 < s → s < T → (M_U.φ^[s]) (e_U 0) ≠ e_U 0 := by
    intro s hs0 hsT h0
    by_cases h1 : s < 2 * n - 2
    · have he1 := hiter_F s h1
      rw [h0, he_U_emb] at he1
      apply hmin s hs0 (by omega)
      apply (M.φ ^ 2).injective
      change (M.φ^[2]) ((M.φ^[s]) d₀) = (M.φ^[2]) d₀
      rw [← Function.iterate_add_apply, show 2 + s = s + 2 by omega]; exact he1.symm
    · by_cases h2' : s < (2 * n - 2) + L1
      · apply hL1_ne (s - (2 * n - 2)) (by omega)
        rw [← hjump_F, ← Function.iterate_add_apply, show s - (2 * n - 2) + (2 * n - 2) = s by omega, h0]
      · by_cases h3' : s < (2 * n - 2) + L1 + L2
        · apply hL2_ne (s - ((2 * n - 2) + L1)) (by omega)
          rw [← hL1_eq, ← hjump_F, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
            show s - (2 * n - 2 + L1) + L1 + (2 * n - 2) = s by omega, h0]
        · apply hL3_ne (s - ((2 * n - 2) + L1 + L2)) (by omega)
          rw [← hL2_eq, ← hL1_eq, ← hjump_F, ← Function.iterate_add_apply,
            ← Function.iterate_add_apply, ← Function.iterate_add_apply,
            show s - (2 * n - 2 + L1 + L2) + L2 + L1 + (2 * n - 2) = s by omega, h0]
  have hT_le : T ≤ 2 * N_U := by
    by_contra hgt
    exact hT_no_hit (2 * N_U) (by omega) (by omega) hper_U
  refine ⟨N_U, hNU, e_U 0, he_U_face 0, hper_U, hmin_U, ?_, ?_,
    (2 * n - 2) + L1, (2 * n - 2) + L1 + L2, by omega, by omega, by omega, ?_, ?_⟩
  · intro s hs
    have h := hiter_F s hs
    exact ⟨congrArg (fun x : Dart H ↦ x.1.1.1) h,
      congrArg (fun x : Dart H ↦ x.1.1.2) h,
      congrArg (fun x : Dart H ↦ x.1.2) h⟩
  · rw [hjump_F, he_U_tail]
    congr 1
    have := congrArg (fun x : Dart H ↦ x.1.1.2) hd0_eq_rev
    exact this.symm
  · rw [Nat.add_comm (2 * n - 2) L1, Function.iterate_add_apply, hjump_F, hL1_eq, he_U_tail]
  · rw [Nat.add_comm ((2 * n - 2) + L1) L2, Function.iterate_add_apply,
      Nat.add_comm (2 * n - 2) L1, Function.iterate_add_apply, hjump_F, hL1_eq, hL2_eq, he_U_tail]

/-- Convert a DirPath P in H avoiding v₁ into a ZMod 2 edge-chain xR in deleteU H v₁
with boundary Pi.single (Sum.inr (pm P.head)) 1 + Pi.single (Sum.inl ⟨P.last, _⟩) 1
and supported solely on edges with both endpoints in {Sum.inl ⟨u, _⟩, Sum.inr (pm u) | u ∈ P.verts}! -/
lemma dirPath_to_delU_bdryVec {H : BipGraph U W} (v₁ : U)
    (pm : U ≃ W) (hpm : ∀ u : U, H.adj u (pm u))
    (P : DirPath H pm) (hP_ne : ∀ u ∈ P.verts, u ≠ v₁) :
    let B : Set ({u : U // u ≠ v₁} ⊕ W) :=
      { v | (∃ u ∈ P.verts, v = Sum.inr (pm u)) ∨
            (∃ (u : U) (hu : u ∈ P.verts), v = Sum.inl ⟨u, hP_ne u hu⟩) }
    ∃ xR : SphereMap.Edge (deleteU H v₁) → ZMod 2,
      bdryMap (deleteU H v₁) xR =
        Pi.single (Sum.inr (pm P.head)) (1 : ZMod 2) +
        Pi.single (Sum.inl ⟨P.last, hP_ne P.last (List.getLast_mem P.hne)⟩) 1 ∧
      ∀ a : Dart (deleteU H v₁), a.tail ∉ B → xR a.edge = 0 := by
  classical
  -- Prove by induction on lists L ≠ [] with hstep
  suffices hgen : ∀ (L : List U) (hne : L ≠ [])
      (hstep : ∀ i (hi : i + 1 < L.length), H.adj (L[i]'(by omega)) (pm (L[i + 1]'hi)))
      (hL_ne : ∀ u ∈ L, u ≠ v₁),
      let B : Set ({u : U // u ≠ v₁} ⊕ W) :=
        { v | (∃ u ∈ L, v = Sum.inr (pm u)) ∨
              (∃ (u : U) (hu : u ∈ L), v = Sum.inl ⟨u, hL_ne u hu⟩) }
      ∃ xR : SphereMap.Edge (deleteU H v₁) → ZMod 2,
        bdryMap (deleteU H v₁) xR =
          Pi.single (Sum.inr (pm (L.head hne))) (1 : ZMod 2) +
          Pi.single (Sum.inl ⟨L.getLast hne, hL_ne _ (List.getLast_mem hne)⟩) 1 ∧
        ∀ a : Dart (deleteU H v₁), a.tail ∉ B → xR a.edge = 0 by
    exact hgen P.verts P.hne P.hstep hP_ne
  intro L
  induction L with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
    intro hne hstep hL_ne
    cases rest with
    | nil =>
      let e : SphereMap.Edge (deleteU H v₁) := ⟨(⟨a, hL_ne a (by simp)⟩, pm a), hpm a⟩
      refine ⟨Pi.single e 1, ?_, ?_⟩
      · rw [bdryMap_single e, add_comm]; rfl
      · intro d hd
        have hne_e : d.edge ≠ e := fun h ↦ by
          rcases d with ⟨⟨⟨u', w'⟩, b'⟩, ha'⟩
          have hp := Prod.ext_iff.mp (congrArg Subtype.val h)
          dsimp [Dart.edge, e] at hp
          cases b'
          · exact hd (Or.inr ⟨a, by simp, by simp [Dart.tail, hp.1]⟩)
          · exact hd (Or.inl ⟨a, by simp, by simp [Dart.tail, hp.2]⟩)
        simp [hne_e]
    | cons b rest' =>
      have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
      have hstep' : ∀ i (hi : i + 1 < (b :: rest').length),
          H.adj ((b :: rest')[i]'(by omega)) (pm ((b :: rest')[i + 1]'hi)) := fun i hi ↦
        hstep (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have hL_ne' : ∀ u ∈ b :: rest', u ≠ v₁ := fun u hu ↦ hL_ne u (List.mem_cons_of_mem a hu)
      obtain ⟨xR', hbdry', hsupp'⟩ := ih hne' hstep' hL_ne'
      let e1 : SphereMap.Edge (deleteU H v₁) := ⟨(⟨a, hL_ne a (by simp)⟩, pm a), hpm a⟩
      let e2 : SphereMap.Edge (deleteU H v₁) := ⟨(⟨a, hL_ne a (by simp)⟩, pm b), hstep 0 (by simp)⟩
      refine ⟨xR' + Pi.single e1 1 + Pi.single e2 1, ?_, ?_⟩
      · rw [map_add, map_add, hbdry', bdryMap_single e1, bdryMap_single e2]
        ext v; simp only [Pi.add_apply, List.head_cons, List.getLast_cons hne']
        exact (by decide : ∀ x y z w : ZMod 2, (x + y) + (z + w) + (z + x) = w + y) _ _ _ _
      · intro d hd
        have hd' : d.tail ∉ { v | (∃ u ∈ b :: rest', v = Sum.inr (pm u)) ∨
              (∃ (u : U) (hu : u ∈ b :: rest'), v = Sum.inl ⟨u, hL_ne' u hu⟩) } := by
          rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
          · exact hd (Or.inl ⟨u, List.mem_cons_of_mem a hu, heq⟩)
          · exact hd (Or.inr ⟨u, List.mem_cons_of_mem a hu, heq⟩)
        have h0 : xR' d.edge = 0 := hsupp' d hd'
        have h1 : d.edge ≠ e1 := fun h ↦ by
          rcases d with ⟨⟨⟨u', w'⟩, b'⟩, ha'⟩
          have hp := Prod.ext_iff.mp (congrArg Subtype.val h)
          dsimp [Dart.edge, e1] at hp
          cases b'
          · exact hd (Or.inr ⟨a, by simp, by simp [Dart.tail, hp.1]⟩)
          · exact hd (Or.inl ⟨a, by simp, by simp [Dart.tail, hp.2]⟩)
        have h2' : d.edge ≠ e2 := fun h ↦ by
          rcases d with ⟨⟨⟨u', w'⟩, b'⟩, ha'⟩
          have hp := Prod.ext_iff.mp (congrArg Subtype.val h)
          dsimp [Dart.edge, e2] at hp
          cases b'
          · exact hd (Or.inr ⟨a, by simp, by simp [Dart.tail, hp.1]⟩)
          · exact hd (Or.inl ⟨b, by simp, by simp [Dart.tail, hp.2]⟩)
        simp [h0, h1, h2']

/-- Convert a DirPath P in H avoiding v₁ into a BipReachAvoiding (deleteU H v₁) B walk
from Sum.inr (pm P.head) to Sum.inl ⟨P.last, _⟩, assuming B avoids P's U- and W-vertices! -/
lemma dirPath_to_delU_reach {H : BipGraph U W} (v₁ : U)
    (pm : U ≃ W) (hpm : ∀ u : U, H.adj u (pm u))
    (P : DirPath H pm) (hP_ne : ∀ u ∈ P.verts, u ≠ v₁)
    (B : Set ({u : U // u ≠ v₁} ⊕ W))
    (hB_U : ∀ (u : U) (hu : u ∈ P.verts), Sum.inl ⟨u, hP_ne u hu⟩ ∉ B)
    (hB_W : ∀ u ∈ P.verts, Sum.inr (pm u) ∉ B) :
    BipReachAvoiding (deleteU H v₁) B (Sum.inr (pm P.head))
      (Sum.inl ⟨P.last, hP_ne P.last (List.getLast_mem P.hne)⟩) := by
  suffices hgen : ∀ (L : List U) (hne : L ≠ [])
      (hstep : ∀ i (hi : i + 1 < L.length), H.adj (L[i]'(by omega)) (pm (L[i + 1]'hi)))
      (hL_ne : ∀ u ∈ L, u ≠ v₁)
      (hBU : ∀ (u : U) (hu : u ∈ L), Sum.inl ⟨u, hL_ne u hu⟩ ∉ B)
      (hBW : ∀ u ∈ L, Sum.inr (pm u) ∉ B),
      BipReachAvoiding (deleteU H v₁) B (Sum.inr (pm (L.head hne)))
        (Sum.inl ⟨L.getLast hne, hL_ne _ (List.getLast_mem hne)⟩) by
    exact hgen P.verts P.hne P.hstep hP_ne hB_U hB_W
  intro L
  induction L with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
    intro hne hstep hL_ne hBU hBW
    cases rest with
    | nil =>
      exact .stepW (.refl (hBW a (by simp))) (show (deleteU H v₁).adj ⟨a, hL_ne a (by simp)⟩ (pm a) from hpm a) (hBU a (by simp))
    | cons b rest' =>
      have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
      have hstep' : ∀ i (hi : i + 1 < (b :: rest').length),
          H.adj ((b :: rest')[i]'(by omega)) (pm ((b :: rest')[i + 1]'hi)) := fun i hi ↦
        hstep (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have hL_ne' : ∀ u ∈ b :: rest', u ≠ v₁ := fun u hu ↦ hL_ne u (List.mem_cons_of_mem a hu)
      have h1 : BipReachAvoiding (deleteU H v₁) B (Sum.inr (pm a)) (Sum.inr (pm b)) :=
        .stepU (.stepW (.refl (hBW a (by simp))) (show (deleteU H v₁).adj ⟨a, hL_ne a (by simp)⟩ (pm a) from hpm a) (hBU a (by simp)))
          (show (deleteU H v₁).adj ⟨a, hL_ne a (by simp)⟩ (pm b) from hstep 0 (by simp)) (hBW b (by simp))
      have h2 := ih hne' hstep' hL_ne'
        (fun u hu ↦ hBU u (List.mem_cons_of_mem a hu))
        (fun u hu ↦ hBW u (List.mem_cons_of_mem a hu))
      simpa [List.head_cons, List.getLast_cons hne'] using h1.trans h2


/-- Helper: truncate a DirPath P (whose head is not in S and whose last IS in S)
at its FIRST vertex in S, yielding a DirPath Q with Q.head = P.head, Q.last ∈ S,
all non-last vertices of Q not in S, and Q.verts ⊆ P.verts. -/
private lemma dirPath_truncate_first {H : BipGraph U W} {pm : U ≃ W}
    (P : DirPath H pm) (S : Set U) [DecidablePred (· ∈ S)]
    (hhead : P.head ∉ S) (hlast : P.last ∈ S) :
    ∃ Q : DirPath H pm,
      Q.head = P.head ∧ Q.last ∈ S ∧
      (∀ u ∈ Q.verts, u ∈ P.verts) ∧
      (∀ u ∈ Q.verts.dropLast, u ∉ S) := by
  classical
  have hex : ∃ idx : ℕ, ∃ hlt : idx < P.verts.length, P.verts[idx]'hlt ∈ S :=
    ⟨P.verts.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil P.hne) Nat.one_pos, by
      simpa [DirPath.last, List.getLast_eq_getElem] using hlast⟩
  let idx := Nat.find hex
  obtain ⟨hidx_lt, hidx_S⟩ := Nat.find_spec hex
  have hmin : ∀ k < idx, ∀ hlt : k < P.verts.length, P.verts[k]'hlt ∉ S := fun k hk hlt hm ↦
    Nat.find_min hex hk ⟨hlt, hm⟩
  let L := P.verts.take (idx + 1)
  have hL_len : L.length = idx + 1 := by simp [L, Nat.min_eq_left (by omega : idx + 1 ≤ P.verts.length)]
  have hL_ne : L ≠ [] := by intro h; rw [h] at hL_len; simp at hL_len
  have hL_nodup : L.Nodup := P.hnodup.sublist (List.take_sublist _ _)
  have hL_step : ∀ k (hk : k + 1 < L.length), H.adj (L[k]'(by omega)) (pm (L[k + 1]'hk)) := by
    intro k hk
    have hk' : k + 1 < P.verts.length := by omega
    simpa [L, List.getElem_take] using P.hstep k hk'
  let Q : DirPath H pm := { verts := L, hne := hL_ne, hnodup := hL_nodup, hstep := hL_step }
  refine ⟨Q, ?_, ?_, fun u hu ↦ List.mem_of_mem_take hu, ?_⟩
  · simp [Q, DirPath.head, L, List.head_take]
  · simp only [Q, DirPath.last, List.getLast_eq_getElem, hL_len, Nat.add_sub_cancel, L, List.getElem_take]
    exact hidx_S
  · intro u hu
    rw [List.mem_iff_getElem] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    have hdl_len : Q.verts.dropLast.length = idx := by simp [Q, hL_len]
    have hk_idx : k < idx := by omega
    have hk_P : k < P.verts.length := by omega
    have heq : Q.verts.dropLast[k]'hk = P.verts[k]'hk_P := by
      simp [Q, L, List.getElem_dropLast, List.getElem_take]
    rw [heq]; exact hmin k hk_idx hk_P

/-- Helper: splice a prefix of P up to vertex x ∈ P.verts with a list R_verts starting at x
and ending at y, assuming R_verts.tail is disjoint from P.verts and y ∉ P.verts ∪ R_verts. -/
private lemma dirPath_splice_append {H : BipGraph U W} {pm : U ≃ W}
    (P : DirPath H pm) (x : U) (hxP : x ∈ P.verts)
    (R_verts : List U) (hR_ne : R_verts ≠ []) (hR_nodup : R_verts.Nodup)
    (hR_head : R_verts.head hR_ne = x)
    (hR_step : ∀ k (hk : k + 1 < R_verts.length), H.adj (R_verts[k]'(by omega)) (pm (R_verts[k + 1]'hk)))
    (hdisj : ∀ u ∈ R_verts.tail, u ∉ P.verts)
    (y : U) (hy_adj : H.adj (R_verts.getLast hR_ne) (pm y))
    (hy_notP : y ∉ P.verts) (hy_notR : y ∉ R_verts) :
    ∃ Q : DirPath H pm,
      Q.head = P.head ∧ Q.last = y ∧
      (∀ u ∈ Q.verts.dropLast, u ∈ P.verts.take (P.verts.length) ∧ u ∈ P.verts ∨ u ∈ R_verts) ∧
      (∀ u ∈ Q.verts.dropLast, (u ∈ P.verts.dropLast ∨ u = x) ∨ u ∈ R_verts) := by
  classical
  obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp hxP
  let pref := P.verts.take (ix + 1)
  have hpref_len : pref.length = ix + 1 := by simp [pref, Nat.min_eq_left (by omega : ix + 1 ≤ P.verts.length)]
  have hpref_ne : pref ≠ [] := by intro h; rw [h] at hpref_len; simp at hpref_len
  let L := pref ++ R_verts.tail ++ [y]
  have hR_cons : R_verts = x :: R_verts.tail := by
    cases R_verts with
    | nil => exact absurd rfl hR_ne
    | cons a t => simp at hR_head; subst hR_head; rfl
  have hL_ne : L ≠ [] := by simp [L]
  have hL_nodup : L.Nodup := by
    have h1 : pref.Nodup := P.hnodup.sublist (List.take_sublist _ _)
    have h2 : R_verts.tail.Nodup := hR_nodup.sublist (List.tail_sublist _)
    have h12 : (pref ++ R_verts.tail).Nodup := List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab ↦ by
      subst hab; exact hdisj a hb (List.mem_of_mem_take ha)⟩
    refine List.nodup_append.mpr ⟨h12, List.nodup_singleton y, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb; subst hab
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact hy_notP (List.mem_of_mem_take ha1)
    · exact hy_notR (List.mem_of_mem_tail ha2)
  have hL_step : ∀ k (hk : k + 1 < L.length), H.adj (L[k]'(by omega)) (pm (L[k + 1]'hk)) := by
    intro k hk
    have hlen_L : L.length = (ix + 1) + R_verts.tail.length + 1 := by simp [L, hpref_len]; omega
    have hlen_R : R_verts.length = R_verts.tail.length + 1 := by
      cases R_verts with | nil => exact absurd rfl hR_ne | cons _ _ => simp
    have hR_tail_get : ∀ (m : ℕ) (hm : m < R_verts.tail.length),
        R_verts.tail[m]'hm = R_verts[m + 1]'(by omega) := fun m hm ↦ by simp [List.getElem_tail]
    have hR_0 : R_verts[0]'(by omega) = x := by
      rw [← List.head_eq_getElem_zero hR_ne]; exact hR_head
    by_cases hk1 : k + 1 < ix + 1
    · have ha : L[k]'(by omega) = P.verts[k]'(by omega) := by
        simp only [L, List.append_assoc]
        rw [List.getElem_append_left (by omega : k < pref.length)]
        simp [pref, List.getElem_take]
      have hb : L[k + 1]'hk = P.verts[k + 1]'(by omega) := by
        simp only [L, List.append_assoc]
        rw [List.getElem_append_left (by omega : k + 1 < pref.length)]
        simp [pref, List.getElem_take]
      rw [ha, hb]; exact P.hstep k (by omega)
    · by_cases hk2 : k + 1 = ix + 1
      · have hk_eq : k = ix := by omega
        have ha : L[k]'(by omega) = x := by
          simp only [L, List.append_assoc]
          rw [List.getElem_append_left (by omega : k < pref.length)]
          simp [pref, List.getElem_take, hk_eq, hix_eq]
        by_cases htail_empty : R_verts.tail = []
        · have hR_single : R_verts = [x] := by rw [hR_cons, htail_empty]
          have hb : L[k + 1]'hk = y := by
            simp only [L, htail_empty, List.append_nil]
            rw [List.getElem_append_right (by omega : pref.length ≤ k + 1)]
            simp [hpref_len, hk2]
          rw [ha, hb]
          have hlast_R : R_verts.getLast hR_ne = x := by simp [hR_single]
          rwa [hlast_R] at hy_adj
        · have htail_pos : 0 < R_verts.tail.length := List.length_pos_of_ne_nil htail_empty
          have hb : L[k + 1]'hk = R_verts[1]'(by omega) := by
            have h1 : L[k + 1]'hk = (R_verts.tail ++ [y])[0]'(by simp) := by
              simp only [L, List.append_assoc]
              rw [List.getElem_append_right (by omega : pref.length ≤ k + 1)]
              congr 1; omega
            rw [h1, List.getElem_append_left htail_pos, hR_tail_get 0 htail_pos]
          rw [ha, hb, ← hR_0]; exact hR_step 0 (by omega)
      · by_cases hk3 : k + 1 < (ix + 1) + R_verts.tail.length
        · have ha : L[k]'(by omega) = R_verts[k - ix]'(by omega) := by
            have h1 : L[k]'(by omega) = (R_verts.tail ++ [y])[k - (ix + 1)]'(by simp; omega) := by
              simp only [L, List.append_assoc]
              rw [List.getElem_append_right (by omega : pref.length ≤ k)]
              congr 1; omega
            rw [h1, List.getElem_append_left (by omega : k - (ix + 1) < R_verts.tail.length), hR_tail_get]
            congr 1; omega
          have hb : L[k + 1]'hk = R_verts[(k - ix) + 1]'(by omega) := by
            have h1 : L[k + 1]'hk = (R_verts.tail ++ [y])[k + 1 - (ix + 1)]'(by simp; omega) := by
              simp only [L, List.append_assoc]
              rw [List.getElem_append_right (by omega : pref.length ≤ k + 1)]
              congr 1; omega
            rw [h1, List.getElem_append_left (by omega : k + 1 - (ix + 1) < R_verts.tail.length), hR_tail_get]
            congr 1; omega
          rw [ha, hb]; exact hR_step (k - ix) (by omega)
        · have hk_last : k + 1 = (ix + 1) + R_verts.tail.length := by omega
          have htail_pos : 0 < R_verts.tail.length := by omega
          have ha : L[k]'(by omega) = R_verts.getLast hR_ne := by
            have h1 : L[k]'(by omega) = (R_verts.tail ++ [y])[k - (ix + 1)]'(by simp; omega) := by
              simp only [L, List.append_assoc]
              rw [List.getElem_append_right (by omega : pref.length ≤ k)]
              congr 1; omega
            rw [h1, List.getElem_append_left (by omega : k - (ix + 1) < R_verts.tail.length), hR_tail_get,
              List.getLast_eq_getElem]
            congr 1; omega
          have hb : L[k + 1]'hk = y := by
            simp only [L]
            rw [List.getElem_append_right (by simp [hpref_len]; omega)]
            simp [hpref_len, hk_last]
          rw [ha, hb]; exact hy_adj
  let Q : DirPath H pm := { verts := L, hne := hL_ne, hnodup := hL_nodup, hstep := hL_step }
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · simp [Q, DirPath.head, L, List.append_assoc, List.head_append_of_ne_nil hpref_ne, pref, List.head_take]
  · simp [Q, DirPath.last, L]
  · intro u hu
    have hdl : Q.verts.dropLast = pref ++ R_verts.tail := by simp [Q, L]
    rw [hdl, List.mem_append] at hu
    rcases hu with h1 | h2
    · exact Or.inl ⟨by simp [List.mem_of_mem_take h1], List.mem_of_mem_take h1⟩
    · exact Or.inr (List.mem_of_mem_tail h2)
  · intro u hu
    have hdl : Q.verts.dropLast = pref ++ R_verts.tail := by simp [Q, L]
    rw [hdl, List.mem_append] at hu
    rcases hu with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h1
      have hk_le : k ≤ ix := by rw [hpref_len] at hk; omega
      by_cases hkx : k = ix
      · left; right; simp [pref, List.getElem_take, hkx, hix_eq]
      · left; left
        have hk_dl : k < P.verts.dropLast.length := by simp; omega
        rw [List.mem_iff_getElem]
        exact ⟨k, hk_dl, by simp [pref, List.getElem_dropLast, List.getElem_take]⟩
    · exact Or.inr (List.mem_of_mem_tail h2)

/-- **McCuaig Lemma 45:**
In a planar brace H (4 ≤ |U|) with 2-connected SphereBipMap M, facial cycle F of length 2*n
starting at d₀ (dir = true, head = v₁), PM pm fitting F, index t with 1 ≤ t < n,
and two internal darts d_i, d_j at v₁ (1 ≤ i < j < m - 1 in M.σ order from M.φ d₀),
there exist q, p with 1 ≤ q ≤ t < p ≤ n and two vertex-disjoint DirPaths P₁ (from a_i to uF q)
and P₂ (from a_j to uF (p % n)) whose non-final vertices lie outside V(F)! -/
theorem mccuaig_lemma45 {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    (h2 : IsBip2Connected H) (v₁ : U) [Nonempty (U ⊕ W)]
    (F : M.F) (n : ℕ) (hn : 2 ≤ n) (d₀ : Dart H) (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hd₀_head : d₀.head = Sum.inl v₁)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀)
    (hsurj : ∀ d : Dart H, M.faceOf d = F → ∃ i < 2 * n, (M.φ^[i]) d₀ = d)
    (m : ℕ) (hm : 3 ≤ m)
    (hσ_per : (M.σ^[m]) (M.φ d₀) = M.φ d₀)
    (hσ_min : ∀ r, 0 < r → r < m → (M.σ^[r]) (M.φ d₀) ≠ M.φ d₀)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (hpm_face : ∀ r : Fin n, pm ((M.φ^[2 * r.val]) d₀).1.1.1 = ((M.φ^[2 * r.val]) d₀).1.1.2)
    (t : ℕ) (ht1 : 1 ≤ t) (htn : t < n)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j + 1 < m) :
    let uF : Fin n → U := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
    let w_i : W := ((M.σ^[i]) (M.φ d₀)).1.1.2
    let w_j : W := ((M.σ^[j]) (M.φ d₀)).1.1.2
    ∃ (q p : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (htp : t < p) (hpn : p ≤ n)
      (P₁ P₂ : DirPath H pm),
      P₁.head = pm.symm w_i ∧ P₁.last = uF ⟨q, by omega⟩ ∧
      P₂.head = pm.symm w_j ∧ P₂.last = uF ⟨p % n, Nat.mod_lt _ (by omega)⟩ ∧
      (∀ u ∈ P₁.verts.dropLast, ∀ r : Fin n, u ≠ uF r) ∧
      (∀ u ∈ P₂.verts.dropLast, ∀ r : Fin n, u ≠ uF r) ∧
      (∀ u ∈ P₁.verts.dropLast, u ∉ P₂.verts.dropLast) := by
  classical
  let uF : Fin n → U := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → W := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  let d_v : ℕ → Dart H := fun r ↦ (M.σ^[r]) (M.φ d₀)
  let w_i : W := (d_v i).1.1.2
  let w_j : W := (d_v j).1.1.2
  let a_i : U := pm.symm w_i
  let a_j : U := pm.symm w_j
  let VF : Set (U ⊕ W) := { v | ∃ s < 2 * n, v = ((M.φ^[s]) d₀).tail }
  have hVF_def : ∀ v, v ∈ VF ↔ ∃ s < 2 * n, v = ((M.φ^[s]) d₀).tail := fun _ ↦ Iff.rfl
  have hface_iter : ∀ s, M.faceOf ((M.φ^[s]) d₀) = F := fun s ↦ by
    induction s with | zero => exact hd₀_face | succ s ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have htail_inj : ∀ a b, a < 2 * n → b < 2 * n →
      ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M.φ^[a]) d₀ ≠ (M.φ^[b]) d₀ := by
      intro h
      rcases lt_or_gt_of_ne hne with hab | hba
      · apply hmin (b - a) (by omega) (by omega)
        apply (M.φ ^ a).injective; change (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, h]
      · apply hmin (a - b) (by omega) (by omega)
        apply (M.φ ^ b).injective; change (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, h.symm]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M h2 _ _ ((hface_iter a).trans (hface_iter b).symm) ht)
  have hdir_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).dir = true := fun r ↦ by
    rw [φ_iter_dir, hd₀_dir]; simp
  have htail_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).tail = Sum.inr (wF r) := fun r ↦ by
    have hd := hdir_even r; rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.tail, wF, h]
  have htail_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := fun r ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ]
    have hd := hdir_even r; rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.head, uF, h]
  have huF_0 : uF ⟨0, by omega⟩ = v₁ := by
    have hd := hd₀_dir; rcases h : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd hd₀_head; simp [Dart.dir] at hd; subst hd
    simp [Dart.head] at hd₀_head; simp [uF, h, hd₀_head]
  have huF_inj : Function.Injective uF := fun r₁ r₂ h ↦ by
    have := htail_inj (2 * r₁.val + 1) (2 * r₂.val + 1) (by omega) (by omega) (by rw [htail_odd, htail_odd, h])
    exact Fin.ext (by omega)
  have hwF_inj : Function.Injective wF := fun r₁ r₂ h ↦ by
    have := htail_inj (2 * r₁.val) (2 * r₂.val) (by omega) (by omega) (by rw [htail_even, htail_even, h])
    exact Fin.ext (by omega)
  have huF_mem : ∀ u : U, Sum.inl u ∈ VF ↔ ∃ r : Fin n, uF r = u := by
    intro u; rw [hVF_def]; constructor
    · rintro ⟨s, hslt, hs⟩
      by_cases hev : s % 2 = 0
      · have h1 := htail_even ⟨s / 2, by omega⟩; rw [show 2 * (s / 2) = s by omega] at h1
        rw [h1] at hs; exact absurd hs (by simp)
      · refine ⟨⟨s / 2, by omega⟩, ?_⟩
        have h1 := htail_odd ⟨s / 2, by omega⟩; rw [show 2 * (s / 2) + 1 = s by omega] at h1
        rw [h1] at hs; exact (Sum.inl.inj hs).symm
    · rintro ⟨r, rfl⟩; exact ⟨2 * r.val + 1, by omega, (htail_odd r).symm⟩
  have hwF_mem : ∀ w : W, Sum.inr w ∈ VF ↔ ∃ r : Fin n, wF r = w := by
    intro w; rw [hVF_def]; constructor
    · rintro ⟨s, hslt, hs⟩
      by_cases hev : s % 2 = 0
      · refine ⟨⟨s / 2, by omega⟩, ?_⟩
        have h1 := htail_even ⟨s / 2, by omega⟩; rw [show 2 * (s / 2) = s by omega] at h1
        rw [h1] at hs; exact (Sum.inr.inj hs).symm
      · have h1 := htail_odd ⟨s / 2, by omega⟩; rw [show 2 * (s / 2) + 1 = s by omega] at h1
        rw [h1] at hs; exact absurd hs (by simp)
    · rintro ⟨r, rfl⟩; exact ⟨2 * r.val, by omega, (htail_even r).symm⟩
  have hdv_tail : ∀ r, (d_v r).tail = Sum.inl v₁ := fun r ↦ by
    induction r with
    | zero => change (M.φ d₀).tail = Sum.inl v₁; rw [M.tail_φ, hd₀_head]
    | succ r ih => dsimp only [d_v]; rw [Function.iterate_succ_apply', M.tail_σ]; exact ih
  have hdv_u : ∀ r, (d_v r).1.1.1 = v₁ := fun r ↦ by
    have ht := hdv_tail r; rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at ht; cases b <;> simp [Dart.tail] at ht; exact ht
  have hdv_dir : ∀ r, (d_v r).dir = false := fun r ↦ by
    have ht := hdv_tail r; rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
  have hdv_adj : ∀ r, H.adj v₁ (d_v r).1.1.2 := fun r ↦ hdv_u r ▸ (d_v r).2
  have hdv_w_inj : ∀ r₁ r₂, r₁ < m → r₂ < m → (d_v r₁).1.1.2 = (d_v r₂).1.1.2 → r₁ = r₂ := by
    intro r₁ r₂ hr1 hr2 hw
    have hdeq : d_v r₁ = d_v r₂ := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext ((hdv_u r₁).trans (hdv_u r₂).symm) hw
      · exact (hdv_dir r₁).trans (hdv_dir r₂).symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · apply hσ_min (r₂ - r₁) (by omega) (by omega)
      apply (M.σ ^ r₁).injective; change (M.σ^[r₁]) ((M.σ^[r₂ - r₁]) (M.φ d₀)) = (M.σ^[r₁]) (M.φ d₀)
      rw [← Function.iterate_add_apply, show r₁ + (r₂ - r₁) = r₂ by omega]; exact hdeq.symm
    · apply hσ_min (r₁ - r₂) (by omega) (by omega)
      apply (M.σ ^ r₂).injective; change (M.σ^[r₂]) ((M.σ^[r₁ - r₂]) (M.φ d₀)) = (M.σ^[r₂]) (M.φ d₀)
      rw [← Function.iterate_add_apply, show r₂ + (r₁ - r₂) = r₁ by omega]; exact hdeq
  have hd0_eq_rev : d₀ = Dart.rev (d_v (m - 1)) := by
    have h1 : M.σ (d_v (m - 1)) = M.φ d₀ := by
      dsimp only [d_v]; rw [← Function.iterate_succ_apply' M.σ, Nat.succ_eq_add_one, show m - 1 + 1 = m by omega, hσ_per]
    have h3 : d_v (m - 1) = Dart.rev d₀ := M.σ.injective h1
    rw [h3, Dart.rev_rev]
  have hwF_0_eq : wF ⟨0, by omega⟩ = (d_v (m - 1)).1.1.2 := by
    change d₀.1.1.2 = (Dart.rev (d_v (m - 1))).1.1.2
    exact congrArg (fun x : Dart H ↦ x.1.1.2) hd0_eq_rev
  have hwF_1_eq : wF ⟨1, by omega⟩ = (d_v 0).1.1.2 := by
    have h1 : ((M.φ^[2]) d₀).tail = Sum.inr (wF ⟨1, by omega⟩) := htail_even ⟨1, by omega⟩
    have h2' : ((M.φ^[2]) d₀).tail = (d_v 0).head := by
      change (M.φ (M.φ d₀)).tail = (M.φ d₀).head; exact M.tail_φ _
    have h3 : (d_v 0).head = Sum.inr (d_v 0).1.1.2 := by
      have hd := hdv_dir 0; rcases h : d_v 0 with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at hd; simp [Dart.dir] at hd; subst hd; rfl
    exact Sum.inr.inj (h1.symm.trans (h2'.trans h3))
  have hdv_notVF : ∀ r, 1 ≤ r → r + 1 < m → Sum.inr (d_v r).1.1.2 ∉ VF := by
    intro r hr1 hrm hmem
    obtain ⟨k, hk⟩ := (hwF_mem _).mp hmem
    by_cases hk0 : k.val = 0
    · have : (d_v r).1.1.2 = (d_v (m - 1)).1.1.2 := hk.symm.trans (by
        have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact hwF_0_eq)
      exact absurd (hdv_w_inj r (m - 1) (by omega) (by omega) this) (by omega)
    · by_cases hk1 : k.val = 1
      · have : (d_v r).1.1.2 = (d_v 0).1.1.2 := hk.symm.trans (by
          have : k = ⟨1, by omega⟩ := Fin.ext hk1; rw [this]; exact hwF_1_eq)
        exact absurd (hdv_w_inj r 0 (by omega) (by omega) this) (by omega)
      · have hadj_ch : BipAdj H ((M.φ^[1]) d₀).tail ((M.φ^[2 * k.val]) d₀).tail := by
          have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
          rw [h1, huF_0, htail_even k, hk]; exact hdv_adj r
        rcases face_chordless hbr h4 M h2 F n hn d₀ hd₀_face hper hmin 1 (2 * k.val) (by omega) (by omega) hadj_ch
          with h | ⟨h, _⟩ <;> omega
  have hwi_notVF : Sum.inr w_i ∉ VF := hdv_notVF i hi (by omega)
  have hwj_notVF : Sum.inr w_j ∉ VF := hdv_notVF j (by omega) hj
  have hai_notVF : Sum.inl a_i ∉ VF := fun h ↦ by
    obtain ⟨r, hr⟩ := (huF_mem _).mp h
    have : w_i = wF r := by rw [← pm.apply_symm_apply w_i]; change pm a_i = wF r; rw [← hr]; exact hpm_face r
    exact hwi_notVF ((hwF_mem _).mpr ⟨r, this.symm⟩)
  have haj_notVF : Sum.inl a_j ∉ VF := fun h ↦ by
    obtain ⟨r, hr⟩ := (huF_mem _).mp h
    have : w_j = wF r := by rw [← pm.apply_symm_apply w_j]; change pm a_j = wF r; rw [← hr]; exact hpm_face r
    exact hwj_notVF ((hwF_mem _).mpr ⟨r, this.symm⟩)
  have hai_ne_aj : a_i ≠ a_j := fun h ↦ by
    have : w_i = w_j := by rw [← pm.apply_symm_apply w_i, ← pm.apply_symm_apply w_j]; exact congrArg pm h
    exact absurd (hdv_w_inj i j (by omega) (by omega) this) (by omega)
  -- Build M_U and get merged face order
  have h2_U : IsBip2Connected (deleteU H v₁) := by
    have hsh_UW := strictHall_deleteUW_of_isBrace hbr h4 v₁ w_i
    have hU_UW : 3 ≤ Fintype.card {u : U // u ≠ v₁} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have h2_UW := isBip2Connected_of_strictHall hsh_UW (by omega)
    have hge3 : 3 ≤ (nbrW H {w_i}).card := by
      have h1 := (isBrace_dual hbr).2 {w_i} (Finset.singleton_nonempty _) (by rw [← hbr.1]; simp; omega)
      simpa [nbrW, BipGraph.dual] using h1
    have hge2 : 2 ≤ ((nbrW H {w_i}).erase v₁).card := by
      by_cases hm' : v₁ ∈ nbrW H {w_i}
      · rw [Finset.card_erase_of_mem hm']; omega
      · rw [Finset.erase_eq_of_notMem hm']; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < ((nbrW H {w_i}).erase v₁).card)
    exact isBip2Connected_of_deleteW h2_UW ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, ⟨b, (Finset.mem_erase.mp hb).1⟩,
      fun h ↦ hab (congrArg Subtype.val h),
      by change H.adj a w_i; simpa [nbrW] using (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2,
      by change H.adj b w_i; simpa [nbrW] using (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2⟩
  haveI : Nonempty ({u : U // u ≠ v₁} ⊕ W) := ⟨Sum.inr w_i⟩
  let M_U := CaseB2.SphereBipMap.deleteU M h2 v₁
  obtain ⟨N_U, hNU, d_start, hd_start_face, hper_U, hmin_U, hiter_U, htail_w0,
    k_j, k_i, hkj_gt, hkj_lt_ki, hki_lt, htail_kj, htail_ki⟩ :=
    deleteU_merged_face_order M h2 v₁ h2_U F n hn d₀ hd₀_face hd₀_dir hd₀_head hper hmin m hm hσ_per hσ_min i j hi hij hj
  have hface_iter_U : ∀ s, M_U.faceOf ((M_U.φ^[s]) d_start) = none := fun s ↦ by
    induction s with | zero => exact hd_start_face | succ s ih => rw [Function.iterate_succ_apply', M_U.faceOf_φ, ih]
  have htail_inj_U : ∀ a b, a < 2 * N_U → b < 2 * N_U →
      ((M_U.φ^[a]) d_start).tail = ((M_U.φ^[b]) d_start).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M_U.φ^[a]) d_start ≠ (M_U.φ^[b]) d_start := by
      intro h
      rcases lt_or_gt_of_ne hne with hab | hba
      · apply hmin_U (b - a) (by omega) (by omega)
        apply (M_U.φ ^ a).injective; change (M_U.φ^[a]) ((M_U.φ^[b - a]) d_start) = (M_U.φ^[a]) d_start
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, h]
      · apply hmin_U (a - b) (by omega) (by omega)
        apply (M_U.φ ^ b).injective; change (M_U.φ^[b]) ((M_U.φ^[a - b]) d_start) = (M_U.φ^[b]) d_start
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, h.symm]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M_U h2_U _ _ ((hface_iter_U a).trans (hface_iter_U b).symm) ht)
  have htail_U_0 : d_start.tail = Sum.inr (wF ⟨1, by omega⟩) := by
    have h0 := hiter_U 0 (by omega)
    simp only [Function.iterate_zero, id_eq, Nat.zero_add] at h0
    have ht := htail_even ⟨1, by omega⟩
    simp only [Nat.mul_one] at ht
    rcases h1 : d_start with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩
    rcases h2' : (M.φ^[2]) d₀ with ⟨⟨⟨u2, w2⟩, b2⟩, _⟩
    rw [h1, h2'] at h0; rw [h2'] at ht
    dsimp only at h0; rcases h0 with ⟨_, hw, hb⟩
    cases b2 <;> simp [Dart.tail] at ht
    subst hb; simp [Dart.tail, hw, ht]
  have htail_U_uF : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n),
      ∃ hu : uF ⟨r, hrn⟩ ≠ v₁,
        ((M_U.φ^[2 * r - 1]) d_start).tail = Sum.inl ⟨uF ⟨r, hrn⟩, hu⟩ := by
    intro r hr1 hrn
    have hu : uF ⟨r, hrn⟩ ≠ v₁ := fun h ↦ by
      have h0 : r = 0 := congrArg Fin.val (huF_inj (h.trans huF_0.symm)); omega
    refine ⟨hu, ?_⟩
    have h0 := hiter_U (2 * r - 1) (by omega)
    rw [show 2 * r - 1 + 2 = 2 * r + 1 by omega] at h0
    have ht := htail_odd ⟨r, hrn⟩
    rcases h1 : (M_U.φ^[2 * r - 1]) d_start with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩
    rcases h2' : (M.φ^[2 * r + 1]) d₀ with ⟨⟨⟨u2, w2⟩, b2⟩, _⟩
    rw [h1, h2'] at h0; rw [h2'] at ht
    dsimp only at h0; rcases h0 with ⟨hu', _, hb⟩
    cases b2 <;> simp [Dart.tail] at ht
    subst hb; simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq]
    exact Subtype.ext (hu'.trans ht)
  have hno_cross_MU : ∀ (P_bar : DirPath H pm) (hP_ne : ∀ u ∈ P_bar.verts, u ≠ v₁)
      (pos1 pos2 : ℕ) (h12 : pos1 < pos2) (h2lt : pos2 < 2 * N_U)
      (hpos1_tail : ((M_U.φ^[pos1]) d_start).tail = Sum.inl ⟨P_bar.last, hP_ne P_bar.last (List.getLast_mem P_bar.hne)⟩)
      (hpos2_tail : ((M_U.φ^[pos2]) d_start).tail = Sum.inr (pm P_bar.head))
      (posA posB : ℕ) (hA1 : pos1 < posA) (hA2 : posA < pos2)
      (hBlt : posB < 2 * N_U) (hBout : posB < pos1 ∨ pos2 < posB),
      let B_bar : Set ({u : U // u ≠ v₁} ⊕ W) :=
        { v | (∃ u ∈ P_bar.verts, v = Sum.inr (pm u)) ∨
              (∃ (u : U) (hu : u ∈ P_bar.verts), v = Sum.inl ⟨u, hP_ne u hu⟩) }
      ((M_U.φ^[posA]) d_start).tail ∉ B_bar →
      ((M_U.φ^[posB]) d_start).tail ∉ B_bar →
      ¬ BipReachAvoiding (deleteU H v₁) B_bar
          ((M_U.φ^[posA]) d_start).tail ((M_U.φ^[posB]) d_start).tail := by
    intro P_bar hP_ne pos1 pos2 h12 h2lt hpos1_tail hpos2_tail posA posB hA1 hA2 hBlt hBout B_bar hAnB hBnB hreach
    obtain ⟨xR, hxR_bdry, hxR_supp⟩ := dirPath_to_delU_bdryVec v₁ pm hpm P_bar hP_ne
    let d₁ := (M_U.φ^[pos1]) d_start
    let k := pos2 - pos1
    let d₂ := (M_U.φ^[k]) d₁
    have hd₂_eq : d₂ = (M_U.φ^[pos2]) d_start := by
      dsimp [d₂, d₁, k]; rw [← Function.iterate_add_apply, show pos2 - pos1 + pos1 = pos2 by omega]
    have hd12 : d₁ ≠ d₂ := fun h ↦
      absurd (htail_inj_U pos1 pos2 (by omega) h2lt (congrArg Dart.tail (h.trans hd₂_eq))) (by omega)
    have hface12 : M_U.faceOf d₁ = M_U.faceOf d₂ :=
      (hface_iter_U pos1).trans (by rw [hd₂_eq, hface_iter_U pos2])
    have hk_min : ∀ s < k, 0 < s → (M_U.φ^[s]) d₁ ≠ d₁ ∧ (M_U.φ^[s]) d₁ ≠ d₂ := by
      intro s hs hs0
      have hs_eq : (M_U.φ^[s]) d₁ = (M_U.φ^[s + pos1]) d_start := by dsimp [d₁]; rw [← Function.iterate_add_apply]
      refine ⟨fun h ↦ absurd (htail_inj_U (s + pos1) pos1 (by omega) (by omega) (congrArg Dart.tail (hs_eq.symm.trans h))) (by omega),
              fun h ↦ absurd (htail_inj_U (s + pos1) pos2 (by omega) h2lt (congrArg Dart.tail (hs_eq.symm.trans (h.trans hd₂_eq)))) (by omega)⟩
    have hk_nodup : (faceSegList M_U d₁ k).Nodup := by
      rw [faceSegList, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq; rw [List.mem_range] at ha hb
      have ha_eq : (M_U.φ^[a]) d₁ = (M_U.φ^[a + pos1]) d_start := by dsimp [d₁]; rw [← Function.iterate_add_apply]
      have hb_eq : (M_U.φ^[b]) d₁ = (M_U.φ^[b + pos1]) d_start := by dsimp [d₁]; rw [← Function.iterate_add_apply]
      have := htail_inj_U (a + pos1) (b + pos1) (by omega) (by omega) (congrArg Dart.tail (ha_eq.symm.trans (heq.trans hb_eq)))
      omega
    have hxR_bdry' : bdryMap (deleteU H v₁) xR = Pi.single d₁.tail (1 : ZMod 2) + Pi.single d₂.tail 1 := by
      rw [hxR_bdry, add_comm, ← hpos1_tail, ← hpos2_tail, ← hd₂_eq]
    let a₁ := (M_U.φ^[posA]) d_start
    let a₂ := (M_U.φ^[posB]) d_start
    have ha₁_mem : a₁ ∈ faceSegList M_U d₁ k := by
      simp only [faceSegList, List.mem_map, List.mem_range]
      refine ⟨posA - pos1, by omega, ?_⟩
      dsimp [d₁, a₁]; rw [← Function.iterate_add_apply, show posA - pos1 + pos1 = posA by omega]
    have ha₂_face : M_U.faceOf a₂ = M_U.faceOf d₁ := (hface_iter_U posB).trans (hface_iter_U pos1).symm
    have ha₂_not : a₂ ∉ faceSegList M_U d₁ k := by
      simp only [faceSegList, List.mem_map, List.mem_range, not_exists, not_and]
      intro s hs heq
      have hs_eq : (M_U.φ^[s]) d₁ = (M_U.φ^[s + pos1]) d_start := by dsimp [d₁]; rw [← Function.iterate_add_apply]
      have := htail_inj_U (s + pos1) posB (by omega) hBlt (congrArg Dart.tail (hs_eq.symm.trans heq))
      omega
    have hd1_B : d₁.tail ∈ B_bar := Or.inr ⟨P_bar.last, List.getLast_mem P_bar.hne, hpos1_tail⟩
    have hd2_B : d₂.tail ∈ B_bar := Or.inl ⟨P_bar.head, List.head_mem P_bar.hne, by rw [hd₂_eq, hpos2_tail]⟩
    exact SphereBipMap.no_crossing_paths_on_face M_U h2_U d₁ d₂ hd12 hface12 k (by omega) rfl hk_min hk_nodup
      B_bar hd1_B hd2_B xR hxR_bdry' hxR_supp a₁ a₂ ha₁_mem ha₂_face ha₂_not
      a₁.tail a₂.tail (Or.inl rfl) hAnB (Or.inl rfl) hBnB hreach
  -- Step 3: Two internally-disjoint DirPaths from a_i, a_j to uF t, truncated at VF!
  let SF : Set U := { u | Sum.inl u ∈ VF }
  have hai_notSF : a_i ∉ SF := hai_notVF
  have haj_notSF : a_j ∉ SF := haj_notVF
  have huFt_SF : uF ⟨t, htn⟩ ∈ SF := (huF_mem _).mpr ⟨⟨t, htn⟩, rfl⟩
  have hai_ne_t : a_i ≠ uF ⟨t, htn⟩ := fun h ↦ hai_notSF (h ▸ huFt_SF)
  have haj_ne_t : a_j ≠ uF ⟨t, htn⟩ := fun h ↦ haj_notSF (h ▸ huFt_SF)
  obtain ⟨P_raw, Q_raw, hPh, hPl, _, hQh, hQl, _, hPQ_disj⟩ :=
    exists_two_disjoint_dirPaths_in hbr pm a_i a_j (uF ⟨t, htn⟩) hai_ne_t haj_ne_t hai_ne_aj
  obtain ⟨P₁, hP1h, hP1l_SF, hP1_sub, hP1_dl⟩ :=
    dirPath_truncate_first P_raw SF (hPh ▸ hai_notSF) (hPl ▸ huFt_SF)
  obtain ⟨P₂, hP2h, hP2l_SF, hP2_sub, hP2_dl⟩ :=
    dirPath_truncate_first Q_raw SF (hQh ▸ haj_notSF) (hQl ▸ huFt_SF)
  rw [hPh] at hP1h; rw [hQh] at hP2h
  obtain ⟨r₁, hr1_eq⟩ := (huF_mem _).mp hP1l_SF
  obtain ⟨r₂, hr2_eq⟩ := (huF_mem _).mp hP2l_SF
  have hP1l_eq : P₁.last = uF r₁ := hr1_eq.symm
  have hP2l_eq : P₂.last = uF r₂ := hr2_eq.symm
  have hP12_dl_disj : ∀ u ∈ P₁.verts.dropLast, u ∉ P₂.verts.dropLast := fun u hu1 hu2 ↦ by
    have heq : u = uF ⟨t, htn⟩ := hPQ_disj u (hP1_sub u (List.mem_of_mem_dropLast hu1))
      (hP2_sub u (List.mem_of_mem_dropLast hu2))
    exact hP1_dl u hu1 (heq ▸ huFt_SF)
  have hP12_dl1_notP2 : ∀ u ∈ P₁.verts.dropLast, u ∉ P₂.verts := fun u hu1 hu2 ↦ by
    have heq : u = uF ⟨t, htn⟩ := hPQ_disj u (hP1_sub u (List.mem_of_mem_dropLast hu1)) (hP2_sub u hu2)
    exact hP1_dl u hu1 (heq ▸ huFt_SF)
  have hP12_dl2_notP1 : ∀ u ∈ P₂.verts.dropLast, u ∉ P₁.verts := fun u hu2 hu1 ↦ by
    have heq : u = uF ⟨t, htn⟩ := hPQ_disj u (hP1_sub u hu1) (hP2_sub u (List.mem_of_mem_dropLast hu2))
    exact hP2_dl u hu2 (heq ▸ huFt_SF)
  have hP1_dl_notF : ∀ u ∈ P₁.verts.dropLast, ∀ r : Fin n, u ≠ uF r := fun u hu r heq ↦
    hP1_dl u hu ((huF_mem _).mpr ⟨r, heq.symm⟩)
  have hP2_dl_notF : ∀ u ∈ P₂.verts.dropLast, ∀ r : Fin n, u ≠ uF r := fun u hu r heq ↦
    hP2_dl u hu ((huF_mem _).mpr ⟨r, heq.symm⟩)
  -- Helper: dropLast of P (when P.head ∉ SF, P.last = uF r) reaches wF r in deleteU H v₁!
  have hdl_reach_wF : ∀ (P : DirPath H pm) (r : Fin n) (hPh' : P.head ∉ SF) (hPl' : P.last = uF r)
      (hP_dl : ∀ u ∈ P.verts.dropLast, u ∉ SF) (B : Set ({u : U // u ≠ v₁} ⊕ W))
      (hBU : ∀ (u : U) (hu : u ∈ P.verts.dropLast),
        Sum.inl ⟨u, fun h ↦ hP_dl u hu (h ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)⟩ ∉ B)
      (hBW : ∀ u ∈ P.verts.dropLast, Sum.inr (pm u) ∉ B)
      (hwr : Sum.inr (wF r) ∉ B),
      BipReachAvoiding (deleteU H v₁) B (Sum.inr (pm P.head)) (Sum.inr (wF r)) := by
    intro P r hPh' hPl' hP_dl B hBU hBW hwr
    have hlen2 : 2 ≤ P.verts.length := by
      by_contra hlt
      have hlen1 : P.verts.length = 1 := by have := List.length_pos_of_ne_nil P.hne; omega
      have heq_hl : P.head = P.last := by
        simp [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem, hlen1]
      exact hPh' (heq_hl ▸ hPl' ▸ (huF_mem _).mpr ⟨r, rfl⟩)
    let L := P.verts.dropLast
    have hL_len : L.length = P.verts.length - 1 := by simp [L]
    have hL_ne : L ≠ [] := by intro h; rw [h] at hL_len; simp at hL_len; omega
    let P_dl : DirPath H pm :=
      { verts := L, hne := hL_ne, hnodup := P.hnodup.sublist (List.dropLast_sublist _),
        hstep := fun k hk ↦ by
          have hk' : k + 1 < P.verts.length := by omega
          simpa [L, List.getElem_dropLast] using P.hstep k hk' }
    have hPdl_head : P_dl.head = P.head := by
      simp [P_dl, DirPath.head, L, List.head_eq_getElem_zero, List.getElem_dropLast]
    have hPdl_ne : ∀ u ∈ P_dl.verts, u ≠ v₁ := fun u hu h ↦
      hP_dl u hu (h ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
    have hreach1 := dirPath_to_delU_reach v₁ pm hpm P_dl hPdl_ne B hBU hBW
    rw [hPdl_head] at hreach1
    have hadj_last : H.adj P_dl.last (wF r) := by
      have hstep_last := P.hstep (P.verts.length - 2) (by omega)
      have h1 : P.verts[P.verts.length - 2]'(by omega) = P_dl.last := by
        simp only [P_dl, DirPath.last, List.getLast_eq_getElem, L, hL_len, List.getElem_dropLast]
        congr 1
      have h2' : P.verts[P.verts.length - 2 + 1]'(by omega) = P.last := by
        simp only [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
      rw [h1, h2', hPl', hpm_face r] at hstep_last
      exact hstep_last
    exact .stepU hreach1 (show (deleteU H v₁).adj ⟨P_dl.last, _⟩ (wF r) from hadj_last) hwr
  -- Step 4: Prove r₁' ≤ r₂' where r' := if r = 0 then n else r!
  let r₁' : ℕ := if r₁.val = 0 then n else r₁.val
  let r₂' : ℕ := if r₂.val = 0 then n else r₂.val
  have hr1'_bounds : 1 ≤ r₁' ∧ r₁' ≤ n := by dsimp [r₁']; split_ifs <;> omega
  have hr2'_bounds : 1 ≤ r₂' ∧ r₂' ≤ n := by dsimp [r₂']; split_ifs <;> omega
  have hr1'_le_r2' : r₁' ≤ r₂' := by
    by_contra hgt
    have hr2'_lt_r1' : r₂' < r₁' := by omega
    have hr2_ne0 : r₂.val ≠ 0 := by dsimp [r₂'] at hr2'_lt_r1'; split_ifs at hr2'_lt_r1' <;> omega
    have hr2'_eq : r₂' = r₂.val := by dsimp [r₂']; rw [if_neg hr2_ne0]
    have hP2_ne : ∀ u ∈ P₂.verts, u ≠ v₁ := by
      intro u hu heq
      by_cases hlast : u = P₂.last
      · rw [hlast, hP2l_eq] at heq
        exact hr2_ne0 (congrArg Fin.val (huF_inj (heq.trans huF_0.symm)))
      · have hudl : u ∈ P₂.verts.dropLast := by
          rw [← List.dropLast_append_getLast P₂.hne, List.mem_append, List.mem_singleton] at hu
          exact hu.resolve_right hlast
        exact hP2_dl u hudl (heq ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
    obtain ⟨hu2, htail_r2⟩ := htail_U_uF r₂.val (by omega) r₂.2
    let B₂ : Set ({u : U // u ≠ v₁} ⊕ W) :=
      { v | (∃ u ∈ P₂.verts, v = Sum.inr (pm u)) ∨
            (∃ (u : U) (hu : u ∈ P₂.verts), v = Sum.inl ⟨u, hP2_ne u hu⟩) }
    have hP1dl_notB2_U : ∀ (u : U) (hu : u ∈ P₁.verts.dropLast),
        Sum.inl ⟨u, fun h ↦ hP1_dl u hu (h ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)⟩ ∉ B₂ := by
      intro u hu hmem
      rcases hmem with ⟨_, _, h⟩ | ⟨u', hu', h⟩
      · exact absurd h (by simp)
      · have heq : u = u' := congrArg Subtype.val (Sum.inl.inj h); exact hP12_dl1_notP2 u hu (heq ▸ hu')
    have hP1dl_notB2_W : ∀ u ∈ P₁.verts.dropLast, Sum.inr (pm u) ∉ B₂ := by
      intro u hu hmem
      rcases hmem with ⟨u', hu', h⟩ | ⟨_, _, h⟩
      · exact hP12_dl1_notP2 u hu (pm.injective (Sum.inr.inj h) ▸ hu')
      · exact absurd h (by simp)
    have hwi_notB2 : Sum.inr w_i ∉ B₂ := by
      rintro (⟨u', hu', h⟩ | ⟨_, _, h⟩)
      · have heq : a_i = u' := pm.injective (by rw [pm.apply_symm_apply]; exact Sum.inr.inj h)
        have hai_dl : a_i ∈ P₁.verts.dropLast := by
          have hlen2 : 2 ≤ P₁.verts.length := by
            by_contra hlt; have hlen1 : P₁.verts.length = 1 := by have := List.length_pos_of_ne_nil P₁.hne; omega
            have : P₁.head = P₁.last := by simp [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem, hlen1]
            exact hai_notSF (hP1h ▸ this ▸ hP1l_SF)
          rw [List.mem_iff_getElem]; refine ⟨0, by simp; omega, ?_⟩
          rw [List.getElem_dropLast, ← List.head_eq_getElem_zero P₁.hne]; exact hP1h
        exact hP12_dl1_notP2 a_i hai_dl (heq ▸ hu')
      · exact absurd h (by simp)
    have hwr1_notB2 : Sum.inr (wF r₁) ∉ B₂ := by
      rintro (⟨u', hu', h⟩ | ⟨_, _, h⟩)
      · have heq : u' = uF r₁ := pm.injective ((Sum.inr.inj h).symm.trans (hpm_face r₁).symm)
        by_cases hlast : u' = P₂.last
        · rw [hlast, hP2l_eq] at heq
          have : r₂ = r₁ := huF_inj heq
          dsimp only [r₁', r₂'] at hr2'_lt_r1'; rw [this] at hr2'_lt_r1'; exact lt_irrefl _ hr2'_lt_r1'
        · have hudl : u' ∈ P₂.verts.dropLast := by
            rw [← List.dropLast_append_getLast P₂.hne, List.mem_append, List.mem_singleton] at hu'
            exact hu'.resolve_right hlast
          exact hP2_dl u' hudl (heq ▸ (huF_mem _).mpr ⟨r₁, rfl⟩)
      · exact absurd h (by simp)
    have hreach_w1 : BipReachAvoiding (deleteU H v₁) B₂ (Sum.inr w_i) (Sum.inr (wF r₁)) := by
      have h1 := hdl_reach_wF P₁ r₁ (hP1h ▸ hai_notSF) hP1l_eq hP1_dl B₂ hP1dl_notB2_U hP1dl_notB2_W hwr1_notB2
      rwa [hP1h, pm.apply_symm_apply] at h1
    by_cases hr1_0 : r₁.val = 0
    · have hr1_fin : r₁ = ⟨0, by omega⟩ := Fin.ext hr1_0
      have hpos1_t : ((M_U.φ^[2 * r₂.val - 1]) d_start).tail =
          Sum.inl ⟨P₂.last, hP2_ne P₂.last (List.getLast_mem P₂.hne)⟩ := by
        rw [htail_r2]; congr 1; exact Subtype.ext hP2l_eq.symm
      have hpos2_t : ((M_U.φ^[k_j]) d_start).tail = Sum.inr (pm P₂.head) := by
        rw [htail_kj, hP2h, pm.apply_symm_apply]
      have htail_2n2 : ((M_U.φ^[2 * n - 2]) d_start).tail = Sum.inr (wF r₁) := by
        rw [htail_w0, hr1_fin]; rfl
      exact hno_cross_MU P₂ hP2_ne (2 * r₂.val - 1) k_j (by omega) (by omega) hpos1_t hpos2_t
        (2 * n - 2) k_i (by omega) (by omega) hki_lt (Or.inr hkj_lt_ki)
        (htail_2n2.symm ▸ hwr1_notB2) (htail_ki.symm ▸ hwi_notB2)
        (by rw [htail_2n2, htail_ki]; exact hreach_w1.symm)
    · have hr1'_eq : r₁' = r₁.val := by dsimp [r₁']; rw [if_neg hr1_0]
      obtain ⟨hu1, htail_r1⟩ := htail_U_uF r₁.val (by omega) r₁.2
      have hur1_notB2 : Sum.inl ⟨uF r₁, hu1⟩ ∉ B₂ := by
        rintro (⟨_, _, h⟩ | ⟨u', hu', h⟩)
        · exact absurd h (by simp)
        · have heq : u' = uF r₁ := (congrArg Subtype.val (Sum.inl.inj h)).symm
          by_cases hlast : u' = P₂.last
          · rw [hlast, hP2l_eq] at heq
            have : r₂ = r₁ := huF_inj heq
            dsimp only [r₁', r₂'] at hr2'_lt_r1'; rw [this] at hr2'_lt_r1'; exact lt_irrefl _ hr2'_lt_r1'
          · have hudl : u' ∈ P₂.verts.dropLast := by
              rw [← List.dropLast_append_getLast P₂.hne, List.mem_append, List.mem_singleton] at hu'
              exact hu'.resolve_right hlast
            exact hP2_dl u' hudl (heq ▸ (huF_mem _).mpr ⟨r₁, rfl⟩)
      have hreach_u1 : BipReachAvoiding (deleteU H v₁) B₂ (Sum.inr w_i) (Sum.inl ⟨uF r₁, hu1⟩) :=
        .stepW hreach_w1 (by change H.adj (uF r₁) (wF r₁); dsimp only [uF, wF]; rw [← hpm_face r₁]; exact hpm (uF r₁)) hur1_notB2
      have hpos1_t : ((M_U.φ^[2 * r₂.val - 1]) d_start).tail =
          Sum.inl ⟨P₂.last, hP2_ne P₂.last (List.getLast_mem P₂.hne)⟩ := by
        rw [htail_r2]; congr 1; exact Subtype.ext hP2l_eq.symm
      have hpos2_t : ((M_U.φ^[k_j]) d_start).tail = Sum.inr (pm P₂.head) := by
        rw [htail_kj, hP2h, pm.apply_symm_apply]
      exact hno_cross_MU P₂ hP2_ne (2 * r₂.val - 1) k_j (by omega) (by omega) hpos1_t hpos2_t
        (2 * r₁.val - 1) k_i (by omega) (by omega) hki_lt (Or.inr hkj_lt_ki)
        (htail_r1.symm ▸ hur1_notB2) (htail_ki.symm ▸ hwi_notB2)
        (by rw [htail_r1, htail_ki]; exact hreach_u1.symm)
  -- Step 5: Split on (r₁', r₂') relative to t!
  by_cases hcase1 : r₁' ≤ t ∧ t < r₂'
  · refine ⟨r₁', r₂', hr1'_bounds.1, hcase1.1, hcase1.2, hr2'_bounds.2, P₁, P₂, hP1h, ?_, hP2h, ?_,
      hP1_dl_notF, hP2_dl_notF, hP12_dl_disj⟩
    · rw [hP1l_eq]; congr 1; apply Fin.ext; dsimp [r₁'] at hcase1 ⊢; split_ifs at hcase1 ⊢ <;> omega
    · rw [hP2l_eq]; congr 1; apply Fin.ext; dsimp [r₂']; split_ifs with h0
      · rw [Nat.mod_self, h0]
      · rw [Nat.mod_eq_of_lt r₂.2]
  -- Prepare StrictHall on H' = H - VF and restricted matching pm'!
  let U' := {u : U // Sum.inl u ∉ VF}
  let W' := {w : W // Sum.inr w ∉ VF}
  let H' : BipGraph U' W' := { adj := fun u w ↦ H.adj u.1 w.1, decAdj := fun u w ↦ H.decAdj u.1 w.1 }
  have hsh' : StrictHall H' := strictHall_face_complement hbr h4 M h2 F n hn d₀ hd₀_face hd₀_dir hper hmin hsurj VF hVF_def
  have hpm_notVF : ∀ u : U', Sum.inr (pm u.1) ∉ VF := fun u hm ↦ by
    obtain ⟨r, hr⟩ := (hwF_mem _).mp hm
    have : u.1 = uF r := pm.injective (hr.symm.trans (hpm_face r).symm)
    exact u.2 (this ▸ (huF_mem _).mpr ⟨r, rfl⟩)
  have hpmsym_notVF : ∀ w : W', Sum.inl (pm.symm w.1) ∉ VF := fun w hm ↦ by
    obtain ⟨r, hr⟩ := (huF_mem _).mp hm
    have : w.1 = wF r := by rw [← pm.apply_symm_apply w.1, ← hr, hpm_face r]
    exact w.2 (this ▸ (hwF_mem _).mpr ⟨r, rfl⟩)
  let pm' : U' ≃ W' :=
    { toFun := fun u ↦ ⟨pm u.1, hpm_notVF u⟩
      invFun := fun w ↦ ⟨pm.symm w.1, hpmsym_notVF w⟩
      left_inv := fun u ↦ Subtype.ext (pm.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (pm.apply_symm_apply w.1) }
  have hpm' : ∀ u : U', H'.adj u (pm' u) := fun u ↦ hpm u.1
  -- Helper: any facial W-vertex wF k has a neighbor z ∈ U' (outside VF)!
  have hex_nbr_out : ∀ k : Fin n, ∃ z : U', H.adj z.1 (wF k) := by
    intro k
    have hge3 : 3 ≤ (nbrW H {wF k}).card := by
      have h1 := (isBrace_dual hbr).2 {wF k} (Finset.singleton_nonempty _) (by rw [← hbr.1]; simp; omega)
      simpa [nbrW, BipGraph.dual] using h1
    by_contra hno
    push Not at hno
    -- Every neighbor u of wF k must be in VF, and by face_chordless must be uF k or uF ((k - 1) mod n)!
    let u_prev : U := uF ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hsub : nbrW H {wF k} ⊆ {uF k, u_prev} := by
      intro u hu
      have hadj_uk : H.adj u (wF k) := by simpa [nbrW] using (Finset.mem_filter.mp hu).2
      have huVF : Sum.inl u ∈ VF := by
        by_contra hnot; exact hno ⟨u, hnot⟩ hadj_uk
      obtain ⟨r, rfl⟩ := (huF_mem u).mp huVF
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : r = k
      · exact Or.inl (congrArg uF h1)
      · right
        have hlt_or : 2 * k.val < 2 * r.val + 1 ∨ 2 * r.val + 1 < 2 * k.val := by omega
        rcases hlt_or with hlt | hlt
        · have hadj_ch : BipAdj H ((M.φ^[2 * k.val]) d₀).tail ((M.φ^[2 * r.val + 1]) d₀).tail := by
            rw [htail_even k, htail_odd r]; exact hadj_uk
          rcases face_chordless hbr h4 M h2 F n hn d₀ hd₀_face hper hmin (2 * k.val) (2 * r.val + 1) hlt (by omega) hadj_ch
            with h | ⟨hk0, hrn⟩
          · exact absurd (Fin.ext (by omega : r.val = k.val)) h1
          · congr 1; apply Fin.ext; dsimp only
            have hk_eq : k.val = 0 := by omega
            have hr_eq : r.val = n - 1 := by omega
            rw [hk_eq, hr_eq, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        · have hadj_ch : BipAdj H ((M.φ^[2 * r.val + 1]) d₀).tail ((M.φ^[2 * k.val]) d₀).tail := by
            rw [htail_odd r, htail_even k]; exact hadj_uk
          rcases face_chordless hbr h4 M h2 F n hn d₀ hd₀_face hper hmin (2 * r.val + 1) (2 * k.val) hlt (by omega) hadj_ch
            with h | ⟨h0, _⟩
          · congr 1; apply Fin.ext; dsimp only
            have hr_eq : r.val = k.val - 1 := by omega
            have hk_pos : 1 ≤ k.val := by omega
            rw [hr_eq, show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · omega
    have hcard := Finset.card_le_card hsub
    have hle2 : ({uF k, u_prev} : Finset U).card ≤ 2 := Finset.card_le_two
    omega
  -- Helper: find last index in R.verts (lifted to U) that belongs to P₁.verts ∪ P₂.verts
  have hlast_hit : ∀ (R : DirPath H' pm'), (R.head.1 ∈ P₁.verts ∨ R.head.1 ∈ P₂.verts) →
      ∃ (idx : ℕ) (hidx : idx < R.verts.length),
        ((R.verts[idx]'hidx).1 ∈ P₁.verts ∨ (R.verts[idx]'hidx).1 ∈ P₂.verts) ∧
        ∀ s (hs : s < R.verts.length), idx < s →
          (R.verts[s]'hs).1 ∉ P₁.verts ∧ (R.verts[s]'hs).1 ∉ P₂.verts := by
    intro R hhead_mem
    let S_idx := Finset.univ.filter (fun s : Fin R.verts.length ↦
      (R.verts[s.val]'s.2).1 ∈ P₁.verts ∨ (R.verts[s.val]'s.2).1 ∈ P₂.verts)
    have hne : S_idx.Nonempty := ⟨⟨0, List.length_pos_of_ne_nil R.hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [DirPath.head, List.head_eq_getElem_zero] using hhead_mem⟩⟩
    let mx := S_idx.max' hne
    refine ⟨mx.val, mx.2, (Finset.mem_filter.mp (Finset.max'_mem S_idx hne)).2, fun s hs hgt ↦ ?_⟩
    by_contra hnot; rw [not_and_or, not_not, not_not] at hnot
    have hmem : (⟨s, hs⟩ : Fin R.verts.length) ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle : s ≤ mx.val := Finset.le_max' S_idx ⟨s, hs⟩ hmem
    omega
  -- Now split Case 2 (r₂' ≤ t) vs Case 3 (t < r₁')!
  by_cases hcase2 : r₂' ≤ t
  · -- CASE 2: 1 ≤ r₁' ≤ r₂' ≤ t < n!
    have hr1_le_t : r₁' ≤ t := le_trans hr1'_le_r2' hcase2
    have hr2_ne0 : r₂.val ≠ 0 := by dsimp [r₂'] at hcase2; split_ifs at hcase2 <;> omega
    have hr2'_eq : r₂' = r₂.val := by dsimp [r₂']; rw [if_neg hr2_ne0]
    have hr1_ne0 : r₁.val ≠ 0 := by dsimp [r₁'] at hr1_le_t; split_ifs at hr1_le_t <;> omega
    have hr1'_eq : r₁' = r₁.val := by dsimp [r₁']; rw [if_neg hr1_ne0]
    obtain ⟨z_high, hz_adj⟩ := hex_nbr_out ⟨0, by omega⟩
    obtain ⟨R, hRh, hRl⟩ := exists_dirPath_of_strictHall hsh' pm' hpm' ⟨a_j, haj_notVF⟩ z_high
    have hRh_mem : R.head.1 ∈ P₂.verts := by rw [hRh]; dsimp; rw [← hP2h]; exact List.head_mem P₂.hne
    obtain ⟨idx, hidx, hidx_mem, hidx_max⟩ := hlast_hit R (Or.inr hRh_mem)
    let R_suf : List U := (R.verts.drop idx).map Subtype.val
    have hRsuf_len : R_suf.length = R.verts.length - idx := by simp [R_suf]
    have hRsuf_ne : R_suf ≠ [] := by intro h; rw [h] at hRsuf_len; simp at hRsuf_len; omega
    have hRsuf_nodup : R_suf.Nodup := (R.hnodup.sublist (List.drop_sublist _ _)).map Subtype.val_injective
    have hRsuf_head : R_suf.head hRsuf_ne = (R.verts[idx]'hidx).1 := by
      simp [R_suf, List.head_eq_getElem_zero]
    have hRsuf_last : R_suf.getLast hRsuf_ne = z_high.1 := by
      rw [List.getLast_eq_getElem]; simp only [R_suf, List.getElem_map, List.getElem_drop, hRsuf_len]
      have : idx + (R.verts.length - idx - 1) = R.verts.length - 1 := by omega
      simpa [this, DirPath.last, List.getLast_eq_getElem] using congrArg Subtype.val hRl
    have hRsuf_step : ∀ k (hk : k + 1 < R_suf.length), H.adj (R_suf[k]'(by omega)) (pm (R_suf[k + 1]'hk)) := by
      intro k hk
      simp only [R_suf, List.getElem_map, List.getElem_drop]
      have hk' : idx + k + 1 < R.verts.length := by omega
      have hs := R.hstep (idx + k) hk'
      change H.adj (R.verts[idx + k]'(by omega)).1 (pm (R.verts[idx + k + 1]'hk').1) at hs
      simpa [Nat.add_assoc] using hs
    have hRsuf_notF : ∀ u ∈ R_suf, Sum.inl u ∉ VF := by
      intro u hu; rw [List.mem_map] at hu; obtain ⟨u', _, rfl⟩ := hu; exact u'.2
    have hRsuf_tail_disj : ∀ u ∈ R_suf.tail, u ∉ P₁.verts ∧ u ∉ P₂.verts := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hk' : idx + (k + 1) < R.verts.length := by simp [R_suf] at hk; omega
      have heq : R_suf.tail[k]'hk = (R.verts[idx + (k + 1)]'hk').1 := by
        simp only [R_suf, List.getElem_tail, List.getElem_map, List.getElem_drop]
      rw [heq]; exact hidx_max (idx + (k + 1)) hk' (by omega)
    by_cases hx2 : (R.verts[idx]'hidx).1 ∈ P₂.verts
    · -- Subcase 2a: splice P₂ at x with R_suf ++ [v₁]!
      have hv1_notP2 : v₁ ∉ P₂.verts := by
        intro hv1
        by_cases hlast : v₁ = P₂.last
        · rw [hP2l_eq] at hlast
          exact hr2_ne0 (congrArg Fin.val (huF_inj (hlast.symm.trans huF_0.symm)))
        · have hdl : v₁ ∈ P₂.verts.dropLast := by
            rw [← List.dropLast_append_getLast P₂.hne, List.mem_append, List.mem_singleton] at hv1
            exact hv1.resolve_right hlast
          exact hP2_dl v₁ hdl ((huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
      have hv1_notR : v₁ ∉ R_suf := fun h ↦ hRsuf_notF v₁ h ((huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
      have hy_adj : H.adj (R_suf.getLast hRsuf_ne) (pm v₁) := by
        rw [hRsuf_last, ← huF_0, hpm_face ⟨0, by omega⟩]; exact hz_adj
      obtain ⟨P₂', hP2'h, hP2'l, _, hP2'dl⟩ := dirPath_splice_append P₂ (R.verts[idx]'hidx).1 hx2
        R_suf hRsuf_ne hRsuf_nodup hRsuf_head hRsuf_step (fun u hu ↦ (hRsuf_tail_disj u hu).2)
        v₁ hy_adj hv1_notP2 hv1_notR
      refine ⟨r₁', n, hr1'_bounds.1, hr1_le_t, htn, le_rfl, P₁, P₂', hP1h, ?_, hP2'h.trans hP2h, ?_,
        hP1_dl_notF, ?_, ?_⟩
      · rw [hP1l_eq]; congr 1; exact Fin.ext hr1'_eq.symm
      · rw [hP2'l, ← huF_0]; congr 1; apply Fin.ext; simp
      · intro u hu r heq
        rcases hP2'dl u hu with (h | h) | h
        · exact hP2_dl_notF u h r heq
        · exact (R.verts[idx]'hidx).2 (h ▸ heq ▸ (huF_mem _).mpr ⟨r, rfl⟩)
        · exact hRsuf_notF u h (heq ▸ (huF_mem _).mpr ⟨r, rfl⟩)
      · intro u hu1 hu2
        rcases hP2'dl u hu2 with (h | h) | h
        · exact hP12_dl_disj u hu1 h
        · exact hP12_dl1_notP2 u hu1 (h ▸ hx2)
        · by_cases heq : u = (R.verts[idx]'hidx).1
          · exact hP12_dl1_notP2 u hu1 (heq ▸ hx2)
          · have htail : u ∈ R_suf.tail := by
              cases hRs : R_suf with
              | nil => exact absurd hRs hRsuf_ne
              | cons a t =>
                rw [hRs, List.mem_cons] at h
                have ha : a = (R.verts[idx]'hidx).1 := by rw [← hRsuf_head]; simp [hRs]
                exact h.resolve_left (ha ▸ heq)
            exact (hRsuf_tail_disj u htail).1 (List.mem_of_mem_dropLast hu1)
    · -- Subcase 2b: x ∈ P₁.verts  P₂.verts → planarity contradiction via hno_cross_MU with barrier P₂!
      exfalso
      have hx1 : (R.verts[idx]'hidx).1 ∈ P₁.verts := hidx_mem.resolve_right hx2
      have hP2_ne : ∀ u ∈ P₂.verts, u ≠ v₁ := by
        intro u hu heq
        by_cases hlast : u = P₂.last
        · rw [hlast, hP2l_eq] at heq
          exact hr2_ne0 (congrArg Fin.val (huF_inj (heq.trans huF_0.symm)))
        · have hudl : u ∈ P₂.verts.dropLast := by
            rw [← List.dropLast_append_getLast P₂.hne, List.mem_append, List.mem_singleton] at hu
            exact hu.resolve_right hlast
          exact hP2_dl u hudl (heq ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
      let B₂ : Set ({u : U // u ≠ v₁} ⊕ W) :=
        { v | (∃ u ∈ P₂.verts, v = Sum.inr (pm u)) ∨
              (∃ (u : U) (hu : u ∈ P₂.verts), v = Sum.inl ⟨u, hP2_ne u hu⟩) }
      -- Splice prefix of P₁ to x with R_suf (all vertices ∉ P₂.verts and ∉ VF!), then step to wF 0!
      obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp hx1
      have hP1pref_ne : ∀ u ∈ P₁.verts.take (ix + 1), u ≠ v₁ := by
        intro u hu heq
        have hu1 : u ∈ P₁.verts := List.mem_of_mem_take hu
        by_cases hlast : u = P₁.last
        · rw [hlast, hP1l_eq] at heq
          exact hr1_ne0 (congrArg Fin.val (huF_inj (heq.trans huF_0.symm)))
        · have hudl : u ∈ P₁.verts.dropLast := by
            rw [← List.dropLast_append_getLast P₁.hne, List.mem_append, List.mem_singleton] at hu1
            exact hu1.resolve_right hlast
          exact hP1_dl u hudl (heq ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
      have hP1pref_notP2 : ∀ u ∈ P₁.verts.take (ix + 1), u ∉ P₂.verts := by
        intro u hu hu2
        by_cases hlast : u = P₁.last
        · -- u = P₁.last ∈ SF, so u = x is impossible since x ∉ SF; wait: ix < P₁.verts.length - 1!
          have hx_ne_last : (R.verts[idx]'hidx).1 ≠ P₁.last := fun h ↦
            (R.verts[idx]'hidx).2 (h ▸ hP1l_SF)
          have hix_lt_dl : ix + 1 < P₁.verts.length := by
            by_contra hge
            have : ix = P₁.verts.length - 1 := by omega
            apply hx_ne_last; rw [← hix_eq]; simp [DirPath.last, List.getLast_eq_getElem, this]
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
          have hk_len : k < P₁.verts.length - 1 := by
            rw [List.length_take, Nat.min_eq_left (by omega)] at hk; omega
          have hdl : P₁.verts[k]'(by omega) ∈ P₁.verts.dropLast := by
            rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_dropLast]⟩
          exact hP12_dl1_notP2 _ (by simpa [List.getElem_take] using hdl) hu2
        · have hu1 := List.mem_of_mem_take hu
          have hdl : u ∈ P₁.verts.dropLast := by
            rw [← List.dropLast_append_getLast P₁.hne, List.mem_append, List.mem_singleton] at hu1
            exact hu1.resolve_right hlast
          exact hP12_dl1_notP2 u hdl hu2
      have hRsuf_notP2 : ∀ u ∈ R_suf, u ∉ P₂.verts := by
        intro u hu
        by_cases heq : u = (R.verts[idx]'hidx).1
        · exact heq ▸ hx2
        · have htail : u ∈ R_suf.tail := by
            cases hRs : R_suf with
            | nil => exact absurd hRs hRsuf_ne
            | cons a t =>
              rw [hRs, List.mem_cons] at hu
              have ha : a = (R.verts[idx]'hidx).1 := by rw [← hRsuf_head]; simp [hRs]
              exact hu.resolve_left (ha ▸ heq)
          exact (hRsuf_tail_disj u htail).2
      have hP1pref_ne_nil : P₁.verts.take (ix + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : ix + 1 ≤ P₁.verts.length)] at this
      let P1_pref : DirPath H pm :=
        { verts := P₁.verts.take (ix + 1), hne := hP1pref_ne_nil,
          hnodup := P₁.hnodup.sublist (List.take_sublist _ _),
          hstep := fun k hk ↦ by
            have hk' : k + 1 < P₁.verts.length := by
              rw [List.length_take, Nat.min_eq_left (by omega)] at hk; omega
            simpa [List.getElem_take] using P₁.hstep k hk' }
      let R_dp : DirPath H pm :=
        { verts := R_suf, hne := hRsuf_ne, hnodup := hRsuf_nodup, hstep := hRsuf_step }
      have hRdp_ne : ∀ u ∈ R_dp.verts, u ≠ v₁ := fun u hu h ↦
        hRsuf_notF u hu (h ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
      have hreach1 : BipReachAvoiding (deleteU H v₁) B₂ (Sum.inr w_i)
          (Sum.inl ⟨(R.verts[idx]'hidx).1, hP1pref_ne _ (by
            rw [List.mem_iff_getElem]; exact ⟨ix, by simp [Nat.min_eq_left (by omega : ix + 1 ≤ P₁.verts.length)], by simp [List.getElem_take, hix_eq]⟩)⟩) := by
        have hr := dirPath_to_delU_reach v₁ pm hpm P1_pref hP1pref_ne B₂
          (fun u hu hmem ↦ by
            rcases hmem with ⟨_, _, h⟩ | ⟨u', hu', h⟩
            · exact absurd h (by simp)
            · have heq : u = u' := congrArg Subtype.val (Sum.inl.inj h); exact hP1pref_notP2 u hu (heq ▸ hu'))
          (fun u hu hmem ↦ by
            rcases hmem with ⟨u', hu', h⟩ | ⟨_, _, h⟩
            · exact hP1pref_notP2 u hu (pm.injective (Sum.inr.inj h) ▸ hu')
            · exact absurd h (by simp))
        have hh : P1_pref.head = a_i := by
          change (P₁.verts.take (ix + 1)).head _ = a_i
          rw [List.head_take]; exact hP1h
        have hl : P1_pref.last = (R.verts[idx]'hidx).1 := by
          simp [P1_pref, DirPath.last, List.getLast_eq_getElem, Nat.min_eq_left (by omega : ix + 1 ≤ P₁.verts.length), List.getElem_take, hix_eq]
        convert hr using 2
        · rw [hh]; exact (pm.apply_symm_apply w_i).symm
        · exact Subtype.ext hl.symm
      have hreach2 : BipReachAvoiding (deleteU H v₁) B₂ (Sum.inr (pm (R.verts[idx]'hidx).1))
          (Sum.inl ⟨z_high.1, hRdp_ne z_high.1 (hRsuf_last ▸ List.getLast_mem hRsuf_ne)⟩) := by
        have hr := dirPath_to_delU_reach v₁ pm hpm R_dp hRdp_ne B₂
          (fun u hu hmem ↦ by
            rcases hmem with ⟨_, _, h⟩ | ⟨u', hu', h⟩
            · exact absurd h (by simp)
            · have heq : u = u' := congrArg Subtype.val (Sum.inl.inj h); exact hRsuf_notP2 u hu (heq ▸ hu'))
          (fun u hu hmem ↦ by
            rcases hmem with ⟨u', hu', h⟩ | ⟨_, _, h⟩
            · exact hRsuf_notP2 u hu (pm.injective (Sum.inr.inj h) ▸ hu')
            · exact absurd h (by simp))
        simpa [R_dp, DirPath.head, DirPath.last, hRsuf_head, hRsuf_last] using hr
      have hreach_x_pmx : BipReachAvoiding (deleteU H v₁) B₂
          (Sum.inl ⟨(R.verts[idx]'hidx).1, hRdp_ne _ (hRsuf_head ▸ List.head_mem hRsuf_ne)⟩)
          (Sum.inr (pm (R.verts[idx]'hidx).1)) :=
        .stepU (.refl (fun hmem ↦ by
          rcases hmem with ⟨_, _, h⟩ | ⟨u', hu', h⟩
          · exact absurd h (by simp)
          · exact hx2 ((congrArg Subtype.val (Sum.inl.inj h)) ▸ hu')))
          (show (deleteU H v₁).adj ⟨(R.verts[idx]'hidx).1, _⟩ (pm (R.verts[idx]'hidx).1) from hpm _)
          (fun hmem ↦ by
            rcases hmem with ⟨u', hu', h⟩ | ⟨_, _, h⟩
            · exact hx2 (pm.injective (Sum.inr.inj h) ▸ hu')
            · exact absurd h (by simp))
      have hw0_notB2 : Sum.inr (wF ⟨0, by omega⟩) ∉ B₂ := by
        rintro (⟨u', hu', h⟩ | ⟨_, _, h⟩)
        · have heq : u' = v₁ := pm.injective ((Sum.inr.inj h).symm.trans ((hpm_face ⟨0, by omega⟩).symm.trans (congrArg pm huF_0)))
          exact hP2_ne u' hu' heq
        · exact absurd h (by simp)
      have hreach_all : BipReachAvoiding (deleteU H v₁) B₂ (Sum.inr w_i) (Sum.inr (wF ⟨0, by omega⟩)) :=
        .stepU (hreach1.trans (hreach_x_pmx.trans hreach2))
          (show (deleteU H v₁).adj ⟨z_high.1, _⟩ (wF ⟨0, by omega⟩) from hz_adj) hw0_notB2
      obtain ⟨hu2, htail_r2⟩ := htail_U_uF r₂.val (by omega) r₂.2
      have hpos1_t : ((M_U.φ^[2 * r₂.val - 1]) d_start).tail =
          Sum.inl ⟨P₂.last, hP2_ne P₂.last (List.getLast_mem P₂.hne)⟩ := by
        rw [htail_r2]; congr 1; exact Subtype.ext hP2l_eq.symm
      have hpos2_t : ((M_U.φ^[k_j]) d_start).tail = Sum.inr (pm P₂.head) := by
        rw [htail_kj, hP2h, pm.apply_symm_apply]
      have hwi_notB2 : Sum.inr w_i ∉ B₂ := hreach_all.symm.end_notMem
      exact hno_cross_MU P₂ hP2_ne (2 * r₂.val - 1) k_j (by omega) (by omega) hpos1_t hpos2_t
        (2 * n - 2) k_i (by omega) (by omega) hki_lt (Or.inr hkj_lt_ki)
        (htail_w0.symm ▸ hw0_notB2) (htail_ki.symm ▸ hwi_notB2)
        (by rw [htail_w0, htail_ki]; exact hreach_all.symm)
  · -- CASE 3: t < r₁' ≤ r₂' ≤ n! (Note: since r₁' < r₂' ≤ n — wait: could r₁' = r₂' > t?
    -- NO! If r₁ = r₂, then P₁.last = P₂.last ∈ P_raw ∩ Q_raw = {uF t}, so r₁ = r₂ = t, contradicting t < r₁'!)
    have hr1'_gt_t : t < r₁' := by omega
    have hr2'_gt_t : t < r₂' := by omega
    have hr1'_lt_r2' : r₁' < r₂' := by
      by_contra hge
      have heq' : r₁' = r₂' := by omega
      have heq_r : r₁ = r₂ := by
        apply Fin.ext; dsimp [r₁', r₂'] at heq'; split_ifs at heq' <;> omega
      have hsame : P₁.last = P₂.last := by rw [hP1l_eq, hP2l_eq, heq_r]
      have ht_eq : P₁.last = uF ⟨t, htn⟩ := hPQ_disj P₁.last
        (hP1_sub P₁.last (List.getLast_mem P₁.hne))
        (hP2_sub P₁.last (hsame ▸ List.getLast_mem P₂.hne))
      have hr1_t : r₁ = ⟨t, htn⟩ := huF_inj (hP1l_eq.symm.trans ht_eq)
      have : r₁' = t := by dsimp [r₁']; rw [hr1_t]; simp [show t ≠ 0 by omega]
      omega
    have hr1_ne0 : r₁.val ≠ 0 := by dsimp [r₁'] at hr1'_lt_r2'; split_ifs at hr1'_lt_r2' <;> omega
    have hr1'_eq : r₁' = r₁.val := by dsimp [r₁']; rw [if_neg hr1_ne0]
    obtain ⟨z_low, hz_adj⟩ := hex_nbr_out ⟨1, by omega⟩
    obtain ⟨R, hRh, hRl⟩ := exists_dirPath_of_strictHall hsh' pm' hpm' ⟨a_i, hai_notVF⟩ z_low
    have hRh_mem : R.head.1 ∈ P₁.verts := by rw [hRh]; dsimp; rw [← hP1h]; exact List.head_mem P₁.hne
    obtain ⟨idx, hidx, hidx_mem, hidx_max⟩ := hlast_hit R (Or.inl hRh_mem)
    let R_suf : List U := (R.verts.drop idx).map Subtype.val
    have hRsuf_len : R_suf.length = R.verts.length - idx := by simp [R_suf]
    have hRsuf_ne : R_suf ≠ [] := by intro h; rw [h] at hRsuf_len; simp at hRsuf_len; omega
    have hRsuf_nodup : R_suf.Nodup := (R.hnodup.sublist (List.drop_sublist _ _)).map Subtype.val_injective
    have hRsuf_head : R_suf.head hRsuf_ne = (R.verts[idx]'hidx).1 := by
      simp [R_suf, List.head_eq_getElem_zero]
    have hRsuf_last : R_suf.getLast hRsuf_ne = z_low.1 := by
      rw [List.getLast_eq_getElem]; simp only [R_suf, List.getElem_map, List.getElem_drop, hRsuf_len]
      have : idx + (R.verts.length - idx - 1) = R.verts.length - 1 := by omega
      simpa [this, DirPath.last, List.getLast_eq_getElem] using congrArg Subtype.val hRl
    have hRsuf_step : ∀ k (hk : k + 1 < R_suf.length), H.adj (R_suf[k]'(by omega)) (pm (R_suf[k + 1]'hk)) := by
      intro k hk
      simp only [R_suf, List.getElem_map, List.getElem_drop]
      have hk' : idx + k + 1 < R.verts.length := by omega
      have hs := R.hstep (idx + k) hk'
      change H.adj (R.verts[idx + k]'(by omega)).1 (pm (R.verts[idx + k + 1]'hk').1) at hs
      simpa [Nat.add_assoc] using hs
    have hRsuf_notF : ∀ u ∈ R_suf, Sum.inl u ∉ VF := by
      intro u hu; rw [List.mem_map] at hu; obtain ⟨u', _, rfl⟩ := hu; exact u'.2
    have hRsuf_tail_disj : ∀ u ∈ R_suf.tail, u ∉ P₁.verts ∧ u ∉ P₂.verts := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hk' : idx + (k + 1) < R.verts.length := by simp [R_suf] at hk; omega
      have heq : R_suf.tail[k]'hk = (R.verts[idx + (k + 1)]'hk').1 := by
        simp only [R_suf, List.getElem_tail, List.getElem_map, List.getElem_drop]
      rw [heq]; exact hidx_max (idx + (k + 1)) hk' (by omega)
    by_cases hx1 : (R.verts[idx]'hidx).1 ∈ P₁.verts
    · -- Subcase 3a: splice P₁ at x with R_suf ++ [uF 1]!
      have huF1_notP1 : uF ⟨1, by omega⟩ ∉ P₁.verts := by
        intro hmem
        by_cases hlast : uF ⟨1, by omega⟩ = P₁.last
        · rw [hP1l_eq] at hlast
          have h1 : 1 = r₁.val := congrArg Fin.val (huF_inj hlast); omega
        · have hdl : uF ⟨1, by omega⟩ ∈ P₁.verts.dropLast := by
            rw [← List.dropLast_append_getLast P₁.hne, List.mem_append, List.mem_singleton] at hmem
            exact hmem.resolve_right hlast
          exact hP1_dl _ hdl ((huF_mem _).mpr ⟨⟨1, by omega⟩, rfl⟩)
      have huF1_notR : uF ⟨1, by omega⟩ ∉ R_suf := fun h ↦
        hRsuf_notF _ h ((huF_mem _).mpr ⟨⟨1, by omega⟩, rfl⟩)
      have hy_adj : H.adj (R_suf.getLast hRsuf_ne) (pm (uF ⟨1, by omega⟩)) := by
        rw [hRsuf_last, hpm_face ⟨1, by omega⟩]; exact hz_adj
      obtain ⟨P₁', hP1'h, hP1'l, _, hP1'dl⟩ := dirPath_splice_append P₁ (R.verts[idx]'hidx).1 hx1
        R_suf hRsuf_ne hRsuf_nodup hRsuf_head hRsuf_step (fun u hu ↦ (hRsuf_tail_disj u hu).1)
        (uF ⟨1, by omega⟩) hy_adj huF1_notP1 huF1_notR
      refine ⟨1, r₂', le_rfl, ht1, hr2'_gt_t, hr2'_bounds.2, P₁', P₂, hP1'h.trans hP1h, hP1'l, hP2h, ?_,
        ?_, hP2_dl_notF, ?_⟩
      · rw [hP2l_eq]; congr 1; apply Fin.ext; dsimp [r₂']; split_ifs with h0
        · rw [Nat.mod_self, h0]
        · rw [Nat.mod_eq_of_lt r₂.2]
      · intro u hu r heq
        rcases hP1'dl u hu with (h | h) | h
        · exact hP1_dl_notF u h r heq
        · exact (R.verts[idx]'hidx).2 (h ▸ heq ▸ (huF_mem _).mpr ⟨r, rfl⟩)
        · exact hRsuf_notF u h (heq ▸ (huF_mem _).mpr ⟨r, rfl⟩)
      · intro u hu1 hu2
        rcases hP1'dl u hu1 with (h | h) | h
        · exact hP12_dl_disj u h hu2
        · exact hP12_dl2_notP1 u hu2 (h ▸ hx1)
        · by_cases heq : u = (R.verts[idx]'hidx).1
          · exact hP12_dl2_notP1 u hu2 (heq ▸ hx1)
          · have htail : u ∈ R_suf.tail := by
              cases hRs : R_suf with
              | nil => exact absurd hRs hRsuf_ne
              | cons a t =>
                rw [hRs, List.mem_cons] at h
                have ha : a = (R.verts[idx]'hidx).1 := by rw [← hRsuf_head]; simp [hRs]
                exact h.resolve_left (ha ▸ heq)
            exact (hRsuf_tail_disj u htail).2 (List.mem_of_mem_dropLast hu2)
    · -- Subcase 3b: x ∈ P₂.verts  P₁.verts → planarity contradiction via hno_cross_MU with barrier P₁!
      exfalso
      have hx2 : (R.verts[idx]'hidx).1 ∈ P₂.verts := hidx_mem.resolve_left hx1
      have hP1_ne : ∀ u ∈ P₁.verts, u ≠ v₁ := by
        intro u hu heq
        by_cases hlast : u = P₁.last
        · rw [hlast, hP1l_eq] at heq
          exact hr1_ne0 (congrArg Fin.val (huF_inj (heq.trans huF_0.symm)))
        · have hudl : u ∈ P₁.verts.dropLast := by
            rw [← List.dropLast_append_getLast P₁.hne, List.mem_append, List.mem_singleton] at hu
            exact hu.resolve_right hlast
          exact hP1_dl u hudl (heq ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
      let B₁ : Set ({u : U // u ≠ v₁} ⊕ W) :=
        { v | (∃ u ∈ P₁.verts, v = Sum.inr (pm u)) ∨
              (∃ (u : U) (hu : u ∈ P₁.verts), v = Sum.inl ⟨u, hP1_ne u hu⟩) }
      obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp hx2
      have hix_lt_dl : ix + 1 < P₂.verts.length := by
        by_contra hge
        have : ix = P₂.verts.length - 1 := by omega
        apply (R.verts[idx]'hidx).2
        rw [← hix_eq]
        have hlast_eq : P₂.verts[ix]'hix_lt = P₂.last := by simp [DirPath.last, List.getLast_eq_getElem, this]
        rw [hlast_eq]; exact hP2l_SF
      have hP2pref_in_dl : ∀ u ∈ P₂.verts.take (ix + 1), u ∈ P₂.verts.dropLast := by
        intro u hu
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
        have hk_len : k < P₂.verts.length - 1 := by
          rw [List.length_take, Nat.min_eq_left (by omega)] at hk; omega
        rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_dropLast, List.getElem_take]⟩
      have hP2pref_ne : ∀ u ∈ P₂.verts.take (ix + 1), u ≠ v₁ := fun u hu heq ↦
        hP2_dl u (hP2pref_in_dl u hu) (heq ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
      have hP2pref_notP1 : ∀ u ∈ P₂.verts.take (ix + 1), u ∉ P₁.verts := fun u hu ↦
        hP12_dl2_notP1 u (hP2pref_in_dl u hu)
      have hRsuf_notP1 : ∀ u ∈ R_suf, u ∉ P₁.verts := by
        intro u hu
        by_cases heq : u = (R.verts[idx]'hidx).1
        · exact heq ▸ hx1
        · have htail : u ∈ R_suf.tail := by
            cases hRs : R_suf with
            | nil => exact absurd hRs hRsuf_ne
            | cons a t =>
              rw [hRs, List.mem_cons] at hu
              have ha : a = (R.verts[idx]'hidx).1 := by rw [← hRsuf_head]; simp [hRs]
              exact hu.resolve_left (ha ▸ heq)
          exact (hRsuf_tail_disj u htail).1
      have hP2pref_ne_nil : P₂.verts.take (ix + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : ix + 1 ≤ P₂.verts.length)] at this
      let P2_pref : DirPath H pm :=
        { verts := P₂.verts.take (ix + 1), hne := hP2pref_ne_nil,
          hnodup := P₂.hnodup.sublist (List.take_sublist _ _),
          hstep := fun k hk ↦ by
            have hk' : k + 1 < P₂.verts.length := by
              rw [List.length_take, Nat.min_eq_left (by omega)] at hk; omega
            simpa [List.getElem_take] using P₂.hstep k hk' }
      let R_dp : DirPath H pm :=
        { verts := R_suf, hne := hRsuf_ne, hnodup := hRsuf_nodup, hstep := hRsuf_step }
      have hRdp_ne : ∀ u ∈ R_dp.verts, u ≠ v₁ := fun u hu h ↦
        hRsuf_notF u hu (h ▸ (huF_mem _).mpr ⟨⟨0, by omega⟩, huF_0⟩)
      have hreach1 : BipReachAvoiding (deleteU H v₁) B₁ (Sum.inr w_j)
          (Sum.inl ⟨(R.verts[idx]'hidx).1, hP2pref_ne _ (by
            rw [List.mem_iff_getElem]; exact ⟨ix, by simp [Nat.min_eq_left (by omega : ix + 1 ≤ P₂.verts.length)], by simp [List.getElem_take, hix_eq]⟩)⟩) := by
        have hr := dirPath_to_delU_reach v₁ pm hpm P2_pref hP2pref_ne B₁
          (fun u hu hmem ↦ by
            rcases hmem with ⟨_, _, h⟩ | ⟨u', hu', h⟩
            · exact absurd h (by simp)
            · have heq : u = u' := congrArg Subtype.val (Sum.inl.inj h); exact hP2pref_notP1 u hu (heq ▸ hu'))
          (fun u hu hmem ↦ by
            rcases hmem with ⟨u', hu', h⟩ | ⟨_, _, h⟩
            · exact hP2pref_notP1 u hu (pm.injective (Sum.inr.inj h) ▸ hu')
            · exact absurd h (by simp))
        have hh : P2_pref.head = a_j := by
          change (P₂.verts.take (ix + 1)).head _ = a_j
          rw [List.head_take]; exact hP2h
        have hl : P2_pref.last = (R.verts[idx]'hidx).1 := by
          simp [P2_pref, DirPath.last, List.getLast_eq_getElem, Nat.min_eq_left (by omega : ix + 1 ≤ P₂.verts.length), List.getElem_take, hix_eq]
        convert hr using 2
        · rw [hh]; exact (pm.apply_symm_apply w_j).symm
        · exact Subtype.ext hl.symm
      have hreach2 : BipReachAvoiding (deleteU H v₁) B₁ (Sum.inr (pm (R.verts[idx]'hidx).1))
          (Sum.inl ⟨z_low.1, hRdp_ne z_low.1 (hRsuf_last ▸ List.getLast_mem hRsuf_ne)⟩) := by
        have hr := dirPath_to_delU_reach v₁ pm hpm R_dp hRdp_ne B₁
          (fun u hu hmem ↦ by
            rcases hmem with ⟨_, _, h⟩ | ⟨u', hu', h⟩
            · exact absurd h (by simp)
            · have heq : u = u' := congrArg Subtype.val (Sum.inl.inj h); exact hRsuf_notP1 u hu (heq ▸ hu'))
          (fun u hu hmem ↦ by
            rcases hmem with ⟨u', hu', h⟩ | ⟨_, _, h⟩
            · exact hRsuf_notP1 u hu (pm.injective (Sum.inr.inj h) ▸ hu')
            · exact absurd h (by simp))
        simpa [R_dp, DirPath.head, DirPath.last, hRsuf_head, hRsuf_last] using hr
      have hreach_x_pmx : BipReachAvoiding (deleteU H v₁) B₁
          (Sum.inl ⟨(R.verts[idx]'hidx).1, hRdp_ne _ (hRsuf_head ▸ List.head_mem hRsuf_ne)⟩)
          (Sum.inr (pm (R.verts[idx]'hidx).1)) :=
        .stepU (.refl (fun hmem ↦ by
          rcases hmem with ⟨_, _, h⟩ | ⟨u', hu', h⟩
          · exact absurd h (by simp)
          · exact hx1 ((congrArg Subtype.val (Sum.inl.inj h)) ▸ hu')))
          (show (deleteU H v₁).adj ⟨(R.verts[idx]'hidx).1, _⟩ (pm (R.verts[idx]'hidx).1) from hpm _)
          (fun hmem ↦ by
            rcases hmem with ⟨u', hu', h⟩ | ⟨_, _, h⟩
            · exact hx1 (pm.injective (Sum.inr.inj h) ▸ hu')
            · exact absurd h (by simp))
      have hw1_notB1 : Sum.inr (wF ⟨1, by omega⟩) ∉ B₁ := by
        rintro (⟨u', hu', h⟩ | ⟨_, _, h⟩)
        · have heq : u' = uF ⟨1, by omega⟩ := pm.injective ((Sum.inr.inj h).symm.trans (hpm_face ⟨1, by omega⟩).symm)
          by_cases hlast : u' = P₁.last
          · rw [hlast, hP1l_eq] at heq
            have h1 : r₁.val = 1 := congrArg Fin.val (huF_inj heq); omega
          · have hdl : u' ∈ P₁.verts.dropLast := by
              rw [← List.dropLast_append_getLast P₁.hne, List.mem_append, List.mem_singleton] at hu'
              exact hu'.resolve_right hlast
            exact hP1_dl u' hdl (heq ▸ (huF_mem _).mpr ⟨⟨1, by omega⟩, rfl⟩)
        · exact absurd h (by simp)
      have hreach_all : BipReachAvoiding (deleteU H v₁) B₁ (Sum.inr w_j) (Sum.inr (wF ⟨1, by omega⟩)) :=
        .stepU (hreach1.trans (hreach_x_pmx.trans hreach2))
          (show (deleteU H v₁).adj ⟨z_low.1, _⟩ (wF ⟨1, by omega⟩) from hz_adj) hw1_notB1
      obtain ⟨hu1, htail_r1⟩ := htail_U_uF r₁.val (by omega) r₁.2
      have hpos1_t : ((M_U.φ^[2 * r₁.val - 1]) d_start).tail =
          Sum.inl ⟨P₁.last, hP1_ne P₁.last (List.getLast_mem P₁.hne)⟩ := by
        rw [htail_r1]; congr 1; exact Subtype.ext hP1l_eq.symm
      have hpos2_t : ((M_U.φ^[k_i]) d_start).tail = Sum.inr (pm P₁.head) := by
        rw [htail_ki, hP1h, pm.apply_symm_apply]
      have hwj_notB1 : Sum.inr w_j ∉ B₁ := hreach_all.symm.end_notMem
      exact hno_cross_MU P₁ hP1_ne (2 * r₁.val - 1) k_i (by omega) hki_lt hpos1_t hpos2_t
        k_j 0 (by omega) hkj_lt_ki (by omega) (Or.inl (by omega))
        (htail_kj.symm ▸ hwj_notB1) (htail_U_0.symm ▸ hw1_notB1)
        (by change BipReachAvoiding (deleteU H v₁) B₁ ((M_U.φ^[k_j]) d_start).tail d_start.tail
            rw [htail_kj, htail_U_0]; exact hreach_all)

end Lemma45


section Case4Cofacing

open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private lemma dirPath_to_altChain_case4 {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (_hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pmH : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (pmG : U ≃ W)
    (hpmG_eq : ∀ u : {u : U // u ≠ u₂}, u.1 ≠ u₁ → pmG u.1 = (pmH u).1)
    (P : DirPath (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pmH)
    (hP_dl_ne : ∀ u ∈ P.verts.dropLast, u.1 ≠ u₁)
    (u_start : U) (hstart : G.adj u_start (pmH P.head).1) :
    AltChain G pmG u_start (pmH P.last).1 (P.verts.dropLast.map Subtype.val) := by
  have hdl_len : (P.verts.dropLast.map Subtype.val).length = P.verts.length - 1 := by
    simp [List.length_dropLast]
  have hlen_pos : 0 < P.verts.length := List.length_pos_of_ne_nil P.hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (P.hnodup.sublist (List.dropLast_sublist _)).map Subtype.val_injective
  · intro h0
    rw [hdl_len] at h0
    have hlen1 : P.verts.length = 1 := by omega
    have hhead_last : P.head = P.last := by
      rcases h : P.verts with _ | ⟨a, rest⟩
      · exact absurd h P.hne
      · cases rest with
        | nil => simp [DirPath.head, DirPath.last, h]
        | cons _ _ => simp [h] at hlen1
    rwa [← hhead_last]
  · intro hpos
    rw [hdl_len] at hpos
    have h0lt : 0 < P.verts.dropLast.length := by rw [List.length_dropLast]; omega
    have hget : (P.verts.dropLast.map Subtype.val)[0]'(by rw [hdl_len]; exact hpos) = P.head.1 := by
      simp [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
    have hmem : P.head ∈ P.verts.dropLast := by
      have : P.verts.dropLast[0]'h0lt = P.head := by
        simp [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
      rw [← this]; exact List.getElem_mem h0lt
    rw [hget, hpmG_eq P.head (hP_dl_ne P.head hmem)]
    exact hstart
  · intro k hk
    rw [hdl_len] at hk
    have hk1_dl : k + 1 < P.verts.dropLast.length := by rw [List.length_dropLast]; omega
    have hk_dl : k < P.verts.dropLast.length := by omega
    have hget_k : (P.verts.dropLast.map Subtype.val)[k]'(by rw [hdl_len]; omega) = (P.verts[k]'(by omega)).1 := by
      simp [List.getElem_dropLast]
    have hget_k1 : (P.verts.dropLast.map Subtype.val)[k + 1]'(by rw [hdl_len]; omega) = (P.verts[k + 1]'(by omega)).1 := by
      simp [List.getElem_dropLast]
    have hmem_k : P.verts[k]'(by omega) ∈ P.verts.dropLast := by
      have : P.verts.dropLast[k]'hk_dl = P.verts[k]'(by omega) := List.getElem_dropLast _
      rw [← this]; exact List.getElem_mem hk_dl
    have hmem_k1 : P.verts[k + 1]'(by omega) ∈ P.verts.dropLast := by
      have : P.verts.dropLast[k + 1]'hk1_dl = P.verts[k + 1]'(by omega) := List.getElem_dropLast _
      rw [← this]; exact List.getElem_mem hk1_dl
    rw [hget_k, hget_k1, hpmG_eq _ (hP_dl_ne _ hmem_k1)]
    have hne_k : (P.verts[k]'(by omega)).1 ≠ u₁ := hP_dl_ne _ hmem_k
    have hs := P.hstep k (by omega)
    exact (by simpa [bicontractW, hne_k, deleteEdge] using hs : G.adj _ _ ∧ _).1
  · intro hpos
    rw [hdl_len] at hpos
    have hidx : (P.verts.dropLast.map Subtype.val).length - 1 = P.verts.length - 2 := by rw [hdl_len]; omega
    have hdl_lt : P.verts.length - 2 < P.verts.dropLast.length := by rw [List.length_dropLast]; omega
    have hget_last : (P.verts.dropLast.map Subtype.val)[(P.verts.dropLast.map Subtype.val).length - 1]'(by omega) =
        (P.verts[P.verts.length - 2]'(by omega)).1 := by
      simp only [List.getElem_map, List.getElem_dropLast, hidx]
    have hmem_last : P.verts[P.verts.length - 2]'(by omega) ∈ P.verts.dropLast := by
      have : P.verts.dropLast[P.verts.length - 2]'hdl_lt = P.verts[P.verts.length - 2]'(by omega) :=
        List.getElem_dropLast _
      rw [← this]; exact List.getElem_mem hdl_lt
    have hlast_eq : P.verts[P.verts.length - 2 + 1]'(by omega) = P.last := by
      have hi : P.verts.length - 2 + 1 = P.verts.length - 1 := by omega
      simp only [DirPath.last, List.getLast_eq_getElem, hi]
    rw [hget_last]
    have hne_last : (P.verts[P.verts.length - 2]'(by omega)).1 ≠ u₁ := hP_dl_ne _ hmem_last
    have hs := P.hstep (P.verts.length - 2) (by omega)
    rw [hlast_eq] at hs
    exact (by simpa [bicontractW, hne_last, deleteEdge] using hs : G.adj _ _ ∧ _).1

/-- Helper: minimal period data of M.σ at a dart d_v1 with tail Sum.inl v₁ in a brace H. -/
private lemma sigma_orbit_data {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) (v₁ : U) (d_v1 : Dart H) (hd_tail : d_v1.tail = Sum.inl v₁) :
    ∃ (m : ℕ) (hm : 3 ≤ m),
      (M.σ^[m]) d_v1 = d_v1 ∧
      (∀ r, 0 < r → r < m → (M.σ^[r]) d_v1 ≠ d_v1) ∧
      (∀ d : Dart H, d.tail = Sum.inl v₁ → ∃ r < m, (M.σ^[r]) d_v1 = d) := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ (M.σ^[m]) d_v1 = d_v1 := by
    have hfin : ∃ a b : ℕ, a < b ∧ (M.σ^[a]) d_v1 = (M.σ^[b]) d_v1 := by
      by_contra hno
      push Not at hno
      have hinj : Function.Injective (fun k : ℕ ↦ (M.σ^[k]) d_v1) := fun a b hab ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hno a b h hab
        · exact hno b a h hab.symm
      exact absurd (Finite.of_injective _ hinj) (not_finite_iff_infinite.mpr inferInstance)
    obtain ⟨a, b, hab, h⟩ := hfin
    refine ⟨b - a, by omega, ?_⟩
    apply (M.σ ^ a).injective
    change (M.σ^[a]) ((M.σ^[b - a]) d_v1) = (M.σ^[a]) d_v1
    rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact h.symm
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_per⟩ := Nat.find_spec hex
  have hm_min : ∀ r, 0 < r → r < m → (M.σ^[r]) d_v1 ≠ d_v1 := fun r hr0 hrm h ↦
    Nat.find_min hex hrm ⟨hr0, h⟩
  have hm_surj : ∀ d : Dart H, d.tail = Sum.inl v₁ → ∃ r < m, (M.σ^[r]) d_v1 = d := by
    intro d hd
    obtain ⟨k, rfl⟩ := M.σ_trans d_v1 d (hd_tail.trans hd.symm)
    refine ⟨k % m, Nat.mod_lt _ hm_pos, ?_⟩
    have hdiv := Nat.div_add_mod k m
    have hiter : ∀ q, (M.σ^[m * q]) d_v1 = d_v1 := fun q ↦ by
      induction q with | zero => rfl | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hm_per, ih]
    conv_rhs => rw [← hdiv, Nat.add_comm, Function.iterate_add_apply, hiter]
  have hm3 : 3 ≤ m := by
    have hdeg3 : 3 ≤ (nbrU H {v₁}).card := by
      have h1 := hbr.2 {v₁} (Finset.singleton_nonempty _) (by simp; omega)
      simpa [nbrU] using h1
    have hsub : nbrU H {v₁} ⊆ (Finset.univ : Finset (Fin m)).image (fun r ↦ ((M.σ^[r.val]) d_v1).1.1.2) := by
      intro w hw
      have hadj : H.adj v₁ w := by simpa [nbrU] using (Finset.mem_filter.mp hw).2
      let d : Dart H := ⟨((v₁, w), false), hadj⟩
      obtain ⟨r, hr_lt, hr_eq⟩ := hm_surj d rfl
      exact Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, Finset.mem_univ _, by rw [hr_eq]⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (f := fun r : Fin m ↦ ((M.σ^[r.val]) d_v1).1.1.2) (s := Finset.univ)
    simp at h2; omega
  exact ⟨m, hm3, hm_per, hm_min, hm_surj⟩

/-- Helper: cyclic-arc membership from index bounds in the σ-orbit of d_v1! -/
private lemma inCyclicArc_of_sigma_index {H : BipGraph U W} (M : SphereBipMap H)
    (d_v1 : Dart H) (m : ℕ) (hm_per : (M.σ^[m]) d_v1 = d_v1)
    (hm_min : ∀ r, 0 < r → r < m → (M.σ^[r]) d_v1 ≠ d_v1)
    (a b r : ℕ) (ha : a < m) (hb : b < m) (hr : r < m) (hab : a ≠ b)
    (hin : (a < b ∧ a ≤ r ∧ r < b) ∨ (b < a ∧ (a ≤ r ∨ r < b))) :
    inCyclicArc M.σ ((M.σ^[a]) d_v1) ((M.σ^[b]) d_v1) ((M.σ^[r]) d_v1) := by
  have hmod_ne : ∀ s t, s < m → t < m → s ≠ t → (M.σ^[s]) d_v1 ≠ (M.σ^[t]) d_v1 := by
    intro s t hs ht hst heq
    rcases lt_or_gt_of_ne hst with h | h
    · apply hm_min (t - s) (by omega) (by omega)
      apply (M.σ ^ s).injective; change (M.σ^[s]) ((M.σ^[t - s]) d_v1) = (M.σ^[s]) d_v1
      rw [← Function.iterate_add_apply, show s + (t - s) = t by omega]; exact heq.symm
    · apply hm_min (s - t) (by omega) (by omega)
      apply (M.σ ^ t).injective; change (M.σ^[t]) ((M.σ^[s - t]) d_v1) = (M.σ^[t]) d_v1
      rw [← Function.iterate_add_apply, show t + (s - t) = s by omega]; exact heq
  rcases hin with ⟨hlt, har, hrb⟩ | ⟨hlt, hdisj⟩
  · refine ⟨r - a, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, show r - a + a = r by omega]
    · intro j hj heq
      rw [← Function.iterate_add_apply] at heq
      exact hmod_ne (j + a) b (by omega) hb (by omega) heq
  · rcases hdisj with har | hrb
    · refine ⟨r - a, ?_, ?_⟩
      · rw [← Function.iterate_add_apply, show r - a + a = r by omega]
      · intro j hj heq
        rw [← Function.iterate_add_apply] at heq
        exact hmod_ne (j + a) b (by omega) hb (by omega) heq
    · refine ⟨m - a + r, ?_, ?_⟩
      · rw [← Function.iterate_add_apply, show m - a + r + a = r + m by omega,
          Function.iterate_add_apply, hm_per]
      · intro j hj heq
        rw [← Function.iterate_add_apply] at heq
        by_cases hj1 : j + a < m
        · exact hmod_ne (j + a) b hj1 hb (by omega) heq
        · rw [show j + a = (j + a - m) + m by omega, Function.iterate_add_apply, hm_per] at heq
          exact hmod_ne (j + a - m) b (by omega) hb (by omega) heq

/-- Core K_{3,3} contradiction for Case 4 when A₂ (m - 1) holds
(covers bothShared, obs4A2, and obs4D2 uniformly!). -/
private theorem hbicW_caseB_cofacing_k33_core
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (d_v1 d_v0 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd1_tail : d_v1.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hv0_face : M'.faceOf d_v0 = M'.faceOf d_v1)
    (hv0_head : d_v0.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (m : ℕ) (hm : 3 ≤ m)
    (hσ_per : (M'.σ^[m]) d_v1 = d_v1)
    (hσ_min : ∀ r, 0 < r → r < m → (M'.σ^[r]) d_v1 ≠ d_v1)
    (hA2m : G.adj u₂ ((M'.σ^[m - 1]) d_v1).1.1.2.1)
    (hcase :
      (G.adj u₁ d_v1.1.1.2.1 ∧ G.adj u₂ d_v1.1.1.2.1 ∧ G.adj u₁ ((M'.σ^[m - 1]) d_v1).1.1.2.1) ∨
      (G.adj u₂ d_v1.1.1.2.1 ∧ ∃ i j : Fin m, 1 ≤ i.val ∧ i.val < j.val ∧ j.val + 1 < m ∧
        G.adj u₁ ((M'.σ^[i.val]) d_v1).1.1.2.1 ∧ G.adj u₁ ((M'.σ^[j.val]) d_v1).1.1.2.1) ∨
      (G.adj u₁ d_v1.1.1.2.1 ∧ ∃ i j : Fin m, 1 ≤ i.val ∧ i.val < j.val ∧ j.val + 1 < m ∧
        G.adj u₂ ((M'.σ^[i.val]) d_v1).1.1.2.1 ∧ G.adj u₁ ((M'.σ^[j.val]) d_v1).1.1.2.1)) :
    False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hu01 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu02 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  have hu12 : u₁ ≠ u₂ := hdeg.1
  have h4_H : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  have hsh_H : StrictHall H := strictHall_of_isBrace hHbr h4_H
  have h2_H : IsBip2Connected H := isBip2Connected_of_strictHall hsh_H (by omega)
  haveI : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
  -- Build d₀ := Dart.rev ((M'.σ^[m - 1]) d_v1) on face F_co = M'.faceOf d_v1
  let d_last : Dart H := (M'.σ^[m - 1]) d_v1
  have hd_last_tail : d_last.tail = Sum.inl v₁ := by
    have hiter : ∀ r, ((M'.σ^[r]) d_v1).tail = Sum.inl v₁ := fun r ↦ by
      induction r with | zero => exact hd1_tail | succ r ih => rw [Function.iterate_succ_apply', M'.tail_σ, ih]
    exact hiter (m - 1)
  let d₀ : Dart H := Dart.rev d_last
  have hd₀_φ : M'.φ d₀ = d_v1 := by
    change M'.σ (Dart.rev (Dart.rev d_last)) = d_v1
    rw [Dart.rev_rev]; dsimp only [d_last]
    rw [← Function.iterate_succ_apply' M'.σ, Nat.succ_eq_add_one, show m - 1 + 1 = m by omega, hσ_per]
  have hd₀_face : M'.faceOf d₀ = M'.faceOf d_v1 := by rw [← M'.faceOf_φ d₀, hd₀_φ]
  have hd₀_head : d₀.head = Sum.inl v₁ := by rw [Dart.head_rev, hd_last_tail]
  have hd₀_dir : d₀.dir = true := by
    rcases h : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd₀_head; cases b <;> simp [Dart.head, Dart.dir] at hd₀_head ⊢
  -- Get facial cycle data for F_co = M'.faceOf d_v1 rotated to d₀
  obtain ⟨n, hn, d_raw, hd_raw_face, _, hper_raw, hmin_raw, hsurj_raw⟩ :=
    exists_face_cycle_data M' h2_H (M'.faceOf d_v1)
  obtain ⟨m0, hm0_lt, hm0_eq⟩ := hsurj_raw d₀ hd₀_face
  have hper : (M'.φ^[2 * n]) d₀ = d₀ := by
    rw [← hm0_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper_raw]
  have hmin : ∀ s, 0 < s → s < 2 * n → (M'.φ^[s]) d₀ ≠ d₀ := by
    intro s hs0 hslt h
    rw [← hm0_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply] at h
    exact hmin_raw s hs0 hslt ((M'.φ ^ m0).injective h)
  have hsurj : ∀ d : Dart H, M'.faceOf d = M'.faceOf d_v1 → ∃ s < 2 * n, (M'.φ^[s]) d₀ = d := by
    intro d hd
    obtain ⟨k, hk_lt, hk_eq⟩ := hsurj_raw d hd
    by_cases hle : m0 ≤ k
    · refine ⟨k - m0, by omega, ?_⟩
      rw [← hm0_eq, ← Function.iterate_add_apply, show k - m0 + m0 = k by omega, hk_eq]
    · refine ⟨2 * n + k - m0, by omega, ?_⟩
      rw [← hm0_eq, ← Function.iterate_add_apply, show 2 * n + k - m0 + m0 = k + 2 * n by omega,
        Function.iterate_add_apply, hper_raw, hk_eq]
  -- Get PM pmH of H fitting F_co!
  obtain ⟨pmH, hpmH, hpmH_face⟩ :=
    exists_pm_fitting_face M' hsh_H (by omega) (M'.faceOf d_v1) n hn d₀ hd₀_face hd₀_dir hper hmin
  let uF : Fin n → {u : U // u ≠ u₂} := fun r ↦ ((M'.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → {w : W // w ≠ w₀} := fun r ↦ ((M'.φ^[2 * r.val]) d₀).1.1.2
  have huF_0 : uF ⟨0, by omega⟩ = v₁ := by
    have hd := hd₀_dir; rcases h : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd hd₀_head; simp [Dart.dir] at hd; subst hd
    simp [Dart.head] at hd₀_head; simp [uF, h, hd₀_head]
  have hwF_0 : (wF ⟨0, by omega⟩).1 = d_last.1.1.2.1 := rfl
  have hface_iter : ∀ s, M'.faceOf ((M'.φ^[s]) d₀) = M'.faceOf d_v1 := fun s ↦ by
    induction s with | zero => exact hd₀_face | succ s ih => rw [Function.iterate_succ_apply', M'.faceOf_φ, ih]
  have htail_inj : ∀ a b, a < 2 * n → b < 2 * n →
      ((M'.φ^[a]) d₀).tail = ((M'.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M'.φ^[a]) d₀ ≠ (M'.φ^[b]) d₀ := by
      intro h
      rcases lt_or_gt_of_ne hne with hab | hba
      · apply hmin (b - a) (by omega) (by omega)
        apply (M'.φ ^ a).injective; change (M'.φ^[a]) ((M'.φ^[b - a]) d₀) = (M'.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, h]
      · apply hmin (a - b) (by omega) (by omega)
        apply (M'.φ ^ b).injective; change (M'.φ^[b]) ((M'.φ^[a - b]) d₀) = (M'.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, h.symm]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M' h2_H _ _ ((hface_iter a).trans (hface_iter b).symm) ht)
  have hdir_even : ∀ r : Fin n, ((M'.φ^[2 * r.val]) d₀).dir = true := fun r ↦ by
    rw [φ_iter_dir, hd₀_dir]; simp
  have hdir_odd : ∀ r : Fin n, ((M'.φ^[2 * r.val + 1]) d₀).dir = false := fun r ↦ by
    rw [φ_iter_dir, hd₀_dir]; simp
  have htail_even : ∀ r : Fin n, ((M'.φ^[2 * r.val]) d₀).tail = Sum.inr (wF r) := fun r ↦ by
    have hd := hdir_even r; rcases h : (M'.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.tail, wF, h]
  have htail_odd : ∀ r : Fin n, ((M'.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := fun r ↦ by
    rw [Function.iterate_succ_apply', M'.tail_φ]
    have hd := hdir_even r; rcases h : (M'.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.head, uF, h]
  have huF_inj : Function.Injective uF := fun r₁ r₂ h ↦ by
    have := htail_inj (2 * r₁.val + 1) (2 * r₂.val + 1) (by omega) (by omega) (by rw [htail_odd, htail_odd, h])
    exact Fin.ext (by omega)
  have hwF_inj : Function.Injective wF := fun r₁ r₂ h ↦ by
    have := htail_inj (2 * r₁.val) (2 * r₂.val) (by omega) (by omega) (by rw [htail_even, htail_even, h])
    exact Fin.ext (by omega)
  have hwF_1 : (wF ⟨1, by omega⟩).1 = d_v1.1.1.2.1 := by
    have h1 := htail_even ⟨1, by omega⟩
    have h2' : ((M'.φ^[2]) d₀).tail = d_v1.head := by
      change (M'.φ (M'.φ d₀)).tail = d_v1.head; rw [M'.tail_φ, hd₀_φ]
    have h3 : d_v1.head = Sum.inr d_v1.1.1.2 := by
      rcases h : d_v1 with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at hd1_tail; cases b <;> simp [Dart.tail, Dart.head] at hd1_tail ⊢
    exact congrArg Subtype.val (Sum.inr.inj (h1.symm.trans (h2'.trans h3)))
  -- Extend pmH to pmG : U ≃ W with pmG u₁ = w₀, pmG u₂ = (wF 0).1, and pmG u = (pmH ⟨u, _⟩).1 for u ≠ u₁, u₂!
  have hpmH_v1 : pmH v₁ = wF ⟨0, by omega⟩ := by rw [← huF_0]; exact hpmH_face ⟨0, by omega⟩
  let pmG : U ≃ W :=
    { toFun := fun u ↦ if h1 : u = u₁ then w₀
        else if h2 : u = u₂ then (wF ⟨0, by omega⟩).1
        else (pmH ⟨u, h2⟩).1
      invFun := fun w ↦ if h0 : w = w₀ then u₁
        else if h1 : w = (wF ⟨0, by omega⟩).1 then u₂
        else (pmH.symm ⟨w, h0⟩).1
      left_inv := fun u ↦ by
        by_cases h1 : u = u₁
        · simp [h1]
        · by_cases h2 : u = u₂
          · subst h2
            have hw0 : (wF ⟨0, by omega⟩).1 ≠ w₀ := (wF ⟨0, by omega⟩).2
            simp [h1, hw0]
          · have hw0 : (pmH ⟨u, h2⟩).1 ≠ w₀ := (pmH ⟨u, h2⟩).2
            have hw1 : (pmH ⟨u, h2⟩).1 ≠ (wF ⟨0, by omega⟩).1 := fun h ↦ by
              have : (⟨u, h2⟩ : {x : U // x ≠ u₂}) = v₁ := pmH.injective (Subtype.ext h |>.trans hpmH_v1.symm)
              exact h1 (congrArg Subtype.val this)
            simp [h1, h2, hw0, hw1]
      right_inv := fun w ↦ by
        by_cases h0 : w = w₀
        · simp [h0]
        · by_cases h1 : w = (wF ⟨0, by omega⟩).1
          · subst h1; simp [h0, hu12.symm]
          · have hu1' : (pmH.symm ⟨w, h0⟩).1 ≠ u₁ := fun h ↦ by
              have heq : pmH.symm ⟨w, h0⟩ = v₁ := Subtype.ext h
              have : (⟨w, h0⟩ : {x : W // x ≠ w₀}) = wF ⟨0, by omega⟩ := by
                rw [← pmH.apply_symm_apply ⟨w, h0⟩, heq, hpmH_v1]
              exact h1 (congrArg Subtype.val this)
            have hu2' : (pmH.symm ⟨w, h0⟩).1 ≠ u₂ := (pmH.symm ⟨w, h0⟩).2
            simp [h0, h1, hu1', hu2'] }
  have hpm1 : pmG u₁ = w₀ := by simp [pmG]
  have hpm2 : pmG u₂ = (wF ⟨0, by omega⟩).1 := by simp [pmG, hu12.symm]
  have hpmG_eq : ∀ u : {u : U // u ≠ u₂}, u.1 ≠ u₁ → pmG u.1 = (pmH u).1 := fun u hu ↦ by
    simp [pmG, hu, u.2]
  have hpmG : ∀ u : U, G.adj u (pmG u) := fun u ↦ by
    by_cases h1 : u = u₁
    · subst h1; rw [hpm1]; exact ((hdeg.2 u).mpr (Or.inl rfl)).1
    · by_cases h2 : u = u₂
      · subst h2; rw [hpm2, hwF_0]; exact hA2m
      · rw [hpmG_eq ⟨u, h2⟩ h1]
        have ha := hpmH ⟨u, h2⟩
        exact (by simpa [H, bicontractW, h1, deleteEdge] using ha : G.adj u (pmH ⟨u, h2⟩).1 ∧ _).1
  -- Build uC, wC : Fin n → U, W
  let uC : Fin n → U := fun r ↦ (uF r).1
  let wC : Fin n → W := fun r ↦ (wF r).1
  have huC_inj : Function.Injective uC := fun r₁ r₂ h ↦ huF_inj (Subtype.ext h)
  have hwC_inj : Function.Injective wC := fun r₁ r₂ h ↦ hwF_inj (Subtype.ext h)
  have huC_ne1 : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₁ := fun r hr h ↦ by
    have : r = ⟨0, by omega⟩ := huF_inj (Subtype.ext h |>.trans huF_0.symm)
    have hr0 : r.val = 0 := congrArg Fin.val this; omega
  have huC_ne2 : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₂ := fun r _ ↦ (uF r).2
  have hpmC : ∀ r : Fin n, 1 ≤ r.val → pmG (uC r) = wC r := fun r hr ↦ by
    rw [hpmG_eq (uF r) (huC_ne1 r hr), hpmH_face r]
  have hadj_next : ∀ r : Fin n, 1 ≤ r.val → G.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r hr
    let d_odd := (M'.φ^[2 * r.val + 1]) d₀
    have hd_tail : d_odd.tail = Sum.inl (uF r) := htail_odd r
    have hd_head : d_odd.head = Sum.inr (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [← M'.tail_φ, ← Function.iterate_succ_apply' M'.φ, Nat.succ_eq_add_one,
        show 2 * r.val + 1 + 1 = 2 * (r.val + 1) by omega]
      by_cases hlt : r.val + 1 < n
      · have hfin : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hfin]; exact htail_even ⟨r.val + 1, hlt⟩
      · have heq : r.val + 1 = n := by omega
        have hfin : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [heq])
        rw [hfin, heq, hper]; exact htail_even ⟨0, by omega⟩
    have hadj_H : H.adj (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      rcases h : d_odd with ⟨⟨⟨u, w⟩, b⟩, ha⟩
      rw [h] at hd_tail hd_head
      cases b <;> simp [Dart.tail, Dart.head] at hd_tail hd_head
      subst hd_tail; subst hd_head; exact ha
    have hne1 : (uF r).1 ≠ u₁ := huC_ne1 r hr
    exact (by simpa [H, bicontractW, hne1, deleteEdge] using hadj_H : G.adj _ _ ∧ _).1
  -- Find t with 1 ≤ t < n and uC ⟨t, _⟩ = u₀!
  obtain ⟨s0, hs0_lt, hs0_eq⟩ := hsurj (M'.φ d_v0) (by rw [M'.faceOf_φ, hv0_face])
  have hs0_tail : ((M'.φ^[s0]) d₀).tail = Sum.inl v₀ := by rw [hs0_eq, M'.tail_φ, hv0_head]
  have hs0_odd : s0 % 2 = 1 := by
    by_contra hev
    have h1 := htail_even ⟨s0 / 2, by omega⟩
    rw [show 2 * (s0 / 2) = s0 by omega, hs0_tail] at h1
    exact absurd h1 (by simp)
  let t : ℕ := s0 / 2
  have htn : t < n := by omega
  have huCt : uC ⟨t, htn⟩ = u₀ := by
    have h1 := htail_odd ⟨t, htn⟩
    rw [show 2 * t + 1 = s0 by omega, hs0_tail] at h1
    exact congrArg Subtype.val (Sum.inl.inj h1).symm
  have ht1 : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    have hfin : (⟨t, htn⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext ht0
    have : uC ⟨0, by omega⟩ = u₀ := by rwa [← hfin]
    have h2' : uC ⟨0, by omega⟩ = u₁ := congrArg Subtype.val huF_0
    exact hu01 (this.symm.trans h2')
  -- Now dispatch the 3 cases!
  rcases hcase with ⟨hA10, hA20, hA1m⟩ | ⟨hA20, i, j, hi, hij, hj, hA1i, hA1j⟩ | ⟨hA10, i, j, hi, hij, hj, hA2i, hA1j⟩
  · -- bothShared: L₁ = [], L₂ = [], q = 1, p = n, u1_on_A = true
    exact not_pfaffian_bicW_case4_k33 hpf u₀ u₁ u₂ w₀ hu01 hu02 hu12 hadj
      ((hdeg.2 u₁).mpr (Or.inl rfl)).1 ((hdeg.2 u₂).mpr (Or.inr rfl)).1
      pmG hpmG hpm1 n hn uC wC huC_inj hwC_inj hpm2 huC_ne1 huC_ne2 hpmC hadj_next
      1 t n le_rfl ht1 htn le_rfl huCt true (by simpa [wC, hwF_1] using hA10) [] []
      ⟨List.nodup_nil, fun _ ↦ by simpa [wC, hwF_0, d_last] using hA1m,
        fun h ↦ by simp at h, fun _ hk ↦ by simp at hk, fun h ↦ by simp at h⟩
      ⟨List.nodup_nil, fun _ ↦ by simpa [wC, hwF_1] using hA20,
        fun h ↦ by simp at h, fun _ hk ↦ by simp at hk, fun h ↦ by simp at h⟩
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · -- obs4A2: mccuaig_lemma45 + u1_on_A = false!
    have hσ_per' : (M'.σ^[m]) (M'.φ d₀) = M'.φ d₀ := by rwa [hd₀_φ]
    have hσ_min' : ∀ r, 0 < r → r < m → (M'.σ^[r]) (M'.φ d₀) ≠ M'.φ d₀ := by simpa [hd₀_φ] using hσ_min
    obtain ⟨q, p, hq1, hqt, htp, hpn, P₁, P₂, hP1h, hP1l, hP2h, hP2l, hP1_dl, hP2_dl, hP12_disj⟩ :=
      mccuaig_lemma45 hHbr h4_H M' h2_H v₁ (M'.faceOf d_v1) n hn d₀ hd₀_face hd₀_dir hd₀_head
        hper hmin hsurj m hm hσ_per' hσ_min' pmH hpmH hpmH_face t ht1 htn i.val j.val hi hij hj
    have hP1_ne1 : ∀ u ∈ P₁.verts.dropLast, u.1 ≠ u₁ := fun u hu h ↦
      hP1_dl u hu ⟨0, by omega⟩ (Subtype.ext h |>.trans huF_0.symm)
    have hP2_ne1 : ∀ u ∈ P₂.verts.dropLast, u.1 ≠ u₁ := fun u hu h ↦
      hP2_dl u hu ⟨0, by omega⟩ (Subtype.ext h |>.trans huF_0.symm)
    have hL₁ := dirPath_to_altChain_case4 hdeg pmH pmG hpmG_eq P₂ hP2_ne1 u₁ (by
      rw [hP2h, pmH.apply_symm_apply, hd₀_φ]; exact hA1j)
    have hL₂ := dirPath_to_altChain_case4 hdeg pmH pmG hpmG_eq P₁ hP1_ne1 u₁ (by
      rw [hP1h, pmH.apply_symm_apply, hd₀_φ]; exact hA1i)
    rw [hP2l, hpmH_face] at hL₁
    rw [hP1l, hpmH_face] at hL₂
    exact not_pfaffian_bicW_case4_k33 hpf u₀ u₁ u₂ w₀ hu01 hu02 hu12 hadj
      ((hdeg.2 u₁).mpr (Or.inl rfl)).1 ((hdeg.2 u₂).mpr (Or.inr rfl)).1
      pmG hpmG hpm1 n hn uC wC huC_inj hwC_inj hpm2 huC_ne1 huC_ne2 hpmC hadj_next
      q t p hq1 hqt htp hpn huCt false (by simpa [wC, hwF_1] using hA20)
      (P₂.verts.dropLast.map Subtype.val) (P₁.verts.dropLast.map Subtype.val)
      hL₁ hL₂
      (by intro v hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hP2_ne1 u hu)
      (by intro v hv; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.2)
      (by intro v hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hP1_ne1 u hu)
      (by intro v hv; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.2)
      (by intro v hv r _; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact fun h ↦ hP2_dl u hu r (Subtype.ext h))
      (by intro v hv r _; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact fun h ↦ hP1_dl u hu r (Subtype.ext h))
      (by intro v hv1 hv2; obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hv1
          obtain ⟨u2, hu2, heq⟩ := List.mem_map.mp hv2
          exact hP12_disj u2 hu2 (Subtype.ext heq ▸ hu1))
  · -- obs4D2: mccuaig_lemma45 + u1_on_A = true!
    have hσ_per' : (M'.σ^[m]) (M'.φ d₀) = M'.φ d₀ := by rwa [hd₀_φ]
    have hσ_min' : ∀ r, 0 < r → r < m → (M'.σ^[r]) (M'.φ d₀) ≠ M'.φ d₀ := by simpa [hd₀_φ] using hσ_min
    obtain ⟨q, p, hq1, hqt, htp, hpn, P₁, P₂, hP1h, hP1l, hP2h, hP2l, hP1_dl, hP2_dl, hP12_disj⟩ :=
      mccuaig_lemma45 hHbr h4_H M' h2_H v₁ (M'.faceOf d_v1) n hn d₀ hd₀_face hd₀_dir hd₀_head
        hper hmin hsurj m hm hσ_per' hσ_min' pmH hpmH hpmH_face t ht1 htn i.val j.val hi hij hj
    have hP1_ne1 : ∀ u ∈ P₁.verts.dropLast, u.1 ≠ u₁ := fun u hu h ↦
      hP1_dl u hu ⟨0, by omega⟩ (Subtype.ext h |>.trans huF_0.symm)
    have hP2_ne1 : ∀ u ∈ P₂.verts.dropLast, u.1 ≠ u₁ := fun u hu h ↦
      hP2_dl u hu ⟨0, by omega⟩ (Subtype.ext h |>.trans huF_0.symm)
    have hL₁ := dirPath_to_altChain_case4 hdeg pmH pmG hpmG_eq P₂ hP2_ne1 u₁ (by
      rw [hP2h, pmH.apply_symm_apply, hd₀_φ]; exact hA1j)
    have hL₂ := dirPath_to_altChain_case4 hdeg pmH pmG hpmG_eq P₁ hP1_ne1 u₂ (by
      rw [hP1h, pmH.apply_symm_apply, hd₀_φ]; exact hA2i)
    rw [hP2l, hpmH_face] at hL₁
    rw [hP1l, hpmH_face] at hL₂
    exact not_pfaffian_bicW_case4_k33 hpf u₀ u₁ u₂ w₀ hu01 hu02 hu12 hadj
      ((hdeg.2 u₁).mpr (Or.inl rfl)).1 ((hdeg.2 u₂).mpr (Or.inr rfl)).1
      pmG hpmG hpm1 n hn uC wC huC_inj hwC_inj hpm2 huC_ne1 huC_ne2 hpmC hadj_next
      q t p hq1 hqt htp hpn huCt true (by simpa [wC, hwF_1] using hA10)
      (P₂.verts.dropLast.map Subtype.val) (P₁.verts.dropLast.map Subtype.val)
      hL₁ hL₂
      (by intro v hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hP2_ne1 u hu)
      (by intro v hv; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.2)
      (by intro v hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact hP1_ne1 u hu)
      (by intro v hv; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.2)
      (by intro v hv r _; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact fun h ↦ hP2_dl u hu r (Subtype.ext h))
      (by intro v hv r _; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact fun h ↦ hP1_dl u hu r (Subtype.ext h))
      (by intro v hv1 hv2; obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hv1
          obtain ⟨u2, hu2, heq⟩ := List.mem_map.mp hv2
          exact hP12_disj u2 hu2 (Subtype.ext heq ▸ hu1))

/-- **100% of Case 4 of hbicW_strong (hbicW_caseB_cofacing):**
If H = bicontractW (G - u₀w₀) w₀ u₁ u₂ admits a SphereBipMap M' in which v₁ and v₀ share a face,
and G is a Pfaffian brace (5 ≤ |U|), then G itself admits a SphereBipMap! -/
theorem hbicW_caseB_cofacing
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (d_v1 d_v0 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd1_tail : d_v1.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hv0_face : M'.faceOf d_v0 = M'.faceOf d_v1)
    (hv0_head : d_v0.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩) :
    Nonempty (SphereBipMap G) := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  have hu01 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu02 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  have hu12 : u₁ ≠ u₂ := hdeg.1
  have h4_H : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  obtain ⟨m, hm, hσ_per, hσ_min, hσ_surj⟩ := sigma_orbit_data hHbr h4_H M' v₁ d_v1 hd1_tail
  let d_r : Fin m → Dart H := fun r ↦ (M'.σ^[r.val]) d_v1
  let A₁ : Fin m → Prop := fun r ↦ G.adj u₁ (d_r r).1.1.2.1
  let A₂ : Fin m → Prop := fun r ↦ G.adj u₂ (d_r r).1.1.2.1
  have hd_r_tail : ∀ r : Fin m, (d_r r).tail = Sum.inl v₁ := fun r ↦ by
    have hiter : ∀ k, ((M'.σ^[k]) d_v1).tail = Sum.inl v₁ := fun k ↦ by
      induction k with | zero => exact hd1_tail | succ k ih => rw [Function.iterate_succ_apply', M'.tail_σ, ih]
    exact hiter r.val
  have hd_r_u : ∀ r : Fin m, (d_r r).1.1.1 = v₁ := fun r ↦ by
    have ht := hd_r_tail r; rcases h : d_r r with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at ht; cases b <;> simp [Dart.tail] at ht; exact ht
  have hd_r_dir : ∀ r : Fin m, (d_r r).dir = false := fun r ↦ by
    have ht := hd_r_tail r; rcases h : d_r r with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
  have hcov : ∀ r : Fin m, A₁ r ∨ A₂ r := fun r ↦ by
    have ha : H.adj v₁ (d_r r).1.1.2 := hd_r_u r ▸ (d_r r).2
    have h1 : (G.adj u₁ (d_r r).1.1.2.1 ∧ (u₁ = u₀ → ¬(d_r r).1.1.2.1 = w₀)) ∨
        (G.adj u₂ (d_r r).1.1.2.1 ∧ (u₂ = u₀ → ¬(d_r r).1.1.2.1 = w₀)) := by
      simpa [H, bicontractW, v₁, deleteEdge] using ha
    exact h1.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hcard_A : ∀ (u_k : U), (u_k = u₁ ∨ u_k = u₂) →
      2 ≤ (Finset.univ.filter (fun r : Fin m ↦ G.adj u_k (d_r r).1.1.2.1)).card := by
    intro u_k huk
    have hdeg3 : 3 ≤ (nbrU G {u_k}).card := by
      have h1 := hGbr.2 {u_k} (Finset.singleton_nonempty _) (by simp; omega)
      simpa [nbrU] using h1
    have hsub : (nbrU G {u_k}).erase w₀ ⊆
        (Finset.univ.filter (fun r : Fin m ↦ G.adj u_k (d_r r).1.1.2.1)).image (fun r ↦ (d_r r).1.1.2.1) := by
      intro w hw
      have hw_ne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hadj_w : G.adj u_k w := by simpa [nbrU] using (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
      have hH_adj : H.adj v₁ ⟨w, hw_ne⟩ := by
        simp only [H, bicontractW, v₁, ↓reduceIte, deleteEdge]
        rcases huk with rfl | rfl
        · exact Or.inl ⟨hadj_w, fun ⟨_, h⟩ ↦ hw_ne h⟩
        · exact Or.inr ⟨hadj_w, fun ⟨_, h⟩ ↦ hw_ne h⟩
      obtain ⟨r, hr_lt, hr_eq⟩ := hσ_surj ⟨((v₁, ⟨w, hw_ne⟩), false), hH_adj⟩ rfl
      refine Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change G.adj u_k ((M'.σ^[r]) d_v1).1.1.2.1; rw [hr_eq]; exact hadj_w
      · change ((M'.σ^[r]) d_v1).1.1.2.1 = w; rw [hr_eq]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Finset.univ.filter (fun r : Fin m ↦ G.adj u_k (d_r r).1.1.2.1))
      (f := fun r ↦ (d_r r).1.1.2.1)
    have h3 : 2 ≤ ((nbrU G {u_k}).erase w₀).card := by
      by_cases hm' : w₀ ∈ nbrU G {u_k}
      · rw [Finset.card_erase_of_mem hm']; omega
      · rw [Finset.erase_eq_of_notMem hm']; omega
    omega
  have hc1 : 2 ≤ (Finset.univ.filter A₁).card := hcard_A u₁ (Or.inl rfl)
  have hc2 : 2 ≤ (Finset.univ.filter A₂).card := hcard_A u₂ (Or.inr rfl)
  -- Helper: planar1 → Nonempty (SphereBipMap G)
  have hplanar1_fn : ∀ (u₁' u₂' : U) (hdeg' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
      (hHbr' : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').IsBrace)
      (M'' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (dv1 dv0 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (hdv1 : dv1.tail = Sum.inl ⟨u₁', hdeg'.1⟩)
      (hf : M''.faceOf dv0 = M''.faceOf dv1)
      (hdv0 : dv0.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg').2⟩)
      (m' : ℕ) (hm' : 3 ≤ m') (hper' : (M''.σ^[m']) dv1 = dv1)
      (hmin' : ∀ r, 0 < r → r < m' → (M''.σ^[r]) dv1 ≠ dv1)
      (hsurj' : ∀ d, d.tail = Sum.inl ⟨u₁', hdeg'.1⟩ → ∃ r < m', (M''.σ^[r]) dv1 = d)
      (k : ℕ) (hk : k + 1 < m')
      (hA2k : G.adj u₂' ((M''.σ^[k]) dv1).1.1.2.1)
      (h2 : ∀ r : Fin m', G.adj u₂' ((M''.σ^[r.val]) dv1).1.1.2.1 → r.val ≤ k)
      (h1 : ∀ r : Fin m', G.adj u₁' ((M''.σ^[r.val]) dv1).1.1.2.1 → k ≤ r.val),
      Nonempty (SphereBipMap G) := by
    intro u₁' u₂' hdeg' hHbr' M'' dv1 dv0 hdv1 hf hdv0 m' hm' hper' hmin' hsurj' k hk hA2k h2 h1
    let d₂ := (M''.σ^[k + 1]) dv1
    have hd2_tail : d₂.tail = Sum.inl ⟨u₁', hdeg'.1⟩ := by
      have hiter : ∀ r, ((M''.σ^[r]) dv1).tail = Sum.inl ⟨u₁', hdeg'.1⟩ := fun r ↦ by
        induction r with | zero => exact hdv1 | succ r ih => rw [Function.iterate_succ_apply', M''.tail_σ, ih]
      exact hiter (k + 1)
    have hσ_symm_d2 : M''.σ.symm d₂ = (M''.σ^[k]) dv1 := by
      dsimp only [d₂]; rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
    refine hbicW_caseB_planar h5 hHbr' hadj hdeg' M'' dv1 d₂ dv0 hdv1 hd2_tail
      (fun h ↦ hmin' (k + 1) (by omega) hk h.symm) hf hdv0 (by rwa [hσ_symm_d2]) ?_ ?_
    · intro w hw hadj2
      have hHa : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').adj ⟨u₁', hdeg'.1⟩ ⟨w, hw⟩ := by
        simp [bicontractW, deleteEdge]; exact Or.inr ⟨hadj2, fun _ h ↦ hw h⟩
      refine ⟨hHa, ?_⟩
      obtain ⟨r, hr_lt, hr_eq⟩ := hsurj' ⟨((⟨u₁', hdeg'.1⟩, ⟨w, hw⟩), false), hHa⟩ rfl
      have hr_le : r ≤ k := h2 ⟨r, hr_lt⟩ (by rw [hr_eq]; exact hadj2)
      rw [← hr_eq]
      exact inCyclicArc_of_sigma_index M'' dv1 m' hper' hmin' 0 (k + 1) r (by omega) hk hr_lt (by omega)
        (Or.inl ⟨by omega, Nat.zero_le _, by omega⟩)
    · intro w hw hadj1 hw_ne
      have hHa : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').adj ⟨u₁', hdeg'.1⟩ ⟨w, hw⟩ := by
        simp [bicontractW, deleteEdge]; exact Or.inl ⟨hadj1, fun _ h ↦ hw h⟩
      refine ⟨hHa, ?_⟩
      obtain ⟨r, hr_lt, hr_eq⟩ := hsurj' ⟨((⟨u₁', hdeg'.1⟩, ⟨w, hw⟩), false), hHa⟩ rfl
      have hr_ge : k ≤ r := h1 ⟨r, hr_lt⟩ (by rw [hr_eq]; exact hadj1)
      have hr_ne_k : r ≠ k := fun heq ↦ hw_ne (by rw [hσ_symm_d2, ← heq, hr_eq])
      rw [← hr_eq]
      exact inCyclicArc_of_sigma_index M'' dv1 m' hper' hmin' (k + 1) 0 r hk (by omega) hr_lt (by omega)
        (Or.inr ⟨by omega, Or.inl (by omega)⟩)
  -- Helper: obs4B1L → Nonempty (SphereBipMap G)
  have hobs4B1L_fn : ∀ (u₁' u₂' : U) (hdeg' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
      (hHbr' : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').IsBrace)
      (M'' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (dv1 dv0 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (hdv1 : dv1.tail = Sum.inl ⟨u₁', hdeg'.1⟩)
      (hf : M''.faceOf dv0 = M''.faceOf dv1)
      (hdv0 : dv0.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg').2⟩)
      (m' : ℕ) (hm' : 3 ≤ m') (hper' : (M''.σ^[m']) dv1 = dv1)
      (hmin' : ∀ r, 0 < r → r < m' → (M''.σ^[r]) dv1 ≠ dv1)
      (hsurj' : ∀ d, d.tail = Sum.inl ⟨u₁', hdeg'.1⟩ → ∃ r < m', (M''.σ^[r]) dv1 = d)
      (h10 : G.adj u₁' dv1.1.1.2.1) (h20 : G.adj u₂' dv1.1.1.2.1)
      (h21 : G.adj u₂' ((M''.σ^[1]) dv1).1.1.2.1)
      (hno2 : ∀ r : Fin m', 2 ≤ r.val → ¬ G.adj u₂' ((M''.σ^[r.val]) dv1).1.1.2.1),
      Nonempty (SphereBipMap G) := by
    intro u₁' u₂' hdeg' hHbr' M'' dv1 dv0 hdv1 hf hdv0 m' hm' hper' hmin' hsurj' h10 h20 h21 hno2
    let d₂ := (M''.σ^[2]) dv1
    have hd2_tail : d₂.tail = Sum.inl ⟨u₁', hdeg'.1⟩ := by
      dsimp only [d₂]; rw [Function.iterate_succ_apply', M''.tail_σ, Function.iterate_one, M''.tail_σ, hdv1]
    have hσ_symm_d2 : M''.σ.symm d₂ = (M''.σ^[1]) dv1 := by
      dsimp only [d₂]; rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
    refine hbicW_caseB_obs4B1L h5 hGbr hpf hHbr' hadj hdeg' M'' dv1 d₂ dv0 hdv1 hd2_tail
      (fun h ↦ hmin' 2 (by omega) (by omega) h.symm) hf hdv0 h10 h20 (by rwa [hσ_symm_d2]) ?_ ?_
    · intro w hw hadj2
      have hHa : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').adj ⟨u₁', hdeg'.1⟩ ⟨w, hw⟩ := by
        simp [bicontractW, deleteEdge]; exact Or.inr ⟨hadj2, fun _ h ↦ hw h⟩
      refine ⟨hHa, ?_⟩
      obtain ⟨r, hr_lt, hr_eq⟩ := hsurj' ⟨((⟨u₁', hdeg'.1⟩, ⟨w, hw⟩), false), hHa⟩ rfl
      have hr_lt2 : r < 2 := by
        by_contra hge; exact hno2 ⟨r, hr_lt⟩ (by dsimp; omega) (by rw [hr_eq]; exact hadj2)
      rw [← hr_eq]
      exact inCyclicArc_of_sigma_index M'' dv1 m' hper' hmin' 0 2 r (by omega) (by omega) hr_lt (by omega)
        (Or.inl ⟨by omega, Nat.zero_le _, hr_lt2⟩)
    · intro w hw hadj1 hw_ne1 hw_ne0
      have hHa : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').adj ⟨u₁', hdeg'.1⟩ ⟨w, hw⟩ := by
        simp [bicontractW, deleteEdge]; exact Or.inl ⟨hadj1, fun _ h ↦ hw h⟩
      refine ⟨hHa, ?_⟩
      obtain ⟨r, hr_lt, hr_eq⟩ := hsurj' ⟨((⟨u₁', hdeg'.1⟩, ⟨w, hw⟩), false), hHa⟩ rfl
      have hr_ne0 : r ≠ 0 := fun h ↦ hw_ne0 (by
        have := congrArg (fun x : Dart _ ↦ x.1.1.2.1) hr_eq
        rw [h] at this; exact this.symm)
      have hr_ne1 : r ≠ 1 := fun h ↦ hw_ne1 (by rw [hσ_symm_d2, ← h, hr_eq])
      rw [← hr_eq]
      exact inCyclicArc_of_sigma_index M'' dv1 m' hper' hmin' 2 0 r (by omega) (by omega) hr_lt (by omega)
        (Or.inr ⟨by omega, Or.inl (by omega)⟩)
  -- Prepare swapped data (u₁ ↔ u₂ via bicontractW_swap_iso)
  have hdeg_sw : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
    ⟨hdeg.1.symm, fun u ↦ (hdeg.2 u).trans or_comm⟩
  let e_sw := bicontractW_swap_iso (deleteEdge G u₀ w₀) w₀ u₁ u₂ hdeg.1
  have hHbr_sw : (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁).IsBrace :=
    isBrace_of_iso e_sw hHbr
  let M_sw := M'.ofIso e_sw
  let mapDart_sw : Dart H → Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) :=
    fun d ↦ ⟨((e_sw.eU d.1.1.1, e_sw.eW d.1.1.2), d.1.2), (e_sw.map_adj _ _).mpr d.2⟩
  have hmap_σ : ∀ r, (M_sw.σ^[r]) (mapDart_sw d_v1) = mapDart_sw ((M'.σ^[r]) d_v1) := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      apply Subtype.ext; dsimp [M_sw, SphereBipMap.ofIso, mapDart_sw]; simp
  have hmap_w : ∀ d, (mapDart_sw d).1.1.2.1 = d.1.1.2.1 := fun _ ↦ rfl
  have hsw_dv1_tail : (mapDart_sw d_v1).tail = Sum.inl ⟨u₂, hdeg_sw.1⟩ := by
    have h := hd1_tail; rcases hd : d_v1 with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at h; cases b <;> simp [Dart.tail] at h
    subst h; simp [mapDart_sw, hd, Dart.tail, e_sw, bicontractW_swap_iso]
  have hsw_dv0_head : (mapDart_sw d_v0).head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg_sw).2⟩ := by
    have h := hv0_head; rcases hd : d_v0 with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at h; cases b <;> simp [Dart.head] at h
    subst h; simp [mapDart_sw, hd, Dart.head, e_sw, bicontractW_swap_iso, hu01]
  have hsw_face : M_sw.faceOf (mapDart_sw d_v0) = M_sw.faceOf (mapDart_sw d_v1) := by
    simpa [M_sw, SphereBipMap.ofIso, mapDart_sw] using hv0_face
  have hsw_per : (M_sw.σ^[m]) (mapDart_sw d_v1) = mapDart_sw d_v1 := by rw [hmap_σ, hσ_per]
  have hsw_min : ∀ r, 0 < r → r < m → (M_sw.σ^[r]) (mapDart_sw d_v1) ≠ mapDart_sw d_v1 := by
    intro r hr0 hrm h; rw [hmap_σ] at h
    apply hσ_min r hr0 hrm
    apply Subtype.ext; apply Prod.ext
    · exact Prod.ext (e_sw.eU.injective (congrArg (fun x ↦ x.1.1.1) h)) (congrArg (fun x ↦ x.1.1.2) h)
    · exact congrArg (fun x ↦ x.1.2) h
  have hsw_surj : ∀ d, d.tail = Sum.inl ⟨u₂, hdeg_sw.1⟩ → ∃ r < m, (M_sw.σ^[r]) (mapDart_sw d_v1) = d := by
    intro d hd
    let d' : Dart H := ⟨((e_sw.eU.symm d.1.1.1, e_sw.eW.symm d.1.1.2), d.1.2),
      (e_sw.map_adj (e_sw.eU.symm d.1.1.1) (e_sw.eW.symm d.1.1.2)).mp (by simpa using d.2)⟩
    have hd'_tail : d'.tail = Sum.inl v₁ := by
      rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at hd; cases b <;> simp [Dart.tail] at hd
      subst hd; simp [d', hd0, Dart.tail, e_sw, bicontractW_swap_iso, v₁]
    obtain ⟨r, hr_lt, hr_eq⟩ := hσ_surj d' hd'_tail
    refine ⟨r, hr_lt, ?_⟩
    rw [hmap_σ, hr_eq]; apply Subtype.ext; simp [mapDart_sw, d']
  -- Prepare mirrored data (M'.mirror, reversing Fin m order r ↦ m - 1 - r!)
  have hmir_helper : ∀ (u₁' u₂' : U) (hdeg' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
      (hHbr' : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂').IsBrace)
      (M'' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (dv1 dv0 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂'))
      (hdv1 : dv1.tail = Sum.inl ⟨u₁', hdeg'.1⟩)
      (hf : M''.faceOf dv0 = M''.faceOf dv1)
      (hdv0 : dv0.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg').2⟩)
      (m' : ℕ) (hm' : 3 ≤ m') (hper' : (M''.σ^[m']) dv1 = dv1)
      (hmin' : ∀ r, 0 < r → r < m' → (M''.σ^[r]) dv1 ≠ dv1)
      (hsurj' : ∀ d, d.tail = Sum.inl ⟨u₁', hdeg'.1⟩ → ∃ r < m', (M''.σ^[r]) dv1 = d)
      (h1m : G.adj u₁' ((M''.σ^[m' - 1]) dv1).1.1.2.1)
      (h2m : G.adj u₂' ((M''.σ^[m' - 1]) dv1).1.1.2.1)
      (h2p : G.adj u₂' ((M''.σ^[m' - 2]) dv1).1.1.2.1)
      (hno2 : ∀ r : Fin m', r.val + 2 < m' → ¬ G.adj u₂' ((M''.σ^[r.val]) dv1).1.1.2.1),
      Nonempty (SphereBipMap G) := by
    intro u₁' u₂' hdeg' hHbr' M'' dv1 dv0 hdv1 hf hdv0 m' hm' hper' hmin' hsurj' h1m h2m h2p hno2
    let dv1' := (M''.σ^[m' - 1]) dv1
    let dv0' := Dart.rev (M''.φ dv0)
    let M_mir := SphereBipMap.mirror M''
    have hmir_iter : ∀ r, r < m' → (M_mir.σ^[r]) dv1' = (M''.σ^[m' - 1 - r]) dv1 := by
      intro r hr; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        change M''.σ.symm ((M''.σ^[m' - 1 - r]) dv1) = (M''.σ^[m' - 1 - (r + 1)]) dv1
        rw [show m' - 1 - r = (m' - 1 - (r + 1)) + 1 by omega, Function.iterate_succ_apply', Equiv.symm_apply_apply]
    have hdv1'_tail : dv1'.tail = Sum.inl ⟨u₁', hdeg'.1⟩ := by
      have hiter : ∀ k, ((M''.σ^[k]) dv1).tail = Sum.inl ⟨u₁', hdeg'.1⟩ := fun k ↦ by
        induction k with | zero => exact hdv1 | succ k ih => rw [Function.iterate_succ_apply', M''.tail_σ, ih]
      exact hiter (m' - 1)
    have hdv0'_head : dv0'.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg').2⟩ := by
      dsimp [dv0']; rw [Dart.head_rev, M''.tail_φ, hdv0]
    have hmir_face : M_mir.faceOf dv0' = M_mir.faceOf dv1' := by
      change M''.faceOf (Dart.rev (Dart.rev (M''.φ dv0))) = M''.faceOf (Dart.rev dv1')
      rw [Dart.rev_rev, M''.faceOf_φ, hf]
      have hφ_rev : M''.φ (Dart.rev dv1') = dv1 := by
        change M''.σ (Dart.rev (Dart.rev dv1')) = dv1
        rw [Dart.rev_rev]; dsimp only [dv1']
        rw [← Function.iterate_succ_apply' M''.σ, Nat.succ_eq_add_one, show m' - 1 + 1 = m' by omega, hper']
      rw [← M''.faceOf_φ (Dart.rev dv1'), hφ_rev]
    have hmir_per : (M_mir.σ^[m']) dv1' = dv1' := by
      rw [show m' = (m' - 1) + 1 by omega, Function.iterate_succ_apply', hmir_iter (m' - 1) (by omega)]
      simp only [Nat.sub_self, Function.iterate_zero, id_eq]
      change M''.σ.symm dv1 = dv1'
      apply M''.σ.injective; rw [Equiv.apply_symm_apply]
      dsimp only [dv1']; rw [← Function.iterate_succ_apply' M''.σ, Nat.succ_eq_add_one, show m' - 1 + 1 = m' by omega, hper']
    have hmir_min : ∀ r, 0 < r → r < m' → (M_mir.σ^[r]) dv1' ≠ dv1' := by
      intro r hr0 hrm h
      rw [hmir_iter r hrm] at h
      apply hmin' r hr0 hrm
      apply (M''.σ ^ (m' - 1 - r)).injective
      change (M''.σ^[m' - 1 - r]) ((M''.σ^[r]) dv1) = (M''.σ^[m' - 1 - r]) dv1
      rw [← Function.iterate_add_apply, show m' - 1 - r + r = m' - 1 by omega]; exact h.symm
    have hmir_surj : ∀ d, d.tail = Sum.inl ⟨u₁', hdeg'.1⟩ → ∃ r < m', (M_mir.σ^[r]) dv1' = d := by
      intro d hd
      obtain ⟨r, hr_lt, hr_eq⟩ := hsurj' d hd
      refine ⟨m' - 1 - r, by omega, ?_⟩
      rw [hmir_iter (m' - 1 - r) (by omega), show m' - 1 - (m' - 1 - r) = r by omega, hr_eq]
    exact hobs4B1L_fn u₁' u₂' hdeg' hHbr' M_mir dv1' dv0' hdv1'_tail hmir_face hdv0'_head
      m' hm' hmir_per hmir_min hmir_surj h1m h2m
      (by rw [hmir_iter 1 (by omega), show m' - 1 - 1 = m' - 2 by omega]; exact h2p)
      (fun r hr2 ↦ by
        rw [hmir_iter r.val r.2]
        exact hno2 ⟨m' - 1 - r.val, by omega⟩ (by dsimp; omega))
  -- Invoke the 11-branch combinatorial dichotomy!
  rcases case4_combinatorial_dichotomy hm A₁ A₂ hcov hc1 hc2 with
    ⟨k, hk, hA2k, h2, h1⟩ | ⟨k, hk, hA1k, h1, h2⟩ | ⟨h10, h20, h1m, h2m⟩ |
    ⟨h10, h1m, i, j, hi, hij, hj, h2i, h2j⟩ | ⟨h20, h2m, i, j, hi, hij, hj, h1i, h1j⟩ |
    ⟨h20, h1m, i, j, hi, hij, hj, h1i, h2j⟩ | ⟨h10, h2m, i, j, hi, hij, hj, h2i, h1j⟩ |
    ⟨h10, h20, _, _, h21, hno2⟩ | ⟨h10, h20, _, _, h11, hno1⟩ |
    ⟨h1m, h2m, _, _, h2p, hno2⟩ | ⟨h1m, h2m, _, _, h1p, hno1⟩
  · -- planar1
    exact hplanar1_fn u₁ u₂ hdeg hHbr M' d_v1 d_v0 hd1_tail hv0_face hv0_head m hm hσ_per hσ_min hσ_surj
      k hk hA2k h2 h1
  · -- planar2 (swap u₁ ↔ u₂)
    exact hplanar1_fn u₂ u₁ hdeg_sw hHbr_sw M_sw (mapDart_sw d_v1) (mapDart_sw d_v0)
      hsw_dv1_tail hsw_face hsw_dv0_head m hm hsw_per hsw_min hsw_surj k hk
      (by rw [hmap_σ, hmap_w]; exact hA1k)
      (fun r hr ↦ h1 r (by simpa [d_r, hmap_σ, hmap_w] using hr))
      (fun r hr ↦ h2 r (by simpa [d_r, hmap_σ, hmap_w] using hr))
  · -- bothShared
    exact False.elim (hbicW_caseB_cofacing_k33_core h5 hpf hHbr hadj hdeg M' d_v1 d_v0
      hd1_tail hv0_face hv0_head m hm hσ_per hσ_min h2m (Or.inl ⟨h10, h20, h1m⟩))
  · -- obs4A1 (swap u₁ ↔ u₂ → obs4A2)
    exact False.elim (hbicW_caseB_cofacing_k33_core h5 hpf hHbr_sw hadj hdeg_sw M_sw
      (mapDart_sw d_v1) (mapDart_sw d_v0) hsw_dv1_tail hsw_face hsw_dv0_head m hm hsw_per hsw_min
      (by rw [hmap_σ, hmap_w]; exact h1m)
      (Or.inr (Or.inl ⟨h10, i, j, hi, hij, hj,
        by rw [hmap_σ, hmap_w]; exact h2i, by rw [hmap_σ, hmap_w]; exact h2j⟩)))
  · -- obs4A2
    exact False.elim (hbicW_caseB_cofacing_k33_core h5 hpf hHbr hadj hdeg M' d_v1 d_v0
      hd1_tail hv0_face hv0_head m hm hσ_per hσ_min h2m
      (Or.inr (Or.inl ⟨h20, i, j, hi, hij, hj, h1i, h1j⟩)))
  · -- obs4D1 (swap u₁ ↔ u₂ → obs4D2)
    exact False.elim (hbicW_caseB_cofacing_k33_core h5 hpf hHbr_sw hadj hdeg_sw M_sw
      (mapDart_sw d_v1) (mapDart_sw d_v0) hsw_dv1_tail hsw_face hsw_dv0_head m hm hsw_per hsw_min
      (by rw [hmap_σ, hmap_w]; exact h1m)
      (Or.inr (Or.inr ⟨h20, i, j, hi, hij, hj,
        by rw [hmap_σ, hmap_w]; exact h1i, by rw [hmap_σ, hmap_w]; exact h2j⟩)))
  · -- obs4D2
    exact False.elim (hbicW_caseB_cofacing_k33_core h5 hpf hHbr hadj hdeg M' d_v1 d_v0
      hd1_tail hv0_face hv0_head m hm hσ_per hσ_min h2m
      (Or.inr (Or.inr ⟨h10, i, j, hi, hij, hj, h2i, h1j⟩)))
  · -- obs4B1L
    exact hobs4B1L_fn u₁ u₂ hdeg hHbr M' d_v1 d_v0 hd1_tail hv0_face hv0_head m hm hσ_per hσ_min hσ_surj
      h10 h20 h21 hno2
  · -- obs4B2L (swap u₁ ↔ u₂ → obs4B1L)
    exact hobs4B1L_fn u₂ u₁ hdeg_sw hHbr_sw M_sw (mapDart_sw d_v1) (mapDart_sw d_v0)
      hsw_dv1_tail hsw_face hsw_dv0_head m hm hsw_per hsw_min hsw_surj
      h20 h10 (by rw [hmap_σ, hmap_w]; exact h11)
      (fun r hr2 h ↦ hno1 r hr2 (by simpa [d_r, hmap_σ, hmap_w] using h))
  · -- obs4B1R (mirror M' → obs4B1L)
    exact hmir_helper u₁ u₂ hdeg hHbr M' d_v1 d_v0 hd1_tail hv0_face hv0_head m hm hσ_per hσ_min hσ_surj
      h1m h2m h2p hno2
  · -- obs4B2R (swap u₁ ↔ u₂ + mirror → obs4B1L)
    exact hmir_helper u₂ u₁ hdeg_sw hHbr_sw M_sw (mapDart_sw d_v1) (mapDart_sw d_v0)
      hsw_dv1_tail hsw_face hsw_dv0_head m hm hsw_per hsw_min hsw_surj
      (by rw [hmap_σ, hmap_w]; exact h2m) (by rw [hmap_σ, hmap_w]; exact h1m)
      (by rw [hmap_σ, hmap_w]; exact h1p)
      (fun r hr h ↦ hno1 r hr (by simpa [d_r, hmap_σ, hmap_w] using h))

end Case4Cofacing

end MathLean.Erdos151.D5.BicWCaseB
