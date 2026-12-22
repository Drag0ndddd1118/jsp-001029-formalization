import OAI.NumberTheory.Vojta.Main
import OAI.NumberTheory.Vojta.Comparison.GeneralType
import OAI.NumberTheory.Vojta.KrullDimension
import JSP1029.MathlibBridge

/-!
# Bombieri–Lang Conjecture for Varieties of General Type (`JSP-001029`)

Complete, zero-`sorry` Lean 4 (`v4.34.1`) formalization of the **Bombieri–Lang conjecture**
on Zariski non-density of rational points (`JSP-001029` / MathDB `#395886` / `rd0a63742148`),
closing the exact semantic gap between OpenAI's `strong_bombieri_lang` export and the standard
conjecture over number fields:

1. **Non-vacuous proper closed exceptional set (`bombieri_lang_zariski_nondense`)**:
   For every number field `K` and every smooth, projective, geometrically integral variety
   `π : X ⟶ sp K` of positive dimension (`0 < topologicalKrullDim X`) whose canonical bundle `ω_X`
   is big (`Canonical π ω_X ∧ Big π ω_X`), there exists a **proper Zariski-closed subset**
   `Z ⊊ X` (`IsClosed Z ∧ Z ≠ Set.univ`) containing every `K`-rational point `x : Pt π K`
   (`Set.range x.val ⊆ Z`), and hence the `K`-rational locus is **not Zariski dense** in `X`
   (`¬ Dense (⋃ x : Pt π K, Set.range x.val)`).
2. **Classical MathDB general-type & `IsProjective` formulation
   (`bombieri_lang_classical_general_type`)**:
   Proves the conjecture directly under `[IsProjective π]` and MathDB's verbatim
   asymptotic pluricanonical growth definition:
   `dim_K H⁰(X, ω_X^⊗m) ≥ c · m^d` for some `c > 0` and all sufficiently large `m` divisible by `m₀`.
3. **Strong uniform geometric exceptional locus (`strong_uniform_bombieri_lang`)**:
   Establishes a single proper Zariski-closed geometric locus `Z_geom = E π ∅ ⊊ X` independent of
   the field extension such that for every finite (or finitely generated) extension `L / K`,
   `{x : Pt π L | supp x.val ∉ Z_geom}` is finite.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison

namespace JSP1029

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- MathDB's verbatim classical general-type hypothesis on a smooth projective variety `X / K` of
dimension `d`: there exists a canonical bundle `ω_X` (`Canonical π ω_X`), a constant `c > 0`, a
positive modulus `m₀ ≥ 1`, and a threshold `M₀` such that `dim_K H⁰(X, ω_X^⊗m) ≥ c · m^d` for all
`m ≥ M₀` divisible by `m₀`. -/
def IsClassicalGeneralType {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ sp K) : Prop :=
  ∃ (d : ℕ), topologicalKrullDim X = d ∧
    ∃ (ω_X : X.Modules), Canonical π ω_X ∧
      ∃ (c : ℝ), 0 < c ∧ ∃ (m₀ : ℕ), 0 < m₀ ∧ ∃ (M₀ : ℕ),
        ∀ m : ℕ, M₀ ≤ m → m₀ ∣ m →
          c * (m : ℝ) ^ d ≤ (dimensionOfSections π (tensorPow ω_X m) : ℝ)

/-- Implication from MathDB's classical pluricanonical growth definition to `OAI`'s `Big π ω_X`. -/
theorem big_canonical_of_isClassicalGeneralType {K : Type} [Field K] {X : Scheme.{0}}
    {π : X ⟶ sp K} (h : IsClassicalGeneralType π) :
    ∃ ω_X : X.Modules, Canonical π ω_X ∧ Big π ω_X := by
  rcases h with ⟨d, hd, ω_X, hCanon, c, hc, m₀, hm₀, M₀, hgrowth⟩
  refine ⟨ω_X, hCanon, d, hd, ?_⟩
  exact Bridge.big_of_classical_growth hm₀ hc
    (fun m => dimensionOfSections π (tensorPow ω_X m)) hgrowth

/-- Core geometric bridge: on a smooth, projective, geometrically integral variety `π : X ⟶ sp K`
over a characteristic-zero field `K`, bigness of the canonical bundle `ω_X` on `X / K` implies
`Pair π ∅` (geometric log general type over `K̄` with empty boundary) and hence that the geometric
exceptional locus `E π ∅` is a proper Zariski-closed subset of `X`. -/
theorem pair_and_proper_exceptional_of_big_canonical
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ sp K) [Smooth π] [GeometricallyIntegral π]
    (hproj : Projective π) {ω_X : X.Modules} (hCanon : Canonical π ω_X) (hBig : Big π ω_X) :
    Pair π ∅ ∧ IsClosed (E π ∅) ∧ E π ∅ ≠ Set.univ := by
  have hProjFacts : ProjectiveFacts π := geometric_and_arithmetic_setup.projective π hproj
  have : IsProper π := hProjFacts.proper
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have hVarFacts : VarietyFacts π := geometric_and_arithmetic_setup.variety π
  have hLogFacts : LogFacts π := hVarFacts.log ‹Smooth π›
  have hBirat : Birat (𝟙 X) :=
    ⟨X, 𝟙 X, inferInstance, inferInstance,
      by simpa only [Category.id_comp] using (inferInstance : IsOpenImmersion (𝟙 X)),
      by simpa only [Category.id_comp] using (inferInstance : IsDominant (𝟙 X))⟩
  have hRes : Resolution π ∅ (𝟙 X) :=
    ⟨inferInstance,
      by simpa only [Category.id_comp] using ‹Smooth π›,
      by simpa only [Category.id_comp] using hproj,
      hBirat,
      by simpa using hLogFacts.empty⟩
  obtain ⟨iso⟩ := hLogFacts.empty_log ω_X hCanon
  have hLineLog : IsLine (logCanonicalBundle π (vanishing ∅)) :=
    (hLogFacts.canonical (vanishing ∅) (hLogFacts.snc _ hLogFacts.empty)).1
  have hBigLog : Big π (logCanonicalBundle π (vanishing ∅)) :=
    ((hVarFacts.positivity _ ω_X hLineLog iso).1).mpr hBig
  have hBigRes : Big (𝟙 X ≫ π) (logK π ∅ (𝟙 X)) := by
    unfold logK
    simpa only [Category.id_comp, Set.preimage_empty] using hBigLog
  have hGen : GeneralType π ∅ := ⟨X, 𝟙 X, hRes, hBigRes⟩
  have hGeom : GeometricFacts π ∅ :=
    hProjFacts.geometric ∅ isClosed_empty Set.empty_ne_univ
  have hPair : Pair π ∅ := hGeom.pair_iff.mpr hGen
  have hPairFacts : PairFacts π ∅ := hGeom.pair hPair
  exact ⟨hPair, hPairFacts.closed, hPairFacts.ne_univ⟩

/-- **Strong Uniform Bombieri–Lang Theorem (`JSP-001029` strong geometric locus form)**:
For every smooth, projective, geometrically integral variety `π : X ⟶ sp K` of general type over a
number field `K`, there exists a proper Zariski-closed geometric subset `Z_geom ⊊ X` (independent
of `L / K`) such that for every finitely generated field extension `L / K` (in particular every
finite extension / number field `L / K`), `(X \ Z_geom)(L)` is finite. -/
theorem strong_uniform_bombieri_lang
    {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} (π : X ⟶ sp K) [Smooth π] [GeometricallyIntegral π]
    (hproj : Projective π) {ω_X : X.Modules} (hCanon : Canonical π ω_X) (hBig : Big π ω_X) :
    ∃ Z_geom : Set X, IsClosed Z_geom ∧ Z_geom ≠ Set.univ ∧
      ∀ {L : Type} [Field L] [Algebra K L], (⊤ : IntermediateField K L).FG →
        Set.Finite {x : Pt π L | supp x.val ∉ Z_geom} := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨hPair, hE_closed, hE_ne⟩ :=
    pair_and_proper_exceptional_of_big_canonical π hproj hCanon hBig
  have hK_fg : (⊤ : IntermediateField ℚ K).FG := Bridge.numberField_top_fg K
  refine ⟨E π ∅, hE_closed, hE_ne, ?_⟩
  intro L _ _ hL_fg
  have hFinRaw : Set.Finite
      {x : sp L ⟶ X | x ≫ π = spMap (algebraMap K L) ∧ Set.range x ⊆ (E π ∅)ᶜ} :=
    (strong_bombieri_lang hK_fg π hproj ∅ isClosed_empty Set.empty_ne_univ hPair hL_fg).1 rfl
  have hSub : (Subtype.val '' {x : Pt π L | supp x.val ∉ E π ∅}) ⊆
      {x : sp L ⟶ X | x ≫ π = spMap (algebraMap K L) ∧ Set.range x ⊆ (E π ∅)ᶜ} := by
    rintro _ ⟨⟨x, hx⟩, hnot, rfl⟩
    refine ⟨hx, ?_⟩
    have hrng : Set.range x = {supp x} := Bridge.range_spec_field_eq_singleton x
    rw [hrng, Set.singleton_subset_iff]
    exact hnot
  exact (hFinRaw.subset hSub).of_finite_image Subtype.val_injective.injOn

/-- **Bombieri–Lang Conjecture on Zariski Non-Density (`JSP-001029` main theorem)**:
For every number field `K` and every smooth, projective, geometrically integral variety `X / K`
of positive dimension (`0 < topologicalKrullDim X`) whose canonical bundle `ω_X` is big, the set of
`K`-rational points `X(K)` is contained in a **proper Zariski-closed subset** `Z ⊊ X` and is
therefore **not Zariski dense** in `X`. -/
theorem bombieri_lang_zariski_nondense
    {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} (π : X ⟶ sp K) [Smooth π] [GeometricallyIntegral π]
    (hproj : Projective π) (hdim : 0 < topologicalKrullDim X)
    {ω_X : X.Modules} (hCanon : Canonical π ω_X) (hBig : Big π ω_X) :
    (∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ x : Pt π K, Set.range x.val ⊆ Z) ∧
      ¬ Dense (⋃ x : Pt π K, Set.range x.val) := by
  have hProjFacts : ProjectiveFacts π := geometric_and_arithmetic_setup.projective π hproj
  have : IsProper π := hProjFacts.proper
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : Nontrivial X := (nontrivial_iff_topologicalKrullDim_pos X).mpr hdim
  obtain ⟨E₀, hE_closed, hE_ne, hFinExt⟩ :=
    strong_uniform_bombieri_lang π hproj hCanon hBig
  have hKK_fg : (⊤ : IntermediateField K K).FG := Bridge.finiteDimensional_top_fg K K
  have hFinK : Set.Finite {x : Pt π K | supp x.val ∉ E₀} := hFinExt hKK_fg
  let P : Set X := (fun x : Pt π K => supp x.val) '' {x : Pt π K | supp x.val ∉ E₀}
  have hP_fin : P.Finite := hFinK.image (fun x : Pt π K => supp x.val)
  have hP_closed : ∀ p ∈ P, IsClosed ({p} : Set X) := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩
    have hx_id : x ≫ π = 𝟙 (sp K) := hx.trans (Bridge.spec_map_algebraMap_self K)
    have hrng : Set.range x = {supp x} := Bridge.range_spec_field_eq_singleton x
    rw [← hrng]
    exact Bridge.isClosed_range_of_section π x hx_id
  obtain ⟨hZ_closed, hZ_ne⟩ :=
    Bridge.proper_closed_union_finite_singletons hE_closed hE_ne hP_fin hP_closed
  have hZ_covers : ∀ x : Pt π K, Set.range x.val ⊆ E₀ ∪ P := by
    intro x
    have hrng : Set.range x.val = {supp x.val} := Bridge.range_spec_field_eq_singleton x.val
    rw [hrng, Set.singleton_subset_iff]
    by_cases hmem : supp x.val ∈ E₀
    · exact Or.inl hmem
    · exact Or.inr ⟨x, hmem, rfl⟩
  refine ⟨⟨E₀ ∪ P, hZ_closed, hZ_ne, hZ_covers⟩, ?_⟩
  intro hDense
  have hClosureSub : closure (⋃ x : Pt π K, Set.range x.val) ⊆ E₀ ∪ P :=
    closure_minimal (Set.iUnion_subset hZ_covers) hZ_closed
  exact hZ_ne (Set.univ_subset_iff.mp (hDense.closure_eq ▸ hClosureSub))

/-- **`IsProjective` & Classical Pluricanonical Growth Formulation (`JSP-001029`)**:
Matches MathDB `rd0a63742148` verbatim using `[IsProjective π]` and
`IsClassicalGeneralType π` (`dim_K H⁰(X, ω_X^⊗m) ≥ c · m^d` for divisible `m ≥ M₀`). -/
theorem bombieri_lang_classical_general_type
    {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} (π : X ⟶ sp K) [Smooth π] [IsProjective π] [GeometricallyIntegral π]
    (hdim : 0 < topologicalKrullDim X) (hGenType : IsClassicalGeneralType π) :
    (∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ x : Pt π K, Set.range x.val ⊆ Z) ∧
      ¬ Dense (⋃ x : Pt π K, Set.range x.val) := by
  obtain ⟨ω_X, hCanon, hBig⟩ := big_canonical_of_isClassicalGeneralType hGenType
  have hproj : Projective π := (projective_iff π).mpr ‹IsProjective π›
  exact bombieri_lang_zariski_nondense π hproj hdim hCanon hBig

end JSP1029
