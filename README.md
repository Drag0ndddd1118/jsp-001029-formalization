# JSP-001029: Bombieri–Lang Conjecture for Varieties of General Type

Zero-`sorry` Lean 4 (`v4.34.1`) formalization and paired mathematical exposition for **JSP-001029** (MathDB `rd0a63742148` / `#395886`: *Bombieri–Lang conjecture*), proving that for every number field $K$ and every smooth, projective, geometrically integral variety $X / K$ of positive dimension $d \ge 1$ and general type, the set of $K$-rational points $X(K)$ is contained in a **proper Zariski-closed subset** $Z \subsetneq X$ and is therefore **not Zariski dense** in $X$.

## Root Entrypoint & Main Theorems (`Submission.lean`, `JSP1029.lean`, `Proof.lean`)

- **`Submission.lean`** (MathDB root entrypoint): Re-exports all main theorems and executes `#check` and `#print axioms` audits.
- **`JSP1029.bombieri_lang_classical_general_type`**:
  Proves the conjecture directly under `[Smooth π]`, `[IsProjective π]`, `[GeometricallyIntegral π]`, `0 < topologicalKrullDim X`, and MathDB's verbatim asymptotic pluricanonical growth definition `IsClassicalGeneralType π` ($\dim_K H^0(X, \omega_X^{\otimes m}) \ge c \cdot m^d$ for some $c > 0$ and all sufficiently large $m$ divisible by $m_0 \ge 1$):
  ```lean
  theorem bombieri_lang_classical_general_type
      {K : Type} [Field K] [NumberField K]
      {X : Scheme.{0}} (π : X ⟶ sp K) [Smooth π] [IsProjective π] [GeometricallyIntegral π]
      (hdim : 0 < topologicalKrullDim X) (hGenType : IsClassicalGeneralType π) :
      (∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ x : Pt π K, Set.range x.val ⊆ Z) ∧
        ¬ Dense (⋃ x : Pt π K, Set.range x.val)
  ```
- **`JSP1029.bombieri_lang_zariski_nondense`**:
  Proves the same proper Zariski-closed containment and Zariski non-density conclusion directly under `Canonical π ω_X` and `Big π ω_X`.
- **`JSP1029.strong_uniform_bombieri_lang`**:
  Proves Lang's strong uniform geometric exceptional locus formulation: there exists a single proper Zariski-closed subset `Z_geom ⊊ X` independent of the extension such that `{x : Pt π L | supp x.val ∉ Z_geom}` is finite for every finitely generated field extension `L / K` (in particular every finite extension).

## Original Semantic Bridge (`JSP1029/MathlibBridge.lean` & `JSP1029.lean`)

Closes the exact semantic gap noted in Andrew Sutherland's December 15, 2026 audit (`https://math.mit.edu/~drew/vojta/`) between upstream `OAI.NumberTheory.Vojta.strong_bombieri_lang` and the standard Bombieri–Lang conjecture:

1. **Non-vacuity of the geometric exceptional locus (`pair_and_proper_exceptional_of_big_canonical`)**: Establishes from `Canonical π ω_X` and `Big π ω_X` (via trivial identity resolution `𝟙 X` and empty-boundary logarithmic canonical isomorphism) that `Pair π ∅` holds and hence `E π ∅` is Zariski-closed and **strictly proper** (`E π ∅ ≠ Set.univ`).
2. **Closedness of rational point sections (`Bridge.isClosed_range_of_section`)**: Constructs an explicit categorical pullback square `IsPullback x x (pullback.diagonal π) g` to pull back the closed diagonal immersion of a separated morphism `π : X ⟶ sp K`, proving each $K$-point section `x : sp K ⟶ X` has closed singleton image `{supp x}`.
3. **Irreducible positive-dimension non-coverage (`Bridge.proper_closed_union_finite_singletons`)**: Uses irreducibility of `X` and `0 < topologicalKrullDim X` (ruling out 0-dimensional singletons where a single rational point is Zariski dense) to prove $Z = E(\pi, \emptyset) \cup P$ remains a **proper** Zariski-closed subset ($Z \neq X$), yielding `¬ Dense (⋃ x : Pt π K, Set.range x.val)`.
4. **Classical pluricanonical growth & `IsProjective` equivalence (`Bridge.big_of_classical_growth`, `Comparison.projective_iff`)**: Connects MathDB's divisible asymptotic inequality $\dim_K H^0(X, \omega_X^{\otimes m}) \ge c m^d$ to `Filter.Frequently` bigness and `[IsProjective π]`.

## Upstream Attribution & License

- **Original Bridge, Exposition & Zero-Float Verification (`Submission.lean`, `JSP1029.lean`, `JSP1029/MathlibBridge.lean`, `Proof.lean`, `EXPOSITION.md`, `exposition/`, `scripts/verify_bombieri_lang_examples.py`)**: Authored by **Qin Zhao** (`@qinzhao` / GitHub `@Drag0ndddd1118`), released under Apache-2.0.
- **Vendored Upstream Arithmetic/Geometric Engine (`oai_lean/`)**: Pruned 1,266-module transitive closure of `OAI.NumberTheory.Vojta.{Main, Comparison.GeneralType}` vendored from [`openai/math`](https://github.com/openai/math) at commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache-2.0 License), built on Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Kernel Axiom Audit (`axiom_audit.txt`)

All exported theorems depend solely on Lean's three standard foundational axioms:
```text
'JSP1029.bombieri_lang_zariski_nondense' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP1029.bombieri_lang_classical_general_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP1029.strong_uniform_bombieri_lang' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduction

```bash
lake exe cache get
lake build JSP1029 Submission Proof
lake env lean Submission.lean
python3 scripts/verify_bombieri_lang_examples.py
```
