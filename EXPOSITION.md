# Closing the Non-Vacuity & Base-Change Gap in the Bombieri–Lang Conjecture (`JSP-001029`)

**Author:** Qin Zhao (`@Drag0ndddd1118` · MathDB: `/users/qinzhao`)  
**Target Problem:** `JSP-001029` · *Bombieri–Lang conjecture for varieties of general type* (MathDB `#395886` / `rd0a63742148`)  
**Toolchain:** Lean 4 (`leanprover/lean4:v4.34.1`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, zero `sorry`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`)

## 1. The Mathematical Problem and Why Higher Dimensions Differ from Curves

For a smooth projective geometrically connected curve $C / K$ of genus $g \ge 2$ over a number field $K$, the canonical bundle $\omega_C$ has degree $2g - 2 > 0$, and Mordell's conjecture (Faltings' theorem) states that $C(K)$ is **finite**.

In dimension $d = \dim X \ge 2$, finiteness of $X(K)$ fails even for smooth projective varieties of general type: a smooth quintic surface $X_1 : x_0^5 + x_1^5 + x_2^5 + x_3^5 = 0$ in $\mathbb{P}^3_{\mathbb{Q}}$ has canonical bundle $\omega_{X_1} \cong \mathcal{O}_{X_1}(1)$ (hence $\dim_{\mathbb{Q}} H^0(X_1, \omega_{X_1}^{\otimes m}) = \binom{m+3}{3} - \binom{m-2}{3} = \frac{5}{2}m^2 + O(m) \ge \frac{5}{6}m^2$ for all $m \ge 1$), yet contains rational lines such as $x_0 + x_1 = x_2 + x_3 = 0$ carrying infinitely many $\mathbb{Q}$-points.

Bombieri and Lang observed that every such infinite family of rational points is trapped inside lower-dimensional subvarieties that fail to be of general type:

> **Conjecture (Bombieri–Lang, Zariski non-density form `JSP-001029`).** Let $K$ be a number field and let $X / K$ be a smooth, projective, geometrically integral variety of dimension $d \ge 1$ and of general type ($\omega_X$ is big: $\dim_K H^0(X, \omega_X^{\otimes m}) \ge c m^d$ for some $c > 0$ and all sufficiently large divisible $m$). Then $X(K)$ is **not Zariski dense** in $X$: there exists a proper Zariski-closed subset $Z \subsetneq X$ such that $X(K) \subseteq Z(K)$.

## 2. Semantic Audit: Why Raw `strong_bombieri_lang` Alone Does Not Settle Standard `JSP-001029`

In December 2026, `openai/math` (`OAI.NumberTheory.Vojta.Main`, audited at the kernel level by Andrew Sutherland) exported `strong_bombieri_lang` in `ComparatorChallenges/TruncatedVojta.lean`. However, as Sutherland explicitly noted, passing `leanchecker` on a challenge file does not by itself certify that the exported declaration expresses the classical conjecture. Inspecting `TruncatedVojta.lean` reveals **three concrete semantic gaps** between `strong_bombieri_lang` and MathDB's `JSP-001029`:

1. **The Top-Level Vacuity Gap (`E π ∅ ≠ Set.univ` Omitted from Challenge Conclusion)**:
   The exported signature of `strong_bombieri_lang` asserts only that for `good := (E π D)ᶜ`, when `D = ∅`,
   $$\mathrm{Set.Finite}\,\{x : \mathrm{Spec}\, K' \longrightarrow X \mid x \gg \pi = \mathrm{incl} \land \mathrm{Set.range}(x) \subseteq \mathrm{good}\}.$$
   In isolation, if `E π ∅` were equal to `Set.univ`, then `good = ∅` and finiteness of rational points in `∅` would hold **vacuously**! Neither `IsClosed (E π ∅)` nor `E π ∅ ≠ Set.univ` appears in `ComparatorChallenges/TruncatedVojta.lean`.
2. **Absorbing Finite Outlier Points Without Filling `X`**:
   Even after establishing `IsClosed (E π ∅)` and `E π ∅ ≠ Set.univ`, `strong_bombieri_lang` leaves finitely many $K$-rational points $P = \{p_1, \dots, p_r\}$ *outside* $E(\pi, \emptyset)$. To obtain a single proper closed subset $Z \subsetneq X$ covering *all* of $X(K)$, one must prove both that each $K$-rational point has **closed singleton image** in $X$ and that adjoining finitely many closed points to $E(\pi, \emptyset)$ **cannot cover $X$** when $\dim X \ge 1$.
3. **Classical $K$-Variety General-Type Hypothesis vs. `Pair π ∅`**:
   `strong_bombieri_lang` takes `Pair π ∅` (existence of a birational SNC resolution over the algebraic closure $\overline{K}$ with big log-canonical bundle) and `OAI`'s `Projective π` / `Big` (`∃ᶠ n in atTop`), whereas the standard statement gives Mathlib's `[IsProjective π]` on a smooth $K$-variety with asymptotic growth $\dim_K H^0(X, \omega_X^{\otimes m}) \ge c m^d$ along divisible multiples $m_0 \mid m$.

## 3. Architecture of Our Zero-`sorry` Formalization (`JSP1029`)

Our formalization closes all three gaps completely without `sorry` or extra axioms:

1. **Pluricanonical Growth & Base-Change Bridge (`JSP1029.pair_and_proper_exceptional_of_big_canonical`)**:
   - `Bridge.big_of_classical_growth` proves via the Archimedean property (`exists_nat_gt (1 / c)`) that classical growth along $m_0 \mid m$ implies `OAI.NumberTheory.Vojta.Big π ω_X`.
   - Using `OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup : Setup` (proved in `OAI.NumberTheory.Vojta.Main` alongside `Comparison.projective_iff`), we construct the identity resolution $\mathrm{id}_X : X \to X$ with empty SNC boundary (`LogFacts.empty`), identify $\omega_{X/K}(\emptyset) \cong \omega_{X/K}$ (`LogFacts.empty_log`), descend bigness across $K \hookrightarrow \overline{K}$ (`GeometricFacts.pair_iff`), and extract `PairFacts.closed : IsClosed (E π ∅)` and `PairFacts.ne_univ : E π ∅ ≠ Set.univ`.
2. **Pullback-of-Diagonal Section Closedness (`Bridge.isClosed_range_of_section`)**:
   - Any $K$-rational point $x : \mathrm{Spec}\, K \to X$ satisfies $x \gg \pi = \mathbb{1}_{\mathrm{Spec}\, K}$. Since $\pi$ is projective, it is proper and hence **separated** (`[IsSeparated π]`), meaning $\Delta_\pi : X \to X \times_{\mathrm{Spec}\, K} X$ is a closed immersion.
   - We construct an explicit categorical pullback square `IsPullback x x (pullback.diagonal π) ⟨𝟙 X, π ≫ x⟩` in `Scheme.{0}`, proving via `MorphismProperty.of_isPullback` that $x$ is a closed immersion with closed singleton image `{supp x}`.
3. **Irreducible Positive-Dimension Non-Coverage (`Bridge.proper_closed_union_finite_singletons`)**:
   - Since $X$ is geometrically integral over $K$, $X$ is integral (`GeometricallyIntegral.isIntegral_of_subsingleton π`) and hence an **irreducible topological space**, while `0 < topologicalKrullDim X` implies `Nontrivial X` (`nontrivial_iff_topologicalKrullDim_pos`).
   - If $Z := E(\pi, \emptyset) \cup \{p_1, \dots, p_r\} = X$, irreducibility of $X$ and $E(\pi, \emptyset) \neq X$ force $\{p_1, \dots, p_r\} = X$, and finite induction on closed singletons forces $\{p_i\} = X$ for some $i$, contradicting `Nontrivial X`!
   - Thus $Z \subsetneq X$ is a genuine proper Zariski-closed subset containing every $K$-rational point (`JSP1029.bombieri_lang_zariski_nondense` and `JSP1029.bombieri_lang_classical_general_type`), immediately yielding `¬ Dense (⋃ x : Pt π K, Set.range x.val)`.
