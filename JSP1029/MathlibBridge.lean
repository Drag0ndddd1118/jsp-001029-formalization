import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.Topology.KrullDimension
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Topological, Field-Theoretic, and Pluricanonical Bridge Lemmas for `JSP-001029`

Standalone Mathlib lemmas bridging `OAI.NumberTheory.Vojta.Main` to the standard
Bombieri–Lang Zariski non-density conjecture (`JSP-001029`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter TopologicalSpace

namespace JSP1029.Bridge

universe u

lemma numberField_top_fg (K : Type u) [Field K] [NumberField K] :
    (⊤ : IntermediateField ℚ K).FG := by
  have : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  exact IntermediateField.fg_of_fg_toSubalgebra ⊤ (Algebra.FiniteType.out (R := ℚ) (A := K))

lemma finiteDimensional_top_fg (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    (⊤ : IntermediateField K L).FG :=
  IntermediateField.fg_of_fg_toSubalgebra ⊤ (Algebra.FiniteType.out (R := K) (A := L))

lemma spec_map_algebraMap_self (K : Type) [Field K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
  change Spec.map (CommRingCat.ofHom (RingHom.id K)) = 𝟙 (Spec (.of K))
  exact Spec.map_id (.of K)

lemma range_spec_field_eq_singleton {L : Type} [Field L] {X : Scheme.{0}}
    (x : Spec (.of L) ⟶ X) :
    Set.range x.base = {x.base (IsLocalRing.closedPoint L)} := by
  ext p
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl⟩
    congr 1
    exact Subsingleton.elim q (IsLocalRing.closedPoint L)
  · rintro rfl
    exact ⟨IsLocalRing.closedPoint L, rfl⟩

lemma big_of_classical_growth {d m₀ M₀ : ℕ} (hm₀ : 0 < m₀) {c : ℝ} (hc : 0 < c)
    (f : ℕ → ℕ)
    (hgrowth : ∀ m : ℕ, M₀ ≤ m → m₀ ∣ m → c * (m : ℝ) ^ d ≤ (f m : ℝ)) :
    ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * f n := by
  obtain ⟨C, hC⟩ := exists_nat_gt (1 / c)
  refine ⟨C, ?_⟩
  rw [Filter.frequently_atTop]
  intro a
  let k := max a M₀ + 1
  refine ⟨k * m₀, ?_, ?_⟩
  · have hk : a ≤ k := le_trans (le_max_left a M₀) (Nat.le_succ _)
    exact le_trans hk (Nat.le_mul_of_pos_right k hm₀)
  · have hM : M₀ ≤ k * m₀ :=
      le_trans (le_trans (le_max_right a M₀) (Nat.le_succ _)) (Nat.le_mul_of_pos_right k hm₀)
    have hdvd : m₀ ∣ k * m₀ := dvd_mul_left m₀ k
    have hg := hgrowth (k * m₀) hM hdvd
    have hmul : (((k * m₀) ^ d : ℕ) : ℝ) ≤ (C : ℝ) * (f (k * m₀) : ℝ) := by
      have hcC : (1 : ℝ) ≤ (C : ℝ) * c := by
        have := (div_lt_iff₀ hc).mp hC
        linarith
      have hpow_eq : (((k * m₀) ^ d : ℕ) : ℝ) = ((k * m₀ : ℕ) : ℝ) ^ d := by push_cast; rfl
      rw [hpow_eq]
      calc
        ((k * m₀ : ℕ) : ℝ) ^ d = 1 * (((k * m₀ : ℕ) : ℝ) ^ d) := by ring
        _ ≤ ((C : ℝ) * c) * (((k * m₀ : ℕ) : ℝ) ^ d) := by gcongr
        _ = (C : ℝ) * (c * (((k * m₀ : ℕ) : ℝ) ^ d)) := by ring
        _ ≤ (C : ℝ) * (f (k * m₀) : ℝ) := by gcongr
    exact_mod_cast hmul

/-- Every section `x : S ⟶ X` (`x ≫ π = 𝟙 S`) of a separated morphism `π : X ⟶ S` is a closed
immersion (as the pullback of `pullback.diagonal π` along `⟨𝟙 X, π ≫ x⟩`), hence has closed range. -/
lemma isClosed_range_of_section {X S : Scheme.{0}} (π : X ⟶ S) [IsSeparated π]
    (x : S ⟶ X) (hx : x ≫ π = 𝟙 S) : IsClosed (Set.range x.base) := by
  let g : X ⟶ pullback π π := pullback.lift (𝟙 X) (π ≫ x) (by simp [Category.assoc, hx])
  have hw : x ≫ pullback.diagonal π = x ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id,
        Category.assoc, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id,
        Category.assoc, pullback.lift_snd, ← Category.assoc, hx, Category.id_comp]
  have hpb : IsPullback x x (pullback.diagonal π) g :=
    { w := hw
      isLimit' := ⟨PullbackCone.IsLimit.mk hw
        (fun s => s.snd ≫ π)
        (fun s => by
          have h2 : s.fst ≫ pullback.diagonal π ≫ pullback.snd π π =
              s.snd ≫ g ≫ pullback.snd π π := by
            rw [← Category.assoc, s.condition, Category.assoc]
          rw [pullback.diagonal_snd, Category.comp_id, pullback.lift_snd,
            ← Category.assoc] at h2
          simpa only [Category.assoc] using h2.symm)
        (fun s => by
          have h1 : s.fst ≫ pullback.diagonal π ≫ pullback.fst π π =
              s.snd ≫ g ≫ pullback.fst π π := by
            rw [← Category.assoc, s.condition, Category.assoc]
          have h2 : s.fst ≫ pullback.diagonal π ≫ pullback.snd π π =
              s.snd ≫ g ≫ pullback.snd π π := by
            rw [← Category.assoc, s.condition, Category.assoc]
          rw [pullback.diagonal_fst, Category.comp_id, pullback.lift_fst, Category.comp_id] at h1
          rw [pullback.diagonal_snd, Category.comp_id, pullback.lift_snd, ← Category.assoc] at h2
          exact h2.symm.trans h1)
        (fun s m hm1 _ => by
          have h1 : s.fst ≫ pullback.diagonal π ≫ pullback.fst π π =
              s.snd ≫ g ≫ pullback.fst π π := by
            rw [← Category.assoc, s.condition, Category.assoc]
          rw [pullback.diagonal_fst, Category.comp_id, pullback.lift_fst, Category.comp_id] at h1
          have h := congrArg (· ≫ π) hm1
          rw [Category.assoc, hx, Category.comp_id, h1] at h
          exact h)⟩ }
  have : IsClosedImmersion x := MorphismProperty.of_isPullback hpb inferInstance
  exact x.isClosedEmbedding.isClosed_range

/-- In an irreducible space with `Nontrivial X`, the union of a proper closed set `E ≠ Set.univ`
and finitely many closed singletons remains a proper closed set (`E ∪ P ≠ Set.univ`). -/
lemma proper_closed_union_finite_singletons {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] [Nontrivial X]
    {E : Set X} (hE_closed : IsClosed E) (hE_ne : E ≠ Set.univ)
    {P : Set X} (hP_fin : P.Finite) (hP_closed : ∀ p ∈ P, IsClosed ({p} : Set X)) :
    IsClosed (E ∪ P) ∧ E ∪ P ≠ Set.univ := by
  have hP_cl : IsClosed P := by
    rw [← Set.biUnion_of_singleton P]
    exact hP_fin.isClosed_biUnion hP_closed
  refine ⟨hE_closed.union hP_cl, ?_⟩
  intro huniv
  have hirr_univ : IsIrreducible (Set.univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  have closed_split : ∀ {A B : Set X}, IsClosed A → IsClosed B → A ∪ B = Set.univ →
      A = Set.univ ∨ B = Set.univ := by
    intro A B hA hB hAB
    by_contra hnot
    rw [not_or] at hnot
    have hAo : (Set.univ ∩ Aᶜ).Nonempty := by
      rw [Set.univ_inter, Set.nonempty_compl]; exact hnot.1
    have hBo : (Set.univ ∩ Bᶜ).Nonempty := by
      rw [Set.univ_inter, Set.nonempty_compl]; exact hnot.2
    obtain ⟨z, hz, ⟨hzA, hzB⟩⟩ :=
      hirr_univ.isPreirreducible Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl hAo hBo
    have hzAB : z ∈ A ∪ B := by rw [hAB]; exact hz
    rcases hzAB with h1 | h2
    · exact hzA h1
    · exact hzB h2
  rcases closed_split hE_closed hP_cl huniv with hEU | hPU
  · exact hE_ne hEU
  · have hsingle : ∃ p ∈ P, ({p} : Set X) = Set.univ := by
      open Classical in
      obtain ⟨s, hs⟩ := hP_fin.exists_finset_coe
      have hs_cl : ∀ x ∈ s, IsClosed ({x} : Set X) := by
        intro x hx; apply hP_closed x; rw [← hs]; exact hx
      rw [← hs] at hPU
      have hirr : ∀ (t : Finset X), (∀ x ∈ t, IsClosed ({x} : Set X)) →
          (↑t : Set X) = Set.univ → ∃ p ∈ t, ({p} : Set X) = Set.univ := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _ hemp
          exfalso
          have : (Set.univ : Set X).Nonempty := hirr_univ.1
          rw [← hemp] at this
          simp at this
        | @insert a t' _ ih =>
          intro hcl htu
          have ha_cl : IsClosed ({a} : Set X) := hcl a (Finset.mem_insert_self a t')
          have ht'_cl_elem : ∀ b ∈ t', IsClosed ({b} : Set X) :=
            fun b hb => hcl b (Finset.mem_insert_of_mem hb)
          have ht'_cl : IsClosed (↑t' : Set X) := by
            rw [← Set.biUnion_of_singleton (↑t' : Set X)]
            exact t'.finite_toSet.isClosed_biUnion fun b hb => ht'_cl_elem b hb
          have hu' : ({a} : Set X) ∪ (↑t' : Set X) = Set.univ := by simpa using htu
          rcases closed_split ha_cl ht'_cl hu' with haU | htU
          · exact ⟨a, Finset.mem_insert_self a t', haU⟩
          · obtain ⟨p, hp, hpu⟩ := ih ht'_cl_elem htU
            exact ⟨p, Finset.mem_insert_of_mem hp, hpu⟩
      obtain ⟨p, hp, hpu⟩ := hirr s hs_cl hPU
      exact ⟨p, by rw [← hs]; exact hp, hpu⟩
    obtain ⟨p, _, hpu⟩ := hsingle
    obtain ⟨x, y, hxy⟩ := ‹Nontrivial X›
    have hx : x ∈ ({p} : Set X) := by rw [hpu]; trivial
    have hy : y ∈ ({p} : Set X) := by rw [hpu]; trivial
    exact hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)

end JSP1029.Bridge
