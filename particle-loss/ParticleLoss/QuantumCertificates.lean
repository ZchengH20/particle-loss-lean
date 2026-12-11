import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace ParticleLoss
open Finset
open scoped ComplexOrder ComplexConjugate

/-- Lines 301–311, after expansion as a finite pure-product mixture.
The trace expansion and the identification of f with squared overlaps
remain outside this algebraic lemma. -/
theorem product_mixture_mono {I V : Type*} [Fintype I] [DecidableEq V]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f : I → I → V → ℝ)
    (bounds : ∀ i j v, 0 ≤ f i j v ∧ f i j v ≤ 1)
    {X Y : Finset V} (sub : Y ⊆ X) :
    (∑ i : I, ∑ j : I, w i * w j * ∏ v ∈ X, f i j v) ≤
      ∑ i : I, ∑ j : I, w i * w j * ∏ v ∈ Y, f i j v := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
  exact prod_le_prod_of_subset_of_le_one sub (fun v _ => (bounds i j v).1)
    (fun v _ _ => (bounds i j v).2)

/-- The block in lines 627–637 and 887–895; the coherence may be complex. -/
def coherenceBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, z; conj z, 0]

/-- Lines 595–609. Given a nonzero prefactor, coherence survives tracing
a block exactly if all the lost-site overlaps are nonzero. -/
theorem coherence_ne_zero {V : Type*} (L : Finset V) (f : V → ℂ) (a : ℂ)
    (ha : a ≠ 0) : a * (∏ j ∈ L, f j) ≠ 0 ↔ ∀ j ∈ L, f j ≠ 0 := by
  simp [ha, Finset.prod_ne_zero_iff]

theorem det_coherenceBlock (z : ℂ) :
    (coherenceBlock z).det = -(Complex.normSq z : ℂ) := by
  simp [coherenceBlock, Matrix.det_fin_two, Complex.mul_conj]

/-- This tests a principal submatrix of an arbitrary finite complex matrix.
The identification of this submatrix for a particular partial transpose is
a separate obligation of the quantum model. -/
theorem not_posSemidef_of_coherenceBlock {I : Type*} [Fintype I]
    {M : Matrix I I ℂ} {z : ℂ} (hz : z ≠ 0) (idx : Fin 2 → I)
    (block : M.submatrix idx idx = coherenceBlock z) : ¬ M.PosSemidef := by
  intro hM
  have hblock := hM.submatrix idx
  rw [block] at hblock
  have hdet := hblock.det_nonneg
  rw [det_coherenceBlock] at hdet
  have hre := (Complex.nonneg_iff.mp hdet).1
  simp at hre
  exact hz (Complex.normSq_eq_zero.mp (le_antisymm hre (Complex.normSq_nonneg z)))

/-- Partial transpose on the right factor in a fixed product basis. -/
def transposeRight {A B : Type*} (M : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ := fun x y => M (x.1, y.2) (y.1, x.2)

/-- The entries of the maximally correlated state on the two branch spans,
in their labelled orthonormal bases (lines 615–625). -/
def correlatedMatrix {I : Type*} [DecidableEq I] (c : I → I → ℂ) :
    Matrix (I × I) (I × I) ℂ := fun x y =>
  if x.1 = x.2 ∧ y.1 = y.2 then c x.1 y.1 else 0

theorem correlated_transpose_not_psd {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → I → ℂ) {a b : I} (hab : a ≠ b) (hnz : c a b ≠ 0)
    (hsymm : c b a = conj (c a b)) :
    ¬ (transposeRight (correlatedMatrix c)).PosSemidef := by
  apply not_posSemidef_of_coherenceBlock hnz ![(a,b), (b,a)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix, transposeRight, correlatedMatrix, coherenceBlock,
      hab, Ne.symm hab, hsymm]

/-- Lines 396–433. This proof uses numerical purity values together with
two explicit hypotheses: complementary purity, and monotonicity on all
retained systems of size at most N-ell. -/
theorem purity_saturation {V : Type*} [Fintype V] [DecidableEq V]
    (ell : ℕ) (large : 3 * ell ≤ Fintype.card V) (π : Finset V → ℝ)
    (complementary : ∀ S, π S = π Sᶜ)
    (mono : ∀ X Y : Finset V, X.card ≤ Fintype.card V - ell →
      Y ⊆ X → π X ≤ π Y) :
    (∀ A B : Finset V, A.card = ell → B.card = ell → π A = π B) ∧
    (∀ A B : Finset V, A.card = ell → B.card = ell →
      π (A ∪ B) = π A) := by
  have disj_le (A B : Finset V) (ha : A.card = ell) (hd : Disjoint A B) :
      π A ≤ π B := by
    rw [complementary A]
    apply mono Aᶜ B (by rw [card_compl, ha])
    intro j hj
    exact mem_compl.mpr (fun h => Finset.disjoint_left.mp hd h hj)
  have disj_eq (A B : Finset V) (ha : A.card = ell) (hb : B.card = ell)
      (hd : Disjoint A B) : π A = π B :=
    le_antisymm (disj_le A B ha hd) (disj_le B A hb hd.symm)
  have bridge (A B : Finset V) (ha : A.card = ell) (hb : B.card = ell) :
      ∃ D : Finset V, D ⊆ (A ∪ B)ᶜ ∧ D.card = ell := by
    apply Finset.exists_subset_card_eq
    rw [card_compl]
    have := card_union_le A B
    omega
  have common (A B : Finset V) (ha : A.card = ell) (hb : B.card = ell) :
      π A = π B := by
    obtain ⟨D, hd, hcard⟩ := bridge A B ha hb
    have da : Disjoint A D := Finset.disjoint_left.mpr (fun _ hA hD =>
      (mem_compl.mp (hd hD)) (mem_union_left _ hA))
    have db : Disjoint B D := Finset.disjoint_left.mpr (fun _ hB hD =>
      (mem_compl.mp (hd hD)) (mem_union_right _ hB))
    exact (disj_eq A D ha hcard da).trans (disj_eq B D hb hcard db).symm
  refine ⟨common, ?_⟩
  intro A B ha hb
  obtain ⟨D, hd, hcard⟩ := bridge A B ha hb
  apply le_antisymm
  · apply mono _ _ _ (subset_union_left (s₂ := B))
    have := card_union_le A B
    omega
  · rw [common A D ha hcard]
    apply disj_le _ _ hcard
    exact Finset.disjoint_left.mpr (fun _ hD hAB => (mem_compl.mp (hd hD)) hAB)

/-- Substituting gamma=1 in the appendix discriminant gives 1 for every p. -/
theorem endpoint_discriminant (p : ℝ) :
    (2*p - 1)^2 + 4*(1:ℝ)*p*(1-p) = 1 := by ring

theorem endpoint_eigenvalue_formula (p : ℝ) :
    let Δ := (2*p - 1)^2 + 4*(1:ℝ)*p*(1-p)
    ((1 + Real.sqrt Δ)/2, (1 - Real.sqrt Δ)/2) = ((1:ℝ), (0:ℝ)) := by
  dsimp
  rw [endpoint_discriminant]
  norm_num

end ParticleLoss
