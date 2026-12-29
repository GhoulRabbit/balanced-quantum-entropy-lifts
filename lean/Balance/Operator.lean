import Balance.Branch
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Finite complex arrays for the Hilbert--Schmidt argument.
The row-energy hypothesis is the quadratic form bound on the reduced density. -/
open Finset Complex
namespace Balance
variable {I J K O A B C Z : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O]
  [Fintype A] [Fintype B] [Fintype C] [Fintype Z]

def energy (v : I → ℂ) : ℝ := ∑ i, normSq (v i)

def action (u : I → ℂ) (X : I → J → ℂ) (j : J) : ℂ := ∑ i, u i * X i j

def boundedRows (X : I → J → ℂ) (r : ℝ) : Prop :=
  ∀ u, energy (action u X) ≤ r * energy u

def hs (E : I → J → ℂ) : ℝ := ∑ i, energy (E i)

theorem hs_nonneg (E : I → J → ℂ) : 0 ≤ hs E :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

/-- Matrix product T P. On column vectors the typical cut P acts first. The bound is for row energies. -/
theorem inverse_after_typical_cut (T : I → J → ℂ) (P : J → K → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hT : boundedRows T 1) (hP : boundedRows P r) :
    boundedRows (fun i => action (T i) P) r := by
  intro u
  have he : (action u fun i => action (T i) P) = action (action u T) P := by
    funext k
    simp only [action, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact sum_comm
  rw [he]
  have hu := hT u
  rw [one_mul] at hu
  exact (hP (action u T)).trans (mul_le_mul_of_nonneg_left hu hr)

theorem hs_transfer (E : O → I → ℂ) (X : I → J → ℂ) {r : ℝ} (h : boundedRows X r) :
    hs (fun o => action (E o) X) ≤ r * hs E := by
  unfold hs
  rw [mul_sum]
  exact sum_le_sum fun i _ => h (E i)

def triple (a : A → A → ℂ) (b : B → B → ℂ) (c : C → C → ℂ)
    (u v : A × B × C) : ℂ :=
  a u.1 v.1 * b u.2.1 v.2.1 * c u.2.2 v.2.2

theorem hs_triple (a : A → A → ℂ) (b : B → B → ℂ) (c : C → C → ℂ) :
    hs (triple a b c) = hs a * hs b * hs c := by
  unfold hs energy triple
  simp only [Fintype.sum_prod_type, normSq_mul]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

def combined (a : Z → A → A → ℂ) (b : Z → B → B → ℂ) (c : Z → C → C → ℂ)
    (u : A × B × C) (v : Z × A × B × C) : ℂ :=
  triple (a v.1) (b v.1) (c v.1) u v.2

theorem hs_blocks (a : Z → A → A → ℂ) (b : Z → B → B → ℂ) (c : Z → C → C → ℂ) :
    hs (combined a b c) = ∑ z, hs (a z) * hs (b z) * hs (c z) := by
  simp_rw [← hs_triple]
  unfold hs energy combined
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem guarded_block_test
    (a : Z → A → A → ℂ) (b : Z → B → B → ℂ) (c : Z → C → C → ℂ)
    (X : Z × A × B × C → J → ℂ) {r u v w t L R : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hX : boundedRows X r)
    (ha : ∀ i, hs (a i) ≤ u) (hb : ∀ i, hs (b i) ≤ v) (hc : ∀ i, hs (c i) ≤ w)
    (small : ∀ i, hs (a i) ≤ t*u ∨ hs (b i) ≤ t*v ∨ hs (c i) ≤ t*w)
    (left : ∑ i, hs (b i) ≤ L) (right : ∑ i, hs (c i) ≤ R) :
    hs (fun o => action (combined a b c o) X) ≤ r*(t*u*v*R + t*u*w*L) := by
  refine (hs_transfer (combined a b c) X hX).trans (mul_le_mul_of_nonneg_left ?_ hr)
  rw [hs_blocks]
  exact branch_bound univ _ _ _ hu hv hw ht
    (fun i _ => ⟨hs_nonneg _, ha i⟩)
    (fun i _ => ⟨hs_nonneg _, hb i⟩)
    (fun i _ => ⟨hs_nonneg _, hc i⟩) (fun i _ => small i) left right
end Balance