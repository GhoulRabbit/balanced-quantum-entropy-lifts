import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
A, B, C are upper bounds for squared Hilbert--Schmidt norms per message.
Only the second and third functions have a bound after summing over messages.
-/
open Finset
namespace Balance

theorem branch_point {x y z A B C t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : x ≤ A) (hb : y ≤ B) (hc : z ≤ C) (ht : 0 ≤ t)
    (hor : x ≤ t * A ∨ y ≤ t * B ∨ z ≤ t * C) :
    x*y*z ≤ t*A*B*z + t*A*C*y := by
  have hA := hx.trans ha
  have hB := hy.trans hb
  have hC := hz.trans hc
  rcases hor with h|h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ A*(t*B)*z := by gcongr
      _ = _ := by ring
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ A*y*(t*C) := by gcongr
      _ = _ := by ring

theorem branch_bound {ι : Type} (U : Finset ι) (x y z : ι → ℝ) {A B C t L R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hx : ∀ i ∈ U, 0 ≤ x i ∧ x i ≤ A)
    (hy : ∀ i ∈ U, 0 ≤ y i ∧ y i ≤ B)
    (hz : ∀ i ∈ U, 0 ≤ z i ∧ z i ≤ C)
    (small : ∀ i ∈ U, x i ≤ t*A ∨ y i ≤ t*B ∨ z i ≤ t*C)
    (left : ∑ i ∈ U, y i ≤ L) (right : ∑ i ∈ U, z i ≤ R) :
    ∑ i ∈ U, x i * y i * z i ≤ t*A*B*R + t*A*C*L := by
  calc
    _ ≤ ∑ i ∈ U, (t*A*B*z i + t*A*C*y i) := by
      apply sum_le_sum
      intro i hi
      exact branch_point (hx i hi).1 (hy i hi).1 (hz i hi).1
        (hx i hi).2 (hy i hi).2 (hz i hi).2 ht (small i hi)
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; gcongr

/-- Assign each column the error from the other two colors. -/
theorem local_slack (γ a b c e t r δ : ℝ)
    (hg : 0 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : e = γ + a + b + c) (hr : r ≤ γ + b)
    (hd : δ ≤ b) (ht : 0 ≤ 2 * t + δ) :
    0 ≤ e - a ∧ r ≤ e - a ∧ 0 ≤ t + (e - a) ∧ e - a ≤ e := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Bounds when two full-color rank tests are used at an internal node. -/
theorem branch_rate (e fX fG dX dG p sX sG θ : ℝ)
    (hfg : fG ≤ fX) (hp : p ≤ dX - dG + 2*e)
    (hx : sX = fX + dX) (hg : sG = fG + dG)
    (slack : 3*e < θ) :
    sG + e + p - θ ≤ sX - (θ - 3*e) ∧ sG + e + p - θ < sX := by
  constructor <;> linarith

theorem normalized_window (b fL dL sL e eL p δ : ℝ)
    (hδ : b - fL ≤ δ) (hf : fL ≤ b) (hs : sL = fL + dL)
    (hδe : δ ≤ eL) (hel : eL ≤ e)
    (hp : p = dL + eL - δ) :
    b - e ≤ sL - p ∧ sL - p ≤ b := by
  constructor <;> linarith

theorem saturated_slack {k l θ e η b p s : ℝ} (hlen : l ≤ k)
    (hθ : 3*e < θ) (he : 0 ≤ e) (hη : 0 < η) (hwin : b - e ≤ s - p) :
    θ + b - ((2*k+1)*θ + (k+1)*e + η) + l*(e+2*θ) + p < s := by
  have hh : l*(e+2*θ) ≤ k*(e+2*θ) := mul_le_mul_of_nonneg_right hlen (by linarith)
  linarith

theorem final_constant (k e : ℝ) :
    (2*k + 1)*(3*e) + (k+1)*e = (7*k + 4)*e := by ring
end Balance
