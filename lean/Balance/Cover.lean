import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Boolean inversion, the uniform error bound, and the integer correction. -/
open Finset
namespace Balance
variable {ι : Type} [DecidableEq ι]

def invert (F : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * F t

theorem invert_insert (F : Finset ι → ℝ) (s : Finset ι) {a : ι} (ha : a ∉ s) :
    invert F (insert a s) = invert (fun t => F (insert a t) - F t) s := by
  unfold invert
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have hts := mem_powerset.mp ht
  have hcard := card_le_card hts
  rw [card_insert_of_not_mem ha, card_insert_of_not_mem (not_mem_mono hts ha),
    Nat.succ_sub_succ_eq_sub, show s.card + 1 - t.card = s.card - t.card + 1 by omega,
    pow_succ]
  ring

theorem invert_powerset (F : Finset ι → ℝ) (s : Finset ι) :
    ∑ t ∈ s.powerset, invert F t = F s := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [invert]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, ih]
    have e : (∑ t ∈ s.powerset, invert F (insert a t)) =
        ∑ t ∈ s.powerset, invert (fun u => F (insert a u) - F u) t :=
      sum_congr rfl fun _ ht => invert_insert F _ (not_mem_mono (mem_powerset.mp ht) ha)
    rw [e, ih]
    ring

omit [DecidableEq ι] in
theorem invert_bound (F : Finset ι → ℝ) (s : Finset ι) {r : ℝ} (h : ∀ t, |F t| ≤ r) :
    |invert F s| ≤ 2 ^ s.card * r := by
  unfold invert
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ s.powerset, r := by
      apply sum_le_sum
      intro t _
      simpa [abs_mul, abs_pow] using h t
    _ = _ := by simp [card_powerset]

def seen (s l : Finset ι) : ℝ := if Disjoint s l then 0 else 1

theorem seen_expansion (U l : Finset ι) (F : Finset ι → ℝ) :
    ∑ s ∈ U.powerset, invert F s * seen s l = F U - F (U \ l) := by
  have he : (U.powerset.filter fun s => Disjoint s l) = (U \ l).powerset := by
    ext s
    simp only [mem_filter, mem_powerset, subset_iff, disjoint_left, mem_sdiff]
    exact ⟨fun ⟨p,q⟩ _ x => ⟨p x,q x⟩, fun h => ⟨fun _ x => (h x).1, fun _ x => (h x).2⟩⟩
  calc
    _ = (∑ s ∈ U.powerset, invert F s) -
        ∑ s ∈ U.powerset, if Disjoint s l then invert F s else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro s _
      by_cases a : Disjoint s l <;> simp [seen, a]
    _ = _ := by rw [← sum_filter, he, invert_powerset, invert_powerset]

theorem coverage_correction (U : Finset ι) (b g : Finset ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hb : b ∅ = 0) (hg : g ∅ = 0)
    (dist : ∀ l, |b l - g l| ≤ r) :
    ∃ a : Finset ι → ℝ, (∀ s ⊆ U, 0 ≤ a s) ∧
      ∀ l ⊆ U, b l + 2 ^ U.card * r * (∑ s ∈ U.powerset, seen s l) =
        g l + ∑ s ∈ U.powerset, a s * seen s l := by
  let F := fun t => -(b (U \ t) - g (U \ t))
  refine ⟨fun s => invert F s + 2 ^ U.card * r, ?_, ?_⟩
  · intro s hs
    have hi := invert_bound F s (r := r) (fun t => by simpa only [F, abs_neg] using dist (U \ t))
    have hp : (2:ℝ)^s.card ≤ 2^U.card :=
      pow_le_pow_right₀ (by norm_num) (card_le_card hs)
    have h' := mul_le_mul_of_nonneg_right hp hr
    change 0 ≤ invert F s + 2 ^ U.card * r
    have hn : -(2^U.card * r) ≤ invert F s :=
      le_trans (neg_le_neg h') (abs_le.mp hi).1
    exact neg_le_iff_add_nonneg.mp hn
  · intro l hl
    have hsub : U \ (U \ l) = l := by
      ext i
      simp only [mem_sdiff]
      exact ⟨fun ⟨x,y⟩ => of_not_not (fun hz => y ⟨x,hz⟩), fun x => ⟨hl x, fun h => h.2 x⟩⟩
    simp_rw [add_mul, sum_add_distrib]
    rw [seen_expansion, ← mul_sum]
    simp only [F, Finset.sdiff_self, hb, hg, hsub]
    ring

end Balance