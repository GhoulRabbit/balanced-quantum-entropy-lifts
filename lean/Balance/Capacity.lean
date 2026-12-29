import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Finite packing. The type of points is restricted to the permitted tuples.
Each constraint is a marginal atom, with its fibre of permitted tuples. -/
open Finset
namespace Balance

variable {ι κ : Type} [Fintype ι]

def feasible (fibre : κ → Finset ι) (cap : κ → ℝ) (q : ι → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ (∑ x, q x) ≤ 1 ∧ ∀ j, ∑ x ∈ fibre j, q x ≤ cap j

theorem capacity_or_cover [Fintype κ] (fibre : κ → Finset ι) (cap : κ → ℝ)
    (hc : ∀ j, 0 ≤ cap j) :
    (∃ q, feasible fibre cap q ∧ ∑ x, q x = 1) ∨
    ∃ q, feasible fibre cap q ∧ (∑ x, q x) < 1 ∧
      ∀ x, ∃ j, x ∈ fibre j ∧ ∑ y ∈ fibre j, q y = cap j := by
  classical
  let hit (q : ι → ℝ) (j : κ) := ∑ x ∈ fibre j, q x = cap j
  let attainable := fun s : Finset κ =>
    ∃ q, feasible fibre cap q ∧ ∀ j ∈ s, hit q j
  let choices := (univ : Finset κ).powerset.filter attainable
  have h0 : (∅ : Finset κ) ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (empty_subset _), fun _ => 0, ?_, ?_⟩
    · simpa [feasible] using hc
    · simp
  obtain ⟨s, hs, maximal⟩ := exists_max_image choices Finset.card ⟨∅, h0⟩
  obtain ⟨q,hq,sat⟩ := (mem_filter.mp hs).2
  by_cases done : ∑ x, q x = 1
  · exact Or.inl ⟨q,hq,done⟩
  have hlt := lt_of_le_of_ne hq.2.1 done
  by_cases covered : ∀ x, ∃ j, x ∈ fibre j ∧ hit q j
  · exact Or.inr ⟨q,hq,hlt,covered⟩
  obtain ⟨a,ha⟩ := not_forall.mp covered
  let touch := univ.filter (fun j => a ∈ fibre j)
  let slack := fun j => cap j - ∑ x ∈ fibre j, q x
  let steps := insert (1 - ∑ x, q x) (touch.image slack)
  have pos : ∀ z ∈ steps, 0 < z := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz'
    · exact sub_pos.mpr hlt
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz'
    exact sub_pos.mpr (lt_of_le_of_ne (hq.2.2 j)
      (fun h => ha ⟨j,(mem_filter.mp hj).2,h⟩))
  obtain ⟨d,hd,hmin⟩ := exists_min_image steps id ⟨_,mem_insert_self _ _⟩
  let q' := fun x => q x + if a = x then d else 0
  have total (u : Finset ι) : ∑ x ∈ u, q' x = (∑ x ∈ u, q x) + if a ∈ u then d else 0 := by
    simp [q',sum_add_distrib]
  have mass : ∑ x, q' x = (∑ x, q x) + d := by simpa using total univ
  have hq' : feasible fibre cap q' := by
    refine ⟨fun x => add_nonneg (hq.1 x) (by split <;> first | exact (pos d hd).le | exact le_rfl), ?_, ?_⟩
    · have h : d ≤ 1 - ∑ x, q x := hmin _ (mem_insert_self _ _)
      rw [mass]
      linarith
    intro j
    rw [total]
    by_cases hh : a ∈ fibre j
    · have h : d ≤ cap j - ∑ x ∈ fibre j, q x :=
        hmin (slack j) (mem_insert_of_mem (mem_image_of_mem slack (show j ∈ touch by simp [touch,hh])))
      rw [ite_eq_left hh]
      linarith
    · simpa [hh] using hq.2.2 j
  rcases mem_insert.mp hd with hd0|hd1
  · exact Or.inl ⟨q',hq', by rw [mass,hd0]; linarith⟩
  obtain ⟨j,hj,hdj⟩ := mem_image.mp hd1
  have hj' := (mem_filter.mp hj).2
  have hjn : j ∉ s := fun h => ha ⟨j,hj',sat j h⟩
  have hs' : insert j s ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _), q',hq',?_⟩
    intro k hk
    unfold hit
    rw [total]
    rcases mem_insert.mp hk with rfl|hk'
    · rw [ite_eq_left hj',← hdj]
      unfold slack
      linarith
    · have hk0 : a ∉ fibre k := fun h => ha ⟨k,h,sat k hk'⟩
      rw [ite_eq_right hk0,add_zero]
      exact sat k hk'
  have h := maximal _ hs'
  rw [card_insert_of_notMem hjn] at h
  exact False.elim ((Nat.not_succ_le_self _) h)

/-- Atoms at a common cap cannot cover too much cardinality on one margin. -/
theorem saturated_count (q : ι → ℝ) (fibre : κ → Finset ι) (s : Finset κ)
    (hq : ∀ x, 0 ≤ q x) (hm : ∑ x, q x ≤ 1) {c : ℝ}
    (hit : ∀ j ∈ s, ∑ x ∈ fibre j, q x = c) [DecidableEq ι]
    (hdisj : (s : Set κ).PairwiseDisjoint fibre) : (s.card : ℝ)*c ≤ 1 := by
  calc
    _ = ∑ _j ∈ s, c := by simp
    _ = ∑ j ∈ s, ∑ x ∈ fibre j, q x := sum_congr rfl fun j hj => (hit j hj).symm
    _ = ∑ x ∈ s.biUnion fibre, q x := (sum_biUnion hdisj).symm
    _ ≤ ∑ x, q x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hq i)
    _ ≤ _ := hm
end Balance