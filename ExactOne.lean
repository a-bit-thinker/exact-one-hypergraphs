module

public import ExactOne.Table
public import ExactOne.Growth.Loss

@[expose] public section

/-!
# Exact-one hypergraphs

The main results as equalities and inequalities for the extremal function.
The underlying set of feasible sizes uses actual families of subsets, with
a separate incidence model for the counting and construction arguments.
-/

namespace ExactOne

open Finset

theorem zero_mem_sizes (n : ℕ) : 0 ∈ sizes n := by
  refine ⟨Fin 0, inferInstance, Fintype.card_fin 0, ∅, ?_, ?_⟩
  · intro x
    exact Fin.elim0 x
  · intro D P _ _
    have : D = ∅ := by
      ext x
      exact Fin.elim0 x
    simp [this]

/-- A finite maximum exists even at budget zero. -/
theorem greatest_exists (n : ℕ) : ∃ m, IsGreatest (sizes n) m := by
  classical
  let candidates := (range (divisor n + 1)).filter (· ∈ sizes n)
  have member (m : ℕ) : m ∈ candidates ↔ m ∈ sizes n := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
    have hb : m ≤ divisor n := bound_on_sizes h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb), h⟩
  have hn : candidates.Nonempty := ⟨0, (member 0).mpr (zero_mem_sizes n)⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image candidates id hn
  exact ⟨m, (member m).mp hm, fun i hi => hmax i ((member i).mpr hi)⟩

/-- Largest number of vertices with no isolates and exact-one score at most n. -/
noncomputable def H (n : ℕ) : ℕ := Classical.choose (greatest_exists n)

theorem H_spec (n : ℕ) : IsGreatest (sizes n) (H n) :=
  Classical.choose_spec (greatest_exists n)

theorem H_le_divisor (n : ℕ) : H n ≤ divisor n :=
  bound_on_sizes (H_spec n).1

theorem H_seven : H 7 = 16 := (H_spec 7).unique exact_seven

theorem H_twenty : H 20 = 65 := (H_spec 20).unique exact_twenty

/-- No hypergraph with at least 66 vertices can meet the budget of 20. -/
theorem no_sixty_six {m : ℕ} (h : 66 ≤ m) : m ∉ sizes 20 := by
  intro hm
  have := exact_twenty.2 hm
  omega

theorem H_through_nineteen {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 19) :
    H n = divisor n :=
  (H_spec n).unique (through_nineteen n lo hi)

theorem first_failure : IsLeast {n : ℕ | 0 < n ∧ H n < divisor n} 20 := by
  constructor
  · change 0 < 20 ∧ H 20 < divisor 20
    rw [H_twenty]
    decide
  · intro n h
    change 0 < n ∧ H n < divisor n at h
    by_contra! hn
    exact h.2.ne (H_through_nineteen h.1 (by omega))

/-- A subtraction-free form of the linear lower bound for the discrepancy. -/
theorem growth (n : ℕ) : 840 * H n + n ≤ 840 * divisor n + 1735 :=
  size_loss (H_spec n).1

theorem discrepancy (n : ℕ) : n ≤ 840 * (divisor n - H n) + 1735 := by
  have := growth n
  omega

end ExactOne
