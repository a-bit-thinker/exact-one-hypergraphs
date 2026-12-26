module

public import ExactOne.Assemble

@[expose] public section

/-!
# Attainment of the divisor bound through nineteen

Each call of menu_rule checks all subsets of at most nine blocks.
-/

open Finset
open scoped Classical
noncomputable section
namespace ExactOne

set_option maxHeartbeats 30000000
set_option maxRecDepth 60000

theorem can3 : Can 3 5 := by
  apply menu_rule [(1,1),(2,3)]
    [3] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_one,can_two]

theorem can4 : Can 4 8 := by
  apply menu_rule [(2,3),(2,3)]
    [3,3] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two]

theorem can5 : Can 5 10 := by
  apply menu_rule [(2,3),(3,5)]
    [3,3] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two,can3]

theorem can6 : Can 6 14 := by
  apply menu_rule [(2,3),(2,3),(2,3)]
    [3,5,6,7,7] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two]

theorem can7 : Can 7 16 := by
  apply menu_rule [(3,5),(4,8)]
    [3,3,3] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can3,can4]

theorem can8 : Can 8 20 := by
  apply menu_rule [(4,8),(4,8)]
    [3,3,3,3] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can4]

theorem can9 : Can 9 23 := by
  apply menu_rule [(2,3),(2,3),(2,3),(3,5)]
    [3,5,6,11,13,14,14,15,15] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two,can3]

theorem can10 : Can 10 27 := by
  apply menu_rule [(2,3),(2,3),(2,3),(4,8)]
    [3,5,6,7,11,13,14,15,15,15] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two,can4]

theorem can11 : Can 11 29 := by
  apply menu_rule [(5,10),(6,14)]
    [3,3,3,3,3] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can5,can6]

theorem can12 : Can 12 35 := by
  apply menu_rule [(2,3),(2,3),(2,3),(2,3),(2,3),(2,3)]
    [3,5,6,24,27,29,30,40,43,45,46,48,51,53,54,63,63] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two]

theorem can13 : Can 13 37 := by
  apply menu_rule [(1,1),(12,35)]
    [3] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_one,can12]

theorem can14 : Can 14 41 := by
  apply menu_rule [(4,8),(4,8),(6,14)]
    [3,3,3,5,6,7,7,7,7,7,7] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can4,can6]

theorem can15 : Can 15 45 := by
  apply menu_rule [(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,5)]
    [6,10,12,17,31,33,39,48,57,62,77,83,86,89,103,105,106,116,120,127,127,127] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two,can3]

theorem can16 : Can 16 50 := by
  apply menu_rule [(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3)]
    [15,17,24,36,43,54,66,76,87,97,122,125,130,133,158,168,179,189,201,212,219,231,238,240,255,255] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two]

theorem can17 : Can 17 52 := by
  apply menu_rule [(2,3),(2,3),(2,3),(3,5),(4,8),(4,8)]
    [3,5,6,11,13,14,21,25,30,35,42,45,52,52,55,55,59,59,61,62,63,63] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two,can3,can4]

theorem can18 : Can 18 58 := by
  apply menu_rule [(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3)]
    [9,18,36,59,68,86,96,125,129,136,172,183,211,223,234,258,272,285,295,335,361,378,398,433,446,453,472,483,500,511,511] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two]

theorem can19 : Can 19 60 := by
  apply menu_rule [(2,3),(2,3),(2,3),(3,5),(4,8),(6,14)]
    [3,5,6,11,13,14,19,23,25,26,28,31,46,47,47,49,50,55,58,61,61,63,63,63] _
    (by decide) (by decide) (by unfold Covers; decide) (by decide)
  simp [can_two,can3,can4,can6]

def divisor (n : ℕ) := ∑ i ∈ range n, n / (i + 1)

theorem through_nineteen (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 19) :
    IsGreatest (sizes n) (divisor n) := by
  by_cases h1 : n = 1
  · subst n
    rw [show divisor 1 = 1 by decide]
    exact at_bound can_one (by decide)
  by_cases h2 : n = 2
  · subst n
    rw [show divisor 2 = 3 by decide]
    exact at_bound can_two (by decide)
  by_cases h3 : n = 3
  · subst n
    rw [show divisor 3 = 5 by decide]
    exact at_bound can3 (by decide)
  by_cases h4 : n = 4
  · subst n
    rw [show divisor 4 = 8 by decide]
    exact at_bound can4 (by decide)
  by_cases h5 : n = 5
  · subst n
    rw [show divisor 5 = 10 by decide]
    exact at_bound can5 (by decide)
  by_cases h6 : n = 6
  · subst n
    rw [show divisor 6 = 14 by decide]
    exact at_bound can6 (by decide)
  by_cases h7 : n = 7
  · subst n
    rw [show divisor 7 = 16 by decide]
    exact at_bound can7 (by decide)
  by_cases h8 : n = 8
  · subst n
    rw [show divisor 8 = 20 by decide]
    exact at_bound can8 (by decide)
  by_cases h9 : n = 9
  · subst n
    rw [show divisor 9 = 23 by decide]
    exact at_bound can9 (by decide)
  by_cases h10 : n = 10
  · subst n
    rw [show divisor 10 = 27 by decide]
    exact at_bound can10 (by decide)
  by_cases h11 : n = 11
  · subst n
    rw [show divisor 11 = 29 by decide]
    exact at_bound can11 (by decide)
  by_cases h12 : n = 12
  · subst n
    rw [show divisor 12 = 35 by decide]
    exact at_bound can12 (by decide)
  by_cases h13 : n = 13
  · subst n
    rw [show divisor 13 = 37 by decide]
    exact at_bound can13 (by decide)
  by_cases h14 : n = 14
  · subst n
    rw [show divisor 14 = 41 by decide]
    exact at_bound can14 (by decide)
  by_cases h15 : n = 15
  · subst n
    rw [show divisor 15 = 45 by decide]
    exact at_bound can15 (by decide)
  by_cases h16 : n = 16
  · subst n
    rw [show divisor 16 = 50 by decide]
    exact at_bound can16 (by decide)
  by_cases h17 : n = 17
  · subst n
    rw [show divisor 17 = 52 by decide]
    exact at_bound can17 (by decide)
  by_cases h18 : n = 18
  · subst n
    rw [show divisor 18 = 58 by decide]
    exact at_bound can18 (by decide)
  by_cases h19 : n = 19
  · subst n
    rw [show divisor 19 = 60 by decide]
    exact at_bound can19 (by decide)
  omega

theorem first_loss : IsGreatest (sizes 20) (divisor 20 - 1) ∧
    ∀ n : ℕ, 1 ≤ n → n < 20 → IsGreatest (sizes n) (divisor n) := by
  rw [show divisor 20 - 1 = 65 by decide]
  exact ⟨exact_twenty,fun n lo hi => through_nineteen n lo (by omega)⟩

end ExactOne
