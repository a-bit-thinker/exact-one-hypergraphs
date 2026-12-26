module

import ExactOne

/-!
Recheck the public statements against their intended types.
Run with `lake env lean Check.lean` after `lake build`.
-/

open ExactOne Finset

-- Spell out the mathematical model independently of the short names.
example (m n : ℕ) :
    m ∈ sizes n ↔
      ∃ (V : Type) (f : Fintype V), @Fintype.card V f = m ∧
        ∃ F : Set (Set V), (∀ x : V, ∃ e ∈ F, x ∈ e) ∧
          ∀ (D : Finset V) (P : Set (Set V)), P ⊆ F →
            (∀ x ∈ D, ∃! e : Set V, e ∈ P ∧ x ∈ e) → D.card ≤ n :=
  Iff.rfl

example : IsGreatest (sizes 7) 16 := exact_seven
example : IsGreatest (sizes 20) 65 := exact_twenty
example : H 7 = 16 := H_seven
example : H 20 = 65 := H_twenty
example : ∀ {m : ℕ}, 66 ≤ m → m ∉ sizes 20 := @no_sixty_six

example : ∀ n : ℕ, H n ≤ ∑ i ∈ range n, n / (i + 1) := H_le_divisor
example : ∀ n : ℕ, 1 ≤ n → n ≤ 19 → H n = ∑ i ∈ range n, n / (i + 1) :=
  @H_through_nineteen
example : IsLeast {n : ℕ | 0 < n ∧ H n < ∑ i ∈ range n, n / (i + 1)} 20 :=
  first_failure
example : ∀ n : ℕ, n ≤ 840 * ((∑ i ∈ range n, n / (i + 1)) - H n) + 1735 :=
  discrepancy

#print axioms ExactOne.H_spec
#print axioms ExactOne.H_le_divisor
#print axioms ExactOne.H_through_nineteen
#print axioms ExactOne.H_seven
#print axioms ExactOne.H_twenty
#print axioms ExactOne.no_sixty_six
#print axioms ExactOne.first_loss
#print axioms ExactOne.first_failure
#print axioms ExactOne.growth
#print axioms ExactOne.discrepancy
