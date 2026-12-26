module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum
public import ExactOne.Peeling

@[expose] public section

open Finset

/-!
# Assigning disjoint groups with an allowance for missing places

Use one common set of dummy places for all requests. This preserves the
total deficiency even when there are many small neighborhoods.
-/

namespace ExactOne

variable {E V : Type}

/-- If every subfamily of the lists has enough entries in its union up to
one common shortfall d, we can select up to k entries per list, without
reuse, leaving at most d places unfilled in total. -/
theorem assign_lists [DecidableEq V] (I : Finset E) (N : E → Finset V) (k d : ℕ)
    (h : ∀ X ⊆ I, k * X.card ≤ (X.biUnion N).card + d) :
    ∃ T : E → Finset V, (∀ i ∈ I, T i ⊆ N i ∧ (T i).card ≤ k) ∧
      (I : Set E).PairwiseDisjoint T ∧ k * I.card ≤ (I.biUnion T).card + d := by
  classical
  let Z := I ×ˢ (univ : Finset (Fin k))
  let L := fun a : ↥Z => (N a.val.1).disjSum (univ : Finset (Fin d))
  have hall : ∀ S : Finset ↥Z, S.card ≤ (S.biUnion L).card := by
    intro S
    by_cases hs : S.Nonempty
    · let X := S.image (fun a => a.val.1)
      have hx : X ⊆ I := by
        intro i hi
        obtain ⟨a, _, rfl⟩ := mem_image.mp hi
        exact (mem_product.mp a.property).1
      have p : S.card ≤ k * X.card := by
        have u : S.image Subtype.val ⊆ X ×ˢ (univ : Finset (Fin k)) := by
          intro z hz
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
          exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩, mem_univ _⟩
        simpa [card_image_of_injective _ Subtype.val_injective, card_product, Nat.mul_comm]
          using card_le_card u
      have u : (X.biUnion N).disjSum (univ : Finset (Fin d)) ⊆ S.biUnion L := by
        intro v hv
        rcases mem_disjSum.mp hv with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
        · obtain ⟨i, hi, hn⟩ := mem_biUnion.mp hx
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
          exact mem_biUnion.mpr ⟨a, ha, inl_mem_disjSum.mpr hn⟩
        · obtain ⟨a, ha⟩ := hs
          exact mem_biUnion.mpr ⟨a, ha, inr_mem_disjSum.mpr hx⟩
      exact le_trans (le_trans p (h _ hx)) (by simpa using card_le_card u)
    · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f,hf,hl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let z (i : E) (h : i ∈ I) (r : Fin k) : ↥Z :=
    ⟨(i,r), mem_product.mpr ⟨h, mem_univ _⟩⟩
  let T := fun i => if hi : i ∈ I then (univ.image fun r => f (z i hi r)).toLeft else ∅
  have ht (i : E) (hi : i ∈ I) (x : V) :
      x ∈ T i ↔ ∃ r, f (z i hi r) = Sum.inl x := by
    simp [T, hi, mem_toLeft]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · intro x hx
      obtain ⟨r, e⟩ := (ht i hi x).mp hx
      have m := hl (z i hi r)
      rw [e] at m
      exact inl_mem_disjSum.mp m
    · dsimp [T]
      rw [dite_eq_left hi]
      exact card_toLeft_le.trans (card_image_le.trans (by simp))
  · intro i hi j hj hij
    refine disjoint_left.mpr fun x hxi hxj => hij ?_
    obtain ⟨r,hr⟩ := (ht i hi x).mp hxi
    obtain ⟨s,hs⟩ := (ht j hj x).mp hxj
    exact congrArg (fun a : ↥Z => a.val.1) (hf (hr.trans hs.symm))
  · have u : univ.image f ⊆ (I.biUnion T).disjSum (univ : Finset (Fin d)) := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := mem_image.mp hv
      cases e : f a with
      | inr x => exact inr_mem_disjSum.mpr (mem_univ _)
      | inl x =>
        have hi := (mem_product.mp a.property).1
        exact inl_mem_disjSum.mpr (mem_biUnion.mpr
          ⟨a.val.1,hi,(ht _ hi _).mpr ⟨a.val.2,e⟩⟩)
    simpa [card_image_of_injective _ hf, Z, card_product, Nat.mul_comm] using card_le_card u

end ExactOne
