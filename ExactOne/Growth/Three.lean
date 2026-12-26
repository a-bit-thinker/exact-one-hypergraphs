module

public import ExactOne.Growth.Marks

@[expose] public section

open Finset
open scoped Classical

/-!
# One shortfall across three minimum covers

Count the second group of marks once, then use all omissions in a single
test of the exact-one budget at charge eight.
-/

namespace ExactOne

variable {E V : Type} {R : E → V → Prop}

variable {A B C : Finset E} {U W F : Finset V} {f g : E → V} {k n : ℕ}
variable {I H Z Y X M : Finset E} {T : E → Finset E}

/-- Members of the next deletion which are assigned use distinct hit groups.
The new marks in assigned groups are either surviving full-group labels
or labels in the designated intact groups. -/
theorem Packing.track (r : Packing R B W C F I T) (q : Step R B W C F g)
    (h : H = I.filter (fun i => ¬ T i ⊆ C)) (z : Z ⊆ H)
    (m : M = marks R g C F (Z.biUnion T \ C))
    (y : Y = (I \ H).filter (fun i => ∃ x ∈ T i, x ∈ M))
    (K : Finset E) (hk : K = B \ (extra R B W ∪ extra R C F)) :
    (B \ C).card ≤ (K \ I.biUnion T).card + H.card ∧
    (B \ C).card + M.card ≤
      (K \ I.biUnion T).card + H.card + 5 * Z.card + (Y.biUnion T).card := by
  have a : H ⊆ I := by rw [h]; exact filter_subset _ _
  have b : Z ⊆ I := Subset.trans z a
  have hit (i : E) (hi : i ∈ H) : ¬ T i ⊆ C := by
    rw [h] at hi
    exact (mem_filter.mp hi).2
  have xsub : Z.biUnion T \ C ⊆ B \ C := by
    intro x hx
    obtain ⟨s,t⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (r.union_safe b s)).1,t⟩
  have msub : M ⊆ K := by
    rw [m,hk]
    exact q.marks_safe xsub
  have mc : M ⊆ C := by
    rw [m]
    exact Subset.trans marked_sub sdiff_subset
  have ds : Disjoint (B \ C) M := disjoint_left.mpr fun _ hx hm =>
    (mem_sdiff.mp hx).2 (mc hm)
  have jsub : B \ C ⊆ (K \ I.biUnion T) ∪ (H.biUnion T \ C) := by
    intro x hx
    by_cases hx' : x ∈ I.biUnion T
    · obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx'
      have nc := (mem_sdiff.mp hx).2
      have ih : i ∈ H := by
        rw [h]
        exact mem_filter.mpr ⟨hi,fun e => nc (e xi)⟩
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,ih,xi⟩,nc⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨by rw [hk]; exact q.dropped_clean hx,hx'⟩)
  have w := (card_le_card jsub).trans (card_union_le _ _)
  have hcount := r.hit_count q a hit
  refine ⟨by rwa [hcount] at w, ?_⟩
  have u : (B \ C) ∪ M ⊆
      ((K \ I.biUnion T) ∪ (H.biUnion T \ C)) ∪ (Z.biUnion T ∩ C) ∪ Y.biUnion T := by
    intro x hx
    rcases mem_union.mp hx with t | t
    · exact mem_union_left _ (mem_union_left _ (jsub t))
    by_cases hx' : x ∈ I.biUnion T
    · obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx'
      by_cases ih : i ∈ H
      · have iz := r.common q a hit z ih xi (m ▸ t)
        exact mem_union_left _ (mem_union_right _
          (mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,iz,xi⟩,mc t⟩))
      · have yi : i ∈ Y := by
          rw [y]
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,ih⟩,x,xi,t⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨i,yi,xi⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_sdiff.mpr ⟨msub t,hx'⟩)))
  have w1 := (card_le_card u).trans (card_union_le _ _)
  rw [card_union_of_disjoint ds] at w1
  have w2 := card_union_le ((K \ I.biUnion T) ∪ (H.biUnion T \ C)) (Z.biUnion T ∩ C)
  have w3 := card_union_le (K \ I.biUnion T) (H.biUnion T \ C)
  have w4 := r.hit_count q b (fun i hi => hit i (z hi))
  have w5 := card_sdiff_add_card_inter (Z.biUnion T) C
  have w6 := union_bound (I := Z) (fun i hi => r.small i (b hi))
  omega

/-- Across these two successive refinements only the budget at charge six
and the minimum-cover and peeling conditions are used. -/
theorem three_slacks [Nonempty E] [Nonempty V] (p : Step R A U B W f)
    (q : Step R B W C F g) (h : Budget R A U n 6) (h' : Budget R B W n 7)
    (h'' : Budget R C F n 8) :
    n ≤ 56 * (n - 6 * A.card) + 120 * (n - 7 * B.card) + 105 * (n - 8 * C.card) := by
  let I := A \ B
  let K := B \ (extra R B W ∪ extra R C F)
  obtain ⟨T,r,slots,loss⟩ := packed p q h h'
  let H := I.filter (fun i => ¬ T i ⊆ C)
  let Z := H.filter (fun i => (T i).card = 6)
  let X := Z.biUnion T \ C
  let M := marks R g C F X
  let Y := (I \ H).filter (fun i => ∃ x ∈ T i, x ∈ M)
  have a : H ⊆ I := filter_subset _ _
  have b : Z ⊆ H := filter_subset _ _
  have c : Y ⊆ I \ H := filter_subset _ _
  have e : Z ⊆ I := Subset.trans b a
  have d : Y ⊆ I \ Z := by
    intro i hi
    obtain ⟨ri,ni⟩ := mem_sdiff.mp (c hi)
    exact mem_sdiff.mpr ⟨ri,fun u => ni (b u)⟩
  have xi : X ⊆ B \ C := by
    intro x hx
    obtain ⟨s,t⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (r.union_safe e s)).1,t⟩
  have xc : X.card = Z.card :=
    r.hit_count q e (fun _ hi => (mem_filter.mp (b hi)).2)
  have ic : ∀ i ∈ Y, T i ⊆ C := by
    intro i hi
    obtain ⟨ri,ni⟩ := mem_sdiff.mp (c hi)
    by_contra ne
    exact ni (mem_filter.mpr ⟨ri,ne⟩)
  have om := r.omit q h'' e (fun _ hi => (mem_filter.mp hi).2)
    d ic (fun _ hi => (mem_filter.mp hi).2)
  have ct := r.count a (Z := Z) rfl c
  obtain ⟨u,w⟩ := r.track q (H := H) rfl b (M := M) rfl (Y := Y) rfl K rfl
  have mc := near_bound q h' (K := C \ extra R C F) sdiff_subset xi
  change 7 * C.card + 7 * X.card + (C \ extra R C F).card ≤ n + M.card at mc
  have ec := card_sdiff_add_card_eq_card (extra_sub (R := R) (B := C) (W := F))
  have ja := card_sdiff_add_card_eq_card q.sub
  have bound := card_union_le (extra R B W) (extra R C F)
  have f6 := extra_bound h
  have f7 := extra_bound h'
  have f8 := extra_bound h''
  have dc : (K \ I.biUnion T).card + (I.biUnion T).card = K.card :=
    card_sdiff_add_card_eq_card (r.union_safe Subset.rfl)
  change K.card ≤ (I.biUnion T).card + _ at loss
  change 6 * I.card ≤ (I.biUnion T).card + _ + _ at slots
  dsimp only [I] at slots loss dc
  have slack : (K \ (A \ B).biUnion T).card ≤ n - 6 * A.card := by omega
  have between : 2 * (B \ C).card + 2 * Z.card ≤
      2 * (n - 6 * A.card) + 2 * H.card + (n - 8 * C.card) +
      (extra R C F).card + (Y.biUnion T).card := by omega
  have localBound : (B \ C).card ≤
      (n - 6 * A.card) + 2 * (n - 7 * B.card) + 2 * (n - 8 * C.card) := by omega
  omega

end ExactOne
