module

public import ExactOne.Growth.Exchange

@[expose] public section

open Finset
open scoped Classical

/-!
# One packing, two rounds of exchanges

Assign at most six labels to each dropped label. Avoid nonunique labels
at both stages before the matching, so no survivor needs a later repair.
-/

namespace ExactOne

variable {E V : Type} {R : E → V → Prop}

variable {A B C : Finset E} {U W F : Finset V} {f g : E → V} {k n : ℕ}

/-- A disjoint packing by clean labels and the forced pair rows within it. -/
structure Packing (R : E → V → Prop) (B : Finset E) (W : Finset V)
    (C : Finset E) (F : Finset V) (I : Finset E) (T : E → Finset E) : Prop where
  safe : ∀ i ∈ I, T i ⊆ B \ (extra R B W ∪ extra R C F)
  small : ∀ i ∈ I, (T i).card ≤ 6
  separate : (I : Set E).PairwiseDisjoint T
  pairs : ∀ i ∈ I, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → Edge R B W x y

variable {I H Z Y : Finset E} {T : E → Finset E}

theorem packed [Nonempty V] (p : Step R A U B W f) (q : Step R B W C F g)
    (h : Budget R A U n 6) (h' : Budget R B W n 7) :
    ∃ T, Packing R B W C F (A \ B) T ∧
      6 * (A \ B).card ≤ ((A \ B).biUnion T).card +
        (n - 7 * B.card) + (extra R B W ∪ extra R C F).card ∧
      (B \ (extra R B W ∪ extra R C F)).card ≤
        ((A \ B).biUnion T).card + (n - 6 * A.card) := by
  let D := extra R B W ∪ extra R C F
  let K := B \ D
  have hd : D ⊆ B := union_subset extra_sub (Subset.trans extra_sub q.sub)
  have he : K.card + D.card = B.card := card_sdiff_add_card_eq_card hd
  have hs : K ⊆ B := sdiff_subset
  have ord := extra_bound h'
  have ord' := extra_bound h
  have hall (X : Finset E) (hx : X ⊆ A \ B) :
      6 * X.card ≤ (X.biUnion (near R f K)).card + (n - 7 * B.card + D.card) := by
    have hole := near_bound p h hs hx
    omega
  obtain ⟨T,ht,dis,low⟩ := assign_lists _ _ _ _ hall
  have home (i : E) (hi : i ∈ A \ B) : T i ⊆ K :=
    Subset.trans (ht i hi).1 (filter_subset _ _)
  have clean (x : E) (hx : x ∈ K) : x ∉ extra R B W :=
    fun t => (mem_sdiff.mp hx).2 (mem_union_left _ t)
  refine ⟨T,⟨home,fun i hi => (ht i hi).2,dis,?_⟩,?_,?_⟩
  · intro i hi x hx y hy e
    have ox := home i hi hx
    have oy := home i hi hy
    exact p.exchange (mem_sdiff.mp hi).1 (hs ox) (hs oy) e (clean x ox) (clean y oy)
      (mem_filter.mp ((ht i hi).1 hx)).2 (mem_filter.mp ((ht i hi).1 hy)).2
  · rw [Nat.add_assoc]
    exact low
  · have hcard := card_sdiff_add_card_eq_card p.sub
    change K.card ≤ _
    omega

theorem union_bound {L : E → Finset E} {a : ℕ}
    (h : ∀ i ∈ I, (L i).card ≤ a) : (I.biUnion L).card ≤ a * I.card := by
  have u : ∑ i ∈ I, (L i).card ≤ ∑ _i ∈ I, a := sum_le_sum h
  rw [sum_const] at u
  change _ ≤ I.card * a at u
  rw [Nat.mul_comm]
  exact card_biUnion_le.trans u

/-- Taking a union of disjoint groups commutes with counting the omitted ends. -/
theorem Packing.hit_count (r : Packing R B W C F I T) (q : Step R B W C F g)
    (sub : H ⊆ I) (hit : ∀ i ∈ H, ¬ T i ⊆ C) :
    (H.biUnion T \ C).card = H.card := by
  let D (i : E) := T i \ C
  have one (i : E) (hi : i ∈ H) : (D i).card = 1 := by
    obtain ⟨x,hx,xc⟩ := not_subset.mp (hit i hi)
    refine card_eq_one.mpr ⟨x,?_⟩
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      obtain ⟨yt,yc⟩ := mem_sdiff.mp hy
      by_contra ne
      exact yc (q.keep_other xc (r.pairs i (sub hi) x hx y yt (Ne.symm ne)))
    · rintro rfl
      exact mem_sdiff.mpr ⟨hx,xc⟩
  have eq : H.biUnion T \ C = H.biUnion D := by
    ext x
    simp only [D, mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨⟨i,hi,hx⟩,hc⟩
      exact ⟨i,hi,hx,hc⟩
    · rintro ⟨i,hi,hx,hc⟩
      exact ⟨⟨i,hi,hx⟩,hc⟩
  have dis : (H : Set E).PairwiseDisjoint D := by
    intro i hi j hj h
    exact Disjoint.mono sdiff_subset sdiff_subset (r.separate (sub hi) (sub hj) h)
  rw [eq,card_biUnion dis,sum_congr rfl one]
  simp

theorem Packing.union_safe (r : Packing R B W C F I T) (h : H ⊆ I) :
    H.biUnion T ⊆ B \ (extra R B W ∪ extra R C F) :=
  biUnion_subset.mpr fun i hi => r.safe i (h hi)

theorem Packing.unique_group (r : Packing R B W C F I T) {i j x : E}
    (hi : i ∈ I) (hj : j ∈ I) (a : x ∈ T i) (b : x ∈ T j) : i = j := by
  by_contra ne
  exact disjoint_left.mp (r.separate hi hj ne) a b

theorem split_groups (T : E → Finset E) (h : H ⊆ I) :
    (I.biUnion T).card ≤ ((I \ H).biUnion T).card + (H.biUnion T).card := by
  have e : (I \ H).biUnion T ∪ H.biUnion T = I.biUnion T := by
    rw [← union_biUnion,sdiff_union_of_subset h]
  exact e ▸ card_union_le _ _

/-- H is the family of groups hit by the next deletion. Z consists of the
full ones among them. A subfamily Y of the intact groups is kept separate. -/
theorem Packing.count (r : Packing R B W C F I T)
    (sub : H ⊆ I) (full : Z = H.filter (fun i => (T i).card = 6))
    (intact : Y ⊆ I \ H) :
    (I.biUnion T).card + H.card + 6 * Y.card ≤
      6 * I.card + Z.card + (Y.biUnion T).card := by
  have z : Z ⊆ H := by rw [full]; exact filter_subset _ _
  have bd : ((H \ Z).biUnion T).card ≤ 5 * (H \ Z).card := by
    refine union_bound fun i h => ?_
    obtain ⟨ih,iz⟩ := mem_sdiff.mp h
    rw [full] at iz
    have hn : (T i).card ≠ 6 := fun he => iz (mem_filter.mpr ⟨ih,he⟩)
    have sm := r.small i (sub ih)
    omega
  have rest := union_bound (I := (I \ H) \ Y) (fun i h =>
    r.small i (mem_sdiff.mp (mem_sdiff.mp h).1).1)
  have good := union_bound (I := Z) (fun i h => r.small i (sub (z h)))
  have h1 := split_groups T sub
  have h2 := split_groups T z
  have h3 := split_groups T intact
  have e1 := card_sdiff_add_card_eq_card sub
  have e2 := card_sdiff_add_card_eq_card z
  have e3 := card_sdiff_add_card_eq_card intact
  omega

end ExactOne
