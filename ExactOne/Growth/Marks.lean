module

public import ExactOne.Growth.Pack

@[expose] public section

open Finset
open scoped Classical

/-!
# Moving marks between successive minimum covers

Only the groups hit at full size supply marks in the second round.
A mark in any other group must be in an intact group.
-/

namespace ExactOne

variable {E V : Type} {R : E → V → Prop}

variable {A B C : Finset E} {U W F : Finset V} {f g : E → V} {k n : ℕ}
variable {I H Z Y X M : Finset E} {T : E → Finset E}

/-- The marked labels in C whose private row sees a member of X. -/
noncomputable def marks (R : E → V → Prop) (g : E → V) (C : Finset E)
    (F : Finset V) (X : Finset E) : Finset E :=
  X.biUnion (near R g (C \ extra R C F))

theorem marked_sub : marks R g C F X ⊆ C \ extra R C F :=
  biUnion_subset.mpr fun _ _ => filter_subset _ _

theorem Step.marks_safe (q : Step R B W C F g) (sub : X ⊆ B \ C) :
    marks R g C F X ⊆ B \ (extra R B W ∪ extra R C F) := by
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
  obtain ⟨a,b⟩ := mem_sdiff.mp (mem_filter.mp h).1
  obtain ⟨jB,jC⟩ := mem_sdiff.mp (sub hj)
  have z := q.new_mark jC jB a b (mem_filter.mp h).2
  exact mem_sdiff.mpr ⟨q.sub a,fun e => (mem_union.mp e).elim z b⟩

theorem Packing.clean (r : Packing R B W C F I T) {i x : E}
    (hi : i ∈ I) (hx : x ∈ T i) : x ∉ extra R C F :=
  fun h => (mem_sdiff.mp (r.safe i hi hx)).2 (mem_union_right _ h)

theorem Packing.common (r : Packing R B W C F I T) (q : Step R B W C F g)
    (sub : H ⊆ I) (hit : ∀ i ∈ H, ¬ T i ⊆ C) (z : Z ⊆ H) {i x : E}
    (hi : i ∈ H) (hx : x ∈ T i) (m : x ∈ marks R g C F (Z.biUnion T \ C)) :
    i ∈ Z := by
  have xc := (mem_sdiff.mp (marked_sub m)).1
  obtain ⟨j,hj,jc⟩ := not_subset.mp (hit _ hi)
  have ne : j ≠ x := fun e => jc (e.symm ▸ xc)
  have e := r.pairs i (sub hi) j hj x hx ne
  have l := (q.trace jc (r.clean (sub hi) hx) e).2
  obtain ⟨a,ha,ma⟩ := mem_biUnion.mp m
  obtain ⟨ua,hc⟩ := mem_sdiff.mp ha
  obtain ⟨b,hb,ab⟩ := mem_biUnion.mp ua
  have bi := sub (z hb)
  have aB := (mem_sdiff.mp (r.safe _ bi ab)).1
  have eq := l _ (mem_sdiff.mpr ⟨aB,hc⟩) (mem_filter.mp ma).2
  have ib := r.unique_group (sub hi) bi hj (eq ▸ ab)
  exact ib.symm ▸ hb

/-- Marked members of intact groups have five extra neighbors in a full
group. These survive all omissions taken in intact groups. -/
theorem Packing.five (r : Packing R B W C F I T) (q : Step R B W C F g)
    (sub : Z ⊆ I) (full : ∀ i ∈ Z, (T i).card = 6)
    {i x : E} (hi : i ∈ I) (iz : i ∉ Z) (hx : x ∈ T i)
    (m : x ∈ marks R g C F (Z.biUnion T \ C)) :
    ∃ L ⊆ Z.biUnion T, L.card = 5 ∧ L ⊆ C ∧ ∀ v ∈ L, Edge R C F x v := by
  obtain ⟨a,ha,ma⟩ := mem_biUnion.mp m
  obtain ⟨ua,hc⟩ := mem_sdiff.mp ha
  obtain ⟨j,hj,aj⟩ := mem_biUnion.mp ua
  have ji := sub hj
  have aB := (mem_sdiff.mp (r.safe _ ji aj)).1
  have rest : T j \ {a} ⊆ C := by
    intro v hv
    obtain ⟨b,t⟩ := mem_sdiff.mp hv
    exact q.keep_other hc (r.pairs _ ji a aj v b
      (fun e => t (mem_singleton.mpr e.symm)))
  refine ⟨T j \ {a}, ?_,?_,rest,?_⟩
  · exact fun v hv => mem_biUnion.mpr ⟨j,hj,(mem_sdiff.mp hv).1⟩
  · rw [card_sdiff_of_subset (singleton_subset_iff.mpr aj),full j hj,card_singleton]
  · intro v hv
    obtain ⟨b,t⟩ := mem_sdiff.mp hv
    have hne := fun (e : a = v) => t (mem_singleton.mpr e.symm)
    have tr := q.trace hc (r.clean ji b) (r.pairs j ji a aj v b hne)
    have ne : x ≠ v := fun e => iz ((r.unique_group hi ji (e ▸ hx) b).symm ▸ hj)
    have xc := (mem_sdiff.mp (mem_filter.mp ma).1).1
    exact q.exchange aB xc (rest hv) ne (r.clean hi hx) (r.clean ji b)
      (mem_filter.mp ma).2 tr.1

theorem Packing.omit [Nonempty E] [Nonempty V] (r : Packing R B W C F I T)
    (q : Step R B W C F g) (h : Budget R C F n 8)
    (sub : Z ⊆ I) (full : ∀ i ∈ Z, (T i).card = 6)
    (inc : Y ⊆ I \ Z) (intact : ∀ i ∈ Y, T i ⊆ C)
    (someMark : ∀ i ∈ Y, ∃ x ∈ T i, x ∈ marks R g C F (Z.biUnion T \ C)) :
    8 * C.card + (extra R C F).card + (Y.biUnion T).card ≤ n + 4 * Y.card := by
  have choice (i : E) :
      ∃ x, i ∈ Y → x ∈ T i ∧ x ∈ marks R g C F (Z.biUnion T \ C) := by
    by_cases hi : i ∈ Y
    · obtain ⟨x,hx,s⟩ := someMark _ hi
      exact ⟨x,fun _ => ⟨hx,s⟩⟩
    · exact ⟨Classical.arbitrary E,fun e => (hi e).elim⟩
  let y (i : E) := Classical.choose (choice i)
  have sel (i : E) (hi : i ∈ Y) :
      y i ∈ T i ∧ y i ∈ marks R g C F (Z.biUnion T \ C) :=
    Classical.choose_spec (choice i) hi
  have yi : Y ⊆ I := Subset.trans inc sdiff_subset
  have dis : (Y : Set E).PairwiseDisjoint T := fun _ a _ b e => r.separate (yi a) (yi b) e
  have keep (i : E) (hi : i ∈ I) (x : E) (hx : x ∈ T i) (he : i ∈ Y → x ≠ y i) :
      x ∉ Y.image y := by
    intro h
    obtain ⟨j,hj,hj'⟩ := mem_image.mp h
    have eq := r.unique_group hi (yi hj) hx (hj' ▸ (sel j hj).1)
    subst j
    exact he hj hj'.symm
  refine omission h dis y (fun i hi => (sel i hi).1)
    (fun i hi => marked_sub (sel i hi).2) ?_
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp (inc hi)
  obtain ⟨p,m⟩ := sel i hi
  obtain ⟨L,lz,lc,ls,le⟩ := r.five q sub full a b p m
  let P := (T i).erase (y i)
  have dp : Disjoint P L := by
    refine disjoint_left.mpr fun x hx hl => ?_
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp (lz hl)
    exact b ((r.unique_group a (sub hj) (mem_erase.mp hx).2 xj).symm ▸ hj)
  refine ⟨P ∪ L,union_subset ?_ ?_,?_,?_⟩
  · intro x hx
    obtain ⟨ne,s⟩ := mem_erase.mp hx
    exact mem_sdiff.mpr ⟨intact _ hi s, keep i a x s fun _ => ne⟩
  · intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp (lz hx)
    exact mem_sdiff.mpr ⟨ls hx, keep j (sub hj) x xj fun e =>
      ((mem_sdiff.mp (inc e)).2 hj).elim⟩
  · rw [card_union_of_disjoint dp,lc]
    have up : 0 < (T i).card := card_pos.mpr ⟨_,p⟩
    have down : P.card = (T i).card - 1 := card_erase_of_mem p
    omega
  · intro x hx
    rcases mem_union.mp hx with hv | hv
    · obtain ⟨e,u⟩ := mem_erase.mp hv
      exact q.preserve (intact i hi p) (intact i hi u) e.symm
        (r.pairs i a (y i) p x u e.symm)
    · exact le x hv

end ExactOne
