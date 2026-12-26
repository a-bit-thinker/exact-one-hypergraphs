module

public import ExactOne.Growth.Step

@[expose] public section

open Finset
open scoped Classical

/-!
# Projecting cliques and counting private pairs

A pair cannot disappear when both ends survive. If a clean end survives
and the other does not, the surviving end remembers exactly the missing
one. We count rows exposed by a simultaneous set of omissions.
-/

namespace ExactOne

variable {E V : Type} {R : E → V → Prop}

variable {A B C : Finset E} {U W F : Finset V} {f g : E → V} {k n : ℕ}

/-- If two ends of a pair remain in a cover, the row remains a pair. -/
theorem Step.preserve (p : Step R B W C F g) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (ne : x ≠ y) (e : Edge R B W x y) : Edge R C F x y := by
  obtain ⟨v,hv,l,r,t⟩ := e
  refine ⟨v,(p.left v).mpr ⟨hv,?_⟩,l,r,fun a ha => t a (p.sub ha)⟩
  intro i hi he
  have h := (p.key i hi).2.2
  exact ne ((h x hx (he ▸ l)).trans (h y hy (he ▸ r)).symm)

/-- A dropped end of a pair forces the other end into the next cover. -/
theorem Step.keep_other (p : Step R B W C F g) {x y : E} (hx : x ∉ C)
    (e : Edge R B W x y) : y ∈ C := by
  obtain ⟨v,hv,_,_,t⟩ := e
  obtain ⟨a,ha,ra⟩ := p.cov v hv
  rcases t a (p.sub ha) ra with rfl | rfl
  · contradiction
  · exact ha

theorem Step.trace (p : Step R B W C F g) {x y : E} (hx : x ∉ C)
    (clean : y ∉ extra R C F) (e : Edge R B W x y) :
    R x (g y) ∧ ∀ i ∈ B \ C, R i (g y) → i = x := by
  have hy := p.keep_other hx e
  obtain ⟨v,hv,l,r,t⟩ := e
  have eg : v = g y := p.unique hy clean hv ⟨r, by
    intro j hj rj
    exact (t j (p.sub hj) rj).resolve_left fun h => hx (h ▸ hj)⟩
  rw [← eg]
  refine ⟨l, ?_⟩
  intro i hi ri
  exact (t i (mem_sdiff.mp hi).1 ri).resolve_right
    fun h => (mem_sdiff.mp hi).2 (h.symm ▸ hy)

theorem Step.new_mark (p : Step R B W C F g) {x y : E} (hx : x ∉ C) (hB : x ∈ B)
    (hy : y ∈ C) (clean : y ∉ extra R C F) (r : R x (g y)) :
    y ∉ extra R B W := by
  intro h
  obtain ⟨v,hv,rv,t⟩ := (mem_filter.mp h).2
  have eg : v = g y := p.unique hy clean hv ⟨rv,fun j hj => t j (p.sub hj)⟩
  exact hx ((t x hB (by rw [eg]; exact r)).symm ▸ hy)

theorem Step.dropped_clean (p : Step R B W C F g) :
    B \ C ⊆ B \ (extra R B W ∪ extra R C F) := by
  intro x hx
  obtain ⟨b,h⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨b, ?_⟩
  intro ha
  rcases mem_union.mp ha with a | a
  · obtain ⟨v,hv,_,l⟩ := (mem_filter.mp a).2
    obtain ⟨i,hi,ri⟩ := p.cov v hv
    exact h ((l i (p.sub hi) ri) ▸ hi)
  · exact h (extra_sub a)

/-- Ordered by the omitted end, the rows scored by a retained end. -/
noncomputable def exposed (R : E → V → Prop) (C : Finset E) (F : Finset V)
    (O : Finset E) (y : E) :=
  F.filter fun v => Lone R O y v ∧ Once R (C \ O) v

theorem exposed_lower [Nonempty V] {O L : Finset E} {y : E}
    (o : O ⊆ C) (hy : y ∈ O) (u : L ⊆ C \ O)
    (h : ∀ x ∈ L, Edge R C F y x) :
    L.card ≤ (exposed R C F O y).card := by
  have chooseRow (x : E) : ∃ v, x ∈ L → v ∈ exposed R C F O y ∧
      Lone R (C \ O) x v := by
    by_cases hx : x ∈ L
    · obtain ⟨v,hv,ry,rx,t⟩ := h x hx
      have l : Lone R (C \ O) x v := by
        refine ⟨rx, fun i hi ri => ?_⟩
        obtain ⟨a,b⟩ := mem_sdiff.mp hi
        exact (t i a ri).resolve_left fun g => b (g.symm ▸ hy)
      refine ⟨v,fun _ => ⟨mem_filter.mpr ⟨hv,⟨ry,?_⟩,x,u hx,l⟩,l⟩⟩
      intro i hi ri
      exact (t i (o hi) ri).resolve_right
        fun g => (mem_sdiff.mp (u hx)).2 (g ▸ hi)
    · exact ⟨Classical.arbitrary V,fun a => (hx a).elim⟩
  let b (x : E) := Classical.choose (chooseRow x)
  have hb (x : E) (hx : x ∈ L) : b x ∈ exposed R C F O y ∧ Lone R (C \ O) x (b x) :=
    Classical.choose_spec (chooseRow x) hx
  apply card_le_card_of_injOn b (fun x hx => (hb x hx).1)
  intro i hi j hj e
  exact (hb j hj).2.2 i (u hi) (by rw [← e]; exact (hb i hi).2.1)

theorem exposed_total [Nonempty V] {O : Finset E} (o : O ⊆ C)
    (avoid : Disjoint O (extra R C F)) (hb : Budget R C F n k) :
    k * C.card + (extra R C F).card + (∑ y ∈ O, (exposed R C F O y).card)
      ≤ n + k * O.card := by
  let P := exposed R C F O
  obtain ⟨D,hD,hc,hu⟩ := extra_rows (Subset.refl (extra R C F))
  have pw : (O : Set E).PairwiseDisjoint P := by
    intro i hi j hj hn
    refine disjoint_left.mpr fun v vi vj => hn ?_
    exact (mem_filter.mp vj).2.1.2 i hi (mem_filter.mp vi).2.1.1
  have dis : Disjoint D (O.biUnion P) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨y,hy,hp⟩ := mem_biUnion.mp hw
    obtain ⟨i,hi,t⟩ := hu v hv
    have he := t.2 y (o hy) (mem_filter.mp hp).2.1.1
    exact disjoint_left.mp avoid (he ▸ hy) hi
  have r : O.biUnion P ⊆ F := biUnion_subset.mpr fun y _ => filter_subset _ _
  have hit := hb (C \ O) sdiff_subset (D ∪ O.biUnion P)
    (union_subset hD r) (by
      intro v hv
      rcases mem_union.mp hv with a | a
      · obtain ⟨i,hi,t⟩ := hu v a
        exact ⟨i, mem_sdiff.mpr ⟨extra_sub hi,fun hx => disjoint_left.mp avoid hx hi⟩,
          t.1,fun j hj => t.2 j (mem_sdiff.mp hj).1⟩
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp a
        exact (mem_filter.mp hj).2.2)
  rw [card_union_of_disjoint dis,hc,card_biUnion pw] at hit
  have eq := congrArg (k * ·) (card_sdiff_add_card_eq_card o)
  rw [Nat.mul_add] at eq
  change k * C.card + (extra R C F).card + (∑ y ∈ O, (P y).card) ≤ _
  omega

/-- Select one marked end from each disjoint group. For every selection,
the other ends must use up the remaining budget. -/
theorem omission [Nonempty V] {I : Finset E} {T : E → Finset E}
    (hb : Budget R C F n 8) (dis : (I : Set E).PairwiseDisjoint T)
    (y : E → E) (sel : ∀ i ∈ I, y i ∈ T i)
    (safe : ∀ i ∈ I, y i ∈ C \ extra R C F)
    (neigh : ∀ i ∈ I, ∃ L ⊆ C \ I.image y, (T i).card + 4 ≤ L.card ∧
      ∀ x ∈ L, Edge R C F (y i) x) :
    8 * C.card + (extra R C F).card + (I.biUnion T).card ≤ n + 4 * I.card := by
  have inj : Set.InjOn y ↑I := by
    intro i hi j hj h
    by_contra ne
    exact disjoint_left.mp (dis hi hj ne) (sel i hi) (by rw [h]; exact sel j hj)
  let O := I.image y
  have sub : O ⊆ C \ extra R C F := image_subset_iff.mpr safe
  obtain ⟨sub,avoid⟩ := subset_sdiff.mp sub
  have up := exposed_total sub avoid hb
  dsimp [O] at up
  rw [sum_image inj,card_image_of_injOn inj] at up
  have down : ∑ i ∈ I, ((T i).card + 4) ≤ ∑ i ∈ I, (exposed R C F (I.image y) (y i)).card := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨L,u,c,t⟩ := neigh i hi
    exact c.trans (exposed_lower sub (mem_image_of_mem y hi) u t)
  rw [sum_add_distrib, sum_const, ← card_biUnion dis] at down
  change _ + I.card * 4 ≤ _ at down
  omega

end ExactOne
