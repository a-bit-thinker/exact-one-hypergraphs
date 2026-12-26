module

public import ExactOne.Peeling

@[expose] public section

open Finset

/-!
# Composing incidence systems

An outer row hits a union of blocks. If it is covered exactly once,
exactly one of its blocks was touched. This gives the lower bound at 20.
-/

namespace ExactOne

section
variable {A B C D : Type} (r : A → B → Prop) (q : C → D → Prop)

/-- A copy of r per outer label, plus the rows of q lifted to whole blocks. -/
def expand (z : C × A) : (C × B) ⊕ D → Prop
  | .inl (j, x) => z.1 = j ∧ r z.2 x
  | .inr y => q z.1 y

theorem expand_covers {s : Finset A} {t : Finset B} {u : Finset C} {v : Finset D}
    (hr : Covers r s t) (hq : Covers q u v) (hs : s.Nonempty) :
    Covers (expand r q) (u ×ˢ s) ((u ×ˢ t).disjSum v) := by
  intro x hx
  rcases mem_disjSum.mp hx with ⟨⟨i,y⟩,hm,rfl⟩ | ⟨y,hm,rfl⟩
  · obtain ⟨hi,hy⟩ := mem_product.mp hm
    obtain ⟨a,ha,h⟩ := hr y hy
    exact ⟨(i,a), mem_product.mpr ⟨hi,ha⟩,rfl,h⟩
  · obtain ⟨i,hi,h⟩ := hq y hm
    obtain ⟨a,ha⟩ := hs
    exact ⟨(i,a),mem_product.mpr ⟨hi,ha⟩,h⟩

theorem expand_budget {s : Finset A} {t : Finset B} {u : Finset C} {v : Finset D}
    {m n : ℕ} (hr : Budget r s t m 0) (hq : Budget q u v n m) :
    Budget (expand r q) (u ×ˢ s) ((u ×ˢ t).disjSum v) n 0 := by
  classical
  intro S hS W hW hw
  let P := S.image Prod.fst
  let L := fun i => s.filter (fun a => (i,a) ∈ S)
  have lm (i : C) (a : A) : a ∈ L i ↔ (i,a) ∈ S :=
    ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨(mem_product.mp (hS h)).2,h⟩⟩
  let U := fun i => t.filter (Once r (L i))
  let Y := v.filter (Once q P)
  let F := fun i => (U i).image fun b => (i,b)
  have ub (i : C) : (F i).card ≤ m := by
    refine card_image_le.trans ?_
    simpa using hr (L i) (filter_subset _ _) (U i) (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2)
  have ps : P ⊆ u := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (hS hx)).1
  have b := hq P ps Y (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
  have sub : W ⊆ (P.biUnion F).disjSum Y := by
    intro x hx
    obtain ⟨⟨i,a⟩,hi,hr',hu⟩ := hw x hx
    have ip : i ∈ P := mem_image.mpr ⟨(i,a),hi,rfl⟩
    rcases mem_disjSum.mp (hW hx) with ⟨⟨j,y⟩,hm,rfl⟩ | ⟨y,hm,rfl⟩
    · change i = j ∧ r a y at hr'
      obtain ⟨rfl,hy⟩ := hr'
      have yo : Once r (L i) y := by
        refine ⟨a,(lm i _).mpr hi,hy,?_⟩
        intro a' ha' hr''
        exact congrArg Prod.snd (hu (i,a') ((lm i _).mp ha') ⟨rfl,hr''⟩)
      exact mem_disjSum.mpr (Or.inl ⟨(i,y),mem_biUnion.mpr ⟨i,ip,mem_image.mpr
        ⟨y,mem_filter.mpr ⟨(mem_product.mp hm).2,yo⟩,rfl⟩⟩,rfl⟩)
    · have yo : Once q P y := by
        refine ⟨i,ip,hr',?_⟩
        intro j hj hj'
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
        exact congrArg Prod.fst (hu z hz hj')
      exact mem_disjSum.mpr (Or.inr ⟨y,mem_filter.mpr ⟨hm,yo⟩,rfl⟩)
  rw [Nat.zero_mul, Nat.zero_add]
  apply (card_le_card sub).trans
  rw [card_disjSum]
  apply le_trans _ b
  apply Nat.add_le_add_right
  refine card_biUnion_le.trans ?_
  simpa only [nsmul_eq_mul, Nat.cast_id, mul_comm] using
    sum_le_card_nsmul P (fun i => (F i).card) m (fun i _ => ub i)

end

def inner (i x : ℕ) : Prop :=
  ([1,2,4,8,3,12,15,15][x]?.getD (0 : ℕ)).testBit i = true

def outer (i x : ℕ) : Prop :=
  ([3,5,6,9,10,12,17,18,20,24,30,30,30,29,29,29,27,27,27,23,23,23,15,15,15][x]?.getD
    (0 : ℕ)).testBit i = true

instance (i x : ℕ) : Decidable (inner i x) := by unfold inner; infer_instance
instance (i x : ℕ) : Decidable (outer i x) := by unfold outer; infer_instance

theorem from_counts (r : ℕ → ℕ → Prop) [∀ i x, Decidable (r i x)]
    (a b n k : ℕ)
    (h : ∀ S ∈ (range a).powerset,
       k * S.card + ((range b).filter fun x => (S.filter fun i => r i x).card = 1).card ≤ n) :
    Budget r (range a) (range b) n k := by
  intro S hS D hD hd
  apply le_trans _ (h S (mem_powerset.mpr hS))
  apply Nat.add_le_add_left
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,hr,hu⟩ := hd x hx
  refine mem_filter.mpr ⟨hD hx, card_eq_one.mpr ⟨i, ?_⟩⟩
  ext j
  simp only [mem_filter, mem_singleton]
  exact ⟨fun hj => hu j hj.1 hj.2, fun he => he.symm ▸ ⟨hi, hr⟩⟩

def labels := range 5 ×ˢ range 4
def vertices := (range 5 ×ˢ range 8).disjSum (range 25)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem lower_twenty :
    labels.card = 20 ∧ vertices.card = 65 ∧
    Covers (expand inner outer) labels vertices ∧
    ∀ S ⊆ labels, ∀ D ⊆ vertices,
      (∀ x ∈ D, Once (expand inner outer) S x) → D.card ≤ 20 := by
  refine ⟨by simp [labels], by simp [vertices], ?_, ?_⟩
  · exact expand_covers inner outer (by unfold Covers; decide)
      (by unfold Covers; decide) (by simp)
  · have a := from_counts inner 4 8 4 0 (by decide)
    have b := from_counts outer 5 25 20 4 (by decide)
    simpa only [Budget, Nat.zero_mul, Nat.zero_add, labels, vertices] using
      expand_budget inner outer a b

end ExactOne
