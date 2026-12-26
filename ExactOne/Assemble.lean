module

public import ExactOne.Hypergraph

@[expose] public section

/-!
# Joining blocks of unequal sizes

B is the vertex set, A the edge indices. Every block can have a
different label type, vertex type, partition limit and number of vertices.
-/

open Finset
open scoped Classical
noncomputable section
namespace ExactOne

structure Block (c m : ℕ) where
  E : Type
  V : Type
  R : E → V → Prop
  A : Finset E
  B : Finset V
  size : B.card = m
  ne : A.Nonempty
  covers : Covers R A B
  cost : ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once R S x) → D.card ≤ c

abbrev Can (c m : ℕ) := Nonempty (Block c m)

theorem can_one : Can 1 1 := by
  refine ⟨⟨ℕ,ℕ,fun _ _ => True,{0},{0},card_singleton _,by simp,?_,?_⟩⟩
  · exact fun _ _ => ⟨0,mem_singleton_self _,trivial⟩
  · intro S _ D h _
    simpa using card_le_card h

theorem can_size {c m : ℕ} (h : Can c m) : m ∈ sizes c := by
  obtain ⟨b⟩ := h
  rw [← b.size]
  exact into_sizes b.covers b.cost

namespace Block
variable {c m : ℕ → ℕ} (f : ∀ i, Block (c i) (m i))

abbrev Labels := (i : ℕ) × (f i).E
abbrev Points := (i : ℕ) × (f i).V

def incidence (q : ℕ → ℕ → Prop) (z : Labels f) : (Points f) ⊕ ℕ → Prop
  | .inl ⟨i,x⟩ => ∃ a, z = ⟨i,a⟩ ∧ (f i).R a x
  | .inr y => q z.fst y

def Alabel (u : Finset ℕ) := u.sigma fun i => (f i).A
def Bpoint (u v : Finset ℕ) := (u.sigma fun i => (f i).B).disjSum v

include f in
theorem assemble {n : ℕ} {u v : Finset ℕ} {q : ℕ → ℕ → Prop}
    (uc : u.Nonempty) (hc : Covers q u v)
    (hb : ∀ P ⊆ u, ∀ Y ⊆ v, (∀ y ∈ Y, Once q P y) → (∑ i ∈ P, c i) + Y.card ≤ n) :
    Can n ((∑ i ∈ u, m i) + v.card) := by
  refine ⟨⟨Labels f, (Points f) ⊕ ℕ, incidence f q, Alabel f u, Bpoint f u v,?_,?_,?_,?_⟩⟩
  · simp [Bpoint,card_sigma,Block.size]
  · obtain ⟨i,hi⟩ := uc
    obtain ⟨a,ha⟩ := (f i).ne
    exact ⟨⟨i,a⟩,mem_sigma.mpr ⟨hi,ha⟩⟩
  · intro x hx
    rcases mem_disjSum.mp hx with ⟨⟨i,y⟩,hm,rfl⟩ | ⟨y,hm,rfl⟩
    · obtain ⟨hi,hy⟩ := mem_sigma.mp hm
      obtain ⟨a,ha,h⟩ := (f i).covers y hy
      exact ⟨⟨i,a⟩, mem_sigma.mpr ⟨hi,ha⟩,a,rfl,h⟩
    · obtain ⟨i,hi,h⟩ := hc y hm
      obtain ⟨a,ha⟩ := (f i).ne
      exact ⟨⟨i,a⟩,mem_sigma.mpr ⟨hi,ha⟩,h⟩
  intro S hS W hW hw
  let P := S.image Sigma.fst
  let L := fun i => (f i).A.filter (fun a => (⟨i,a⟩ : Labels f) ∈ S)
  have lm (i : ℕ) (a : (f i).E) : a ∈ L i ↔ (⟨i,a⟩ : Labels f) ∈ S :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_sigma.mp (hS h)).2,h⟩⟩
  let U := fun i => (f i).B.filter (Once (f i).R (L i))
  let Y := v.filter (Once q P)
  have ub (i : ℕ) : (U i).card ≤ c i :=
    (f i).cost (L i) (filter_subset _ _) (U i) (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2)
  have ps : P ⊆ u := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_sigma.mp (hS hx)).1
  have b := hb P ps Y (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
  have sub : W ⊆ (P.sigma U).disjSum Y := by
    intro x hx
    obtain ⟨z,hz,hr,hu⟩ := hw x hx
    rcases mem_disjSum.mp (hW hx) with ⟨⟨i,y⟩,hm,rfl⟩ | ⟨y,hm,rfl⟩
    · obtain ⟨a,rfl,hy⟩ := hr
      have ip : i ∈ P := mem_image.mpr ⟨⟨i,a⟩,hz,rfl⟩
      have yo : Once (f i).R (L i) y := by
        refine ⟨a,(lm i _).mpr hz,hy,?_⟩
        intro a' ha' hr'
        have e := hu ⟨i,a'⟩ ((lm i _).mp ha') ⟨a',rfl,hr'⟩
        exact eq_of_heq (Sigma.mk.inj e).2
      exact mem_disjSum.mpr (Or.inl ⟨⟨i,y⟩,mem_sigma.mpr
        ⟨ip,mem_filter.mpr ⟨(mem_sigma.mp hm).2,yo⟩⟩,rfl⟩)
    · have yo : Once q P y := by
        refine ⟨z.fst,mem_image_of_mem _ hz,hr,?_⟩
        intro j hj hj'
        obtain ⟨w,hw',rfl⟩ := mem_image.mp hj
        exact congrArg Sigma.fst (hu w hw' hj')
      exact mem_disjSum.mpr (Or.inr ⟨y,mem_filter.mpr ⟨hm,yo⟩,rfl⟩)
  apply (card_le_card sub).trans
  rw [card_disjSum,card_sigma]
  exact (Nat.add_le_add_right (sum_le_sum (fun i _ => ub i)) _).trans b

end Block

abbrev Menu := List (ℕ × ℕ)

def entry (A : Menu) (i : ℕ) : ℕ × ℕ := A[i]?.getD (1,1)

def incidenceMask (w : List ℕ) (i x : ℕ) : Prop :=
  (w[x]?.getD 0).testBit i = true

instance (w : List ℕ) (i x : ℕ) : Decidable (incidenceMask w i x) := by
  unfold incidenceMask
  infer_instance

theorem menu_rule {n b : ℕ} (A : Menu) (w : List ℕ)
    (known : ∀ a ∈ A, Can a.1 a.2)
    (ne : (range A.length).Nonempty)
    (size : (∑ i ∈ range A.length, (entry A i).2) + w.length = b)
    (hc : Covers (incidenceMask w) (range A.length) (range w.length))
    (test : ∀ P ∈ (range A.length).powerset,
      (∑ i ∈ P, (entry A i).1) +
        ((range w.length).filter fun x =>
          (P.filter fun i => incidenceMask w i x).card = 1).card ≤ n) :
    Can n b := by
  have ok (i : ℕ) : Can (entry A i).1 (entry A i).2 := by
    unfold entry
    cases e : A[i]? with
    | none => exact can_one
    | some a => exact known a (List.mem_of_getElem? e)
  let f (i : ℕ) := Classical.choice (ok i)
  rw [← size, ← card_range w.length]
  apply Block.assemble (c := fun i => (entry A i).1) (m := fun i => (entry A i).2) f ne hc
  intro P hP Y hY hy
  apply le_trans _ (test P (mem_powerset.mpr hP))
  apply Nat.add_le_add_left
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,hr,hu⟩ := hy x hx
  refine mem_filter.mpr ⟨hY hx,card_eq_one.mpr ⟨i,?_⟩⟩
  ext j
  rw [mem_filter,mem_singleton]
  exact ⟨fun h => hu j h.1 h.2, fun he => he.symm ▸ ⟨hi,hr⟩⟩

theorem bound_on_sizes {n k : ℕ} (h : k ∈ sizes n) :
    k ≤ ∑ i ∈ range n, n / (i + 1) := by
  obtain ⟨V,f,rfl,H,hH⟩ := h
  obtain ⟨A,hc,hb⟩ := as_relation hH (univ : Finset V)
  simpa using divisor_bound _ hc hb

theorem at_bound {n k : ℕ} (h : Can n k)
    (he : (∑ i ∈ range n, n / (i + 1)) = k) : IsGreatest (sizes n) k :=
  ⟨can_size h, fun _ ha => (bound_on_sizes ha).trans_eq he⟩

theorem can_two : Can 2 3 := by
  apply menu_rule [(1,1),(1,1)] [3] _ (by decide) (by decide)
    (by unfold Covers; decide) (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self]
  rintro a rfl
  exact can_one

end ExactOne
