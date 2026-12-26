module

public import ExactOne.Twenty.Final
public import ExactOne.Block

@[expose] public section

/-!
# Exact maxima for hypergraphs as families of sets

The vertex type need not be finite for the upper bounds on finite subsets.
The subcollection P can be any set of sets. For the construction we
pass from labels to actual sets, choosing one representative per set.
-/

open Finset

namespace ExactOne

/-- Every vertex belongs to an edge. For any chosen subfamily P, every
finite set D whose members each lie in exactly one chosen edge has size ≤ n. -/
def Admissible {V : Type} (H : Set (Set V)) (n : ℕ) : Prop :=
  (∀ x : V, ∃ e ∈ H, x ∈ e) ∧
  ∀ D : Finset V, ∀ P ⊆ H, (∀ x ∈ D, ∃! e, e ∈ P ∧ x ∈ e) → D.card ≤ n

/-- Attainable numbers of vertices with partition limit n. -/
def sizes (n : ℕ) : Set ℕ :=
  {k | ∃ (V : Type) (f : Fintype V), @Fintype.card V f = k ∧
    ∃ H : Set (Set V), Admissible H n}

/-- Converting to a relation needs only one incident edge per listed vertex. -/
theorem as_relation {V : Type} {H : Set (Set V)} {n : ℕ} (h : Admissible H n)
    (B : Finset V) :
    ∃ A : Finset (Set V), Covers (fun e x => x ∈ e) A B ∧
      ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once (fun e x => x ∈ e) S x) → D.card ≤ n := by
  classical
  let f : V → Set V := fun x => Classical.choose (h.1 x)
  have hf (x : V) : f x ∈ H ∧ x ∈ f x := Classical.choose_spec (h.1 x)
  refine ⟨B.image f,fun x hx => ⟨f x,mem_image_of_mem f hx,(hf x).2⟩,?_⟩
  intro S sub D _ hd
  apply h.2 D (↑S)
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp (sub he)
    exact (hf x).1
  · intro x hx
    obtain ⟨e,he,hx',hu⟩ := hd x hx
    exact ⟨e,⟨he,hx'⟩,fun j hj => hu j hj.1 hj.2⟩

theorem into_sizes {E V : Type} {R : E → V → Prop} {A : Finset E} {B : Finset V}
    {n : ℕ} (hc : Covers R A B)
    (hb : ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once R S x) → D.card ≤ n) :
    B.card ∈ sizes n := by
  classical
  let edge (i : E) : Set (↥B) := {x | R i x.val}
  refine ⟨↥B,inferInstance,Fintype.card_coe B,edge '' (↑A),?_,?_⟩
  · intro x
    obtain ⟨i,hi,hr⟩ := hc x x.property
    exact ⟨edge i,⟨i,hi,rfl⟩,hr⟩
  intro D P sub hd
  let g (e : ↥P) := Classical.choose (sub e.property)
  have hg (e : ↥P) : g e ∈ A ∧ edge (g e) = e.val := Classical.choose_spec (sub e.property)
  let S := A.filter (fun i => ∃ e : ↥P, g e = i)
  have sd : D.image Subtype.val ⊆ B := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  rw [← card_image_of_injOn (Subtype.val_injective.injOn (s := (↑D : Set (↥B))))]
  apply hb S (filter_subset _ _) _ sd
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨e,⟨he,ye⟩,hu⟩ := hd y hy
  let a : ↥P := ⟨e,he⟩
  refine ⟨g a,mem_filter.mpr ⟨(hg a).1,⟨a,rfl⟩⟩,?_,?_⟩
  · change y ∈ edge (g a)
    rw [(hg a).2]
    exact ye
  · intro i hi yi
    obtain ⟨b,rfl⟩ := (mem_filter.mp hi).2
    change y ∈ edge (g b) at yi
    rw [(hg b).2] at yi
    exact congrArg g (Subtype.ext (hu _ ⟨b.property,yi⟩))

theorem at_most_sixty_five {V : Type} {H : Set (Set V)}
    (h : Admissible H 20) (B : Finset V) : B.card ≤ 65 := by
  obtain ⟨A,hc,hb⟩ := as_relation h B
  exact upper_twenty _ hc hb

theorem exact_twenty : IsGreatest (sizes 20) 65 := by
  constructor
  · obtain ⟨_,nv,hc,hb⟩ := lower_twenty
    rw [← nv]
    exact into_sizes hc hb
  · rintro k ⟨V,f,rfl,H,h⟩
    simpa using at_most_sixty_five h (univ : Finset V)

theorem exact_seven : IsGreatest (sizes 7) 16 := by
  constructor
  · have h := into_sizes lower_seven.1 lower_seven.2
    rwa [card_range] at h
  · rintro k ⟨V,f,rfl,H,h⟩
    obtain ⟨A,hc,hb⟩ := as_relation h (univ : Finset V)
    simpa using seven _ hc hb

end ExactOne
