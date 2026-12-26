module

public import ExactOne.Growth.Assign

@[expose] public section

open Finset
open scoped Classical

/-!
# A minimum cover with its private rows retained as data

Strengthen the peeling argument to remember the minimizing cover and the
chosen witnesses, including when the current set of rows is empty.
-/

namespace ExactOne

variable {E V : Type} {R : E → V → Prop}

def Lone (R : E → V → Prop) (P : Finset E) (i : E) (x : V) : Prop :=
  R i x ∧ ∀ j ∈ P, R j x → j = i

/-- The labels which still have a private row after one is removed. -/
noncomputable def extra (R : E → V → Prop) (P : Finset E) (W : Finset V) : Finset E :=
  P.filter fun i => ∃ w ∈ W, Lone R P i w

/-- A minimum cover in A and the result of removing one private row per label. -/
structure Step (R : E → V → Prop) (A : Finset E) (U : Finset V)
    (B : Finset E) (W : Finset V) (f : E → V) : Prop where
  sub : B ⊆ A
  cov : Covers R B U
  best : ∀ S ⊆ A, Covers R S U → B.card ≤ S.card
  key : ∀ i ∈ B, f i ∈ U ∧ Lone R B i (f i)
  left : ∀ x, x ∈ W ↔ x ∈ U ∧ ∀ i ∈ B, x ≠ f i

theorem min_step [Nonempty V] {A : Finset E} {B : Finset V} {n k : ℕ}
    (hc : Covers R A B) (hb : Budget R A B n k) :
    ∃ P : Finset E, ∃ C : Finset V, ∃ f : E → V,
      Step R A B P C f ∧ Covers R P C ∧ Budget R P C n (k+1) ∧
      (k+1) * P.card ≤ n ∧ C.card + P.card = B.card := by
  classical
  let L := A.powerset.filter (fun S => Covers R S B)
  have ha : A ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hc⟩
  obtain ⟨P, hP, hmin⟩ := exists_min_image L Finset.card ⟨A, ha⟩
  obtain ⟨hs, hp⟩ := mem_filter.mp hP
  have sub := mem_powerset.mp hs
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have chooseOne : ∀ i, ∃ x, i ∈ P → x ∈ B ∧ R i x ∧ ∀ j ∈ P, R j x → j = i := by
    intro i
    by_cases hi : i ∈ P
    · have no : ¬ Covers R (P.erase i) B := by
        intro hx
        have hl : P.erase i ∈ L :=
          mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset i P) sub), hx⟩
        have hm := hmin _ hl
        rw [card_erase_of_mem hi] at hm
        have hpos := card_pos.mpr (show P.Nonempty from ⟨i, hi⟩)
        omega
      unfold Covers at no
      push Not at no
      obtain ⟨x, hx, he⟩ := no
      obtain ⟨j, hj, hr⟩ := hp x hx
      have uniq : ∀ j ∈ P, R j x → j = i := by
        intro t ht rt
        by_contra hne
        exact he t (mem_erase.mpr ⟨hne, ht⟩) rt
      exact ⟨x, fun _ => ⟨hx, uniq j hj hr ▸ hr, uniq⟩⟩
    · exact ⟨v, fun h => (hi h).elim⟩
  let f (i : E) := Classical.choose (chooseOne i)
  have hf (i : E) : i ∈ P → f i ∈ B ∧ R i (f i) ∧ ∀ j ∈ P, R j (f i) → j = i :=
    Classical.choose_spec (chooseOne i)
  have inj : Set.InjOn f ↑P := by
    intro i hi j hj he
    exact (hf j hj).2.2 i hi (he ▸ (hf i hi).2.1)
  have img : P.image f ⊆ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hf i hi).1
  let C := B \ P.image f
  have next : Budget R P C n (k+1) := by
    intro S hS D hD hd
    have hDC : D ⊆ B := Subset.trans hD sdiff_subset
    have hIS := image_mono (f := f) hS
    have hi : Disjoint D (S.image f) := by
      exact disjoint_left.mpr fun x hx hu => (mem_sdiff.mp (hD hx)).2 (hIS hu)
    have hh := hb S (Subset.trans hS sub) (D ∪ S.image f)
      (union_subset hDC (Subset.trans hIS img)) (by
        intro x hx
        rcases mem_union.mp hx with h | h
        · exact hd x h
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
          obtain ⟨_, hr, hu⟩ := hf i (hS hi)
          exact ⟨i, hi, hr, fun j hj => hu j (hS hj)⟩)
    rw [card_union_of_disjoint hi, card_image_of_injOn (inj.mono hS)] at hh
    rw [Nat.succ_mul]
    omega
  have bd := next P (Subset.rfl) ∅ (empty_subset _) (by simp)
  simp only [card_empty, add_zero] at bd
  refine ⟨P,C,f,⟨sub,hp,?_,hf,?_⟩,fun x hx => hp x (mem_sdiff.mp hx).1,next,bd,?_⟩
  · intro S hS hs
    exact hmin S (mem_filter.mpr ⟨mem_powerset.mpr hS, hs⟩)
  · intro x
    simp [C, eq_comm]
  · have hct := card_sdiff_add_card_eq_card img
    rwa [card_image_of_injOn inj] at hct

variable {A B C : Finset E} {U W F : Finset V} {f g : E → V} {k n : ℕ}

theorem extra_sub : extra R B W ⊆ B := filter_subset _ _

theorem Step.kept (p : Step R A U B W f) : W ⊆ U :=
  fun x hx => ((p.left x).mp hx).1

theorem Step.after (p : Step R A U B W f) : Covers R B W :=
  fun x hx => p.cov x (p.kept hx)

theorem Step.unique (p : Step R A U B W f) {i : E} (hi : i ∈ B)
    (clean : i ∉ extra R B W) {x : V} (hx : x ∈ U) (l : Lone R B i x) : x = f i := by
  by_contra e
  apply clean
  refine mem_filter.mpr ⟨hi, x, (p.left x).mpr ⟨hx, ?_⟩, l⟩
  intro j hj he
  have eq : j = i := l.2 j hj (by rw [he]; exact (p.key j hj).2.1)
  exact e (eq ▸ he)

theorem Step.injective (p : Step R A U B W f) : Set.InjOn f ↑B := by
  intro i hi j hj h
  exact (p.key j hj).2.2 i hi (by rw [← h]; exact (p.key i hi).2.1)

/-- Given a private row for every label in L, we may simultaneously score one
for each such label, even after dropping labels outside L. -/
theorem extra_rows [Nonempty V] {L : Finset E} (h : L ⊆ extra R B W) :
    ∃ D ⊆ W, D.card = L.card ∧ ∀ x ∈ D, ∃ i ∈ L, Lone R B i x := by
  have sel (i : E) : ∃ x, i ∈ L → x ∈ W ∧ Lone R B i x := by
    by_cases hi : i ∈ L
    · obtain ⟨x,hx,l⟩ := (mem_filter.mp (h hi)).2
      exact ⟨x,fun _ => ⟨hx,l⟩⟩
    · exact ⟨Classical.arbitrary V,fun a => (hi a).elim⟩
  let v (i : E) := Classical.choose (sel i)
  have hv (i : E) (hi : i ∈ L) : v i ∈ W ∧ Lone R B i (v i) :=
    Classical.choose_spec (sel i) hi
  have inj : Set.InjOn v ↑L := by
    intro i hi j hj e
    exact (hv j hj).2.2 i (extra_sub (h hi)) (by rw [← e]; exact (hv i hi).2.1)
  refine ⟨L.image v, ?_, card_image_of_injOn inj, ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hv i hi).1
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨i,hi,(hv i hi).2⟩

theorem extra_bound [Nonempty V] (hb : Budget R B W n k) :
    k * B.card + (extra R B W).card ≤ n := by
  obtain ⟨D,hd,he,hu⟩ := extra_rows (Subset.refl (extra R B W))
  rw [← he]
  apply hb _ Subset.rfl _ hd
  intro x hx
  obtain ⟨i,hi,li⟩ := hu x hx
  exact ⟨i,extra_sub hi,li⟩

/-- The private row of a label in the new cover also sees a dropped label. -/
noncomputable def near (R : E → V → Prop) (f : E → V) (K : Finset E) (i : E) :=
  K.filter fun j => R i (f j)

theorem near_bound (p : Step R A U B W f) (hb : Budget R A U n k)
    {K : Finset E} (hK : K ⊆ B) {X : Finset E} (hX : X ⊆ A \ B) :
    k * B.card + k * X.card + K.card ≤ n + (X.biUnion (near R f K)).card := by
  let N := X.biUnion (near R f K)
  have hN : N ⊆ K := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hD : K \ N ⊆ B := Subset.trans sdiff_subset hK
  have ht : (K \ N).image f ⊆ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (p.key i (hD hi)).1
  have hd : Disjoint B X := disjoint_left.mpr fun _ hi hx => (mem_sdiff.mp (hX hx)).2 hi
  have test := hb (B ∪ X) (union_subset p.sub (Subset.trans hX sdiff_subset))
    _ ht (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hr,hu⟩ := p.key i (hD hi)
      refine ⟨i,mem_union_left _ (hD hi),hr,?_⟩
      intro j hj h
      rcases mem_union.mp hj with a | a
      · exact hu j a h
      · exact ((mem_sdiff.mp hi).2 (mem_biUnion.mpr
          ⟨j,a,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩⟩)).elim)
  rw [card_image_of_injOn (p.injective.mono hD), card_union_of_disjoint hd,
    Nat.mul_add] at test
  have eq := card_sdiff_add_card_eq_card hN
  change k * B.card + k * X.card + K.card ≤ n + N.card
  omega

/-- A residual row supported exactly on the pair, relative to B. -/
def Edge (R : E → V → Prop) (B : Finset E) (W : Finset V) (i j : E) : Prop :=
  ∃ x ∈ W, R i x ∧ R j x ∧ ∀ a ∈ B, R a x → a = i ∨ a = j

theorem Edge.symm {i j : E} (e : Edge R B W i j) : Edge R B W j i := by
  obtain ⟨x,hx,l,r,h⟩ := e
  exact ⟨x,hx,r,l,fun a ha ra => (h a ha ra).symm⟩

theorem Step.exchange (p : Step R A U B W f)
    {i x y : E} (hi : i ∈ A) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (cx : x ∉ extra R B W) (cy : y ∉ extra R B W)
    (rx : R i (f x)) (ry : R i (f y)) :
    Edge R B W x y := by
  let D := (B.erase x).erase y
  have sub : D ⊆ B := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have no : ¬ Covers R (insert i D) U := by
    intro hc
    have h := p.best _ (insert_subset hi (Subset.trans sub p.sub)) hc
    have u := card_insert_le i D
    have he : D.card = B.card - 1 - 1 := by
      dsimp [D]
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
    have l := card_pos.mpr (show (B.erase x).Nonempty from
      ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩⟩)
    rw [card_erase_of_mem hx] at l
    omega
  unfold Covers at no
  push Not at no
  obtain ⟨v,hv,miss⟩ := no
  have outs : ¬ R i v := miss i (mem_insert_self _ _)
  have loc : ∀ a ∈ B, R a v → a = x ∨ a = y := by
    intro a ha ra
    by_cases ux : a = x
    · exact .inl ux
    by_cases uy : a = y
    · exact .inr uy
    exact (miss a (mem_insert_of_mem (mem_erase.mpr
      ⟨uy,mem_erase.mpr ⟨ux,ha⟩⟩)) ra).elim
  obtain ⟨a,ha,ra⟩ := p.cov v hv
  have left : R x v := by
    by_contra h
    have z : ∀ j ∈ B, R j v → j = y := by
      intro j hj rj
      exact (loc j hj rj).resolve_left (fun e => h (e ▸ rj))
    exact outs (by rw [p.unique hy cy hv ⟨(z a ha ra) ▸ ra,z⟩]; exact ry)
  have right : R y v := by
    by_contra h
    have z : ∀ j ∈ B, R j v → j = x := by
      intro j hj rj
      exact (loc j hj rj).resolve_right (fun e => h (e ▸ rj))
    exact outs (by rw [p.unique hx cx hv ⟨left,z⟩]; exact rx)
  refine ⟨v, (p.left v).mpr ⟨hv,?_⟩,left,right,loc⟩
  intro j hj e
  have hu := (p.key j hj).2.2
  exact ne ((hu x hx (e ▸ left)).trans (hu y hy (e ▸ right)).symm)

end ExactOne
