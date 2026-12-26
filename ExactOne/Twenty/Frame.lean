module

public import ExactOne.Peeling

@[expose] public section

/-!
# Counting projections of the residual incidence system at twenty

The function miss satisfies a discrete mean inequality on deletions.
Rounding at each step yields a lower bound on every projection, and
identifies exact equalities when the division is exact.
-/

open Finset
open scoped Classical

noncomputable section
namespace ExactOne

/-- The system that would remain after two rounds in a 66-vertex example. -/
structure Frame (E V : Type) where
  X : Finset E
  B : Finset V
  R : E → V → Prop
  labels : X.card = 10
  rows : B.card = 36
  covered : Covers R X B
  budget : Budget R X B 20 2

namespace Frame
variable {E V : Type} [DecidableEq E] (F : Frame E V)
variable {P T U : Finset E} {i j k : E} {x : V}

/-- The columns of P incident to row x. -/
def tr (P : Finset E) (x : V) := P.filter (fun i => F.R i x)

omit [DecidableEq E] in
@[simp]
theorem mem_tr : i ∈ F.tr P x ↔ i ∈ P ∧ F.R i x := mem_filter

def fiber (P T : Finset E) := F.B.filter (fun x => F.tr P x = T)
def ct (P T : Finset E) := (F.fiber P T).card
def miss (P : Finset E) := F.ct P ∅
def singles (P : Finset E) := F.B.filter (fun x => (F.tr P x).card = 1)

@[simp]
theorem mem_fiber : x ∈ F.fiber P T ↔ x ∈ F.B ∧ F.tr P x = T := mem_filter

theorem positive : 0 < F.ct P T ↔ ∃ x ∈ F.B, F.tr P x = T := by
  simp only [ct, card_pos, Finset.Nonempty, mem_fiber]

theorem absent (h : F.ct P T = 0) (hx : x ∈ F.B) : F.tr P x ≠ T := by
  intro he
  have hp := F.positive.mpr ⟨x,hx,he⟩
  omega

theorem unique (h : F.ct P T = 1) {y : V} (hx : x ∈ F.B)
    (hy : y ∈ F.B) (ht : F.tr P x = T) (ht' : F.tr P y = T) : x = y := by
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  have u := (F.mem_fiber.mpr ⟨hx,ht⟩)
  have v := (F.mem_fiber.mpr ⟨hy,ht'⟩)
  rw [hz, mem_singleton] at u v
  exact u.trans v.symm

theorem empty_miss : F.miss ∅ = 36 := by
  simp [miss, ct, fiber, tr, F.rows]

theorem miss_zero : F.miss P = 0 ↔ Covers F.R P F.B := by
  constructor
  · intro h x hx
    have nz := F.absent h hx
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr nz
    exact ⟨i,F.mem_tr.mp hi⟩
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨x,hx,ht⟩ := F.positive.mp hp
    obtain ⟨i,hi,hr⟩ := h x hx
    have m := F.mem_tr.mpr ⟨hi,hr⟩
    rw [ht] at m
    exact notMem_empty _ m

omit [DecidableEq E] in
theorem once_iff : Once F.R P x ↔ (F.tr P x).card = 1 := by
  rw [card_eq_one]
  constructor
  · rintro ⟨i,hi,hr,hu⟩
    refine ⟨i,?_⟩
    ext j
    rw [mem_tr,mem_singleton]
    exact ⟨fun h => hu j h.1 h.2, fun he => he.symm ▸ ⟨hi,hr⟩⟩
  · rintro ⟨i,he⟩
    have hi := F.mem_tr.mp (he.symm ▸ mem_singleton_self i : i ∈ F.tr P x)
    refine ⟨i, hi.1, hi.2, fun j hj hr => ?_⟩
    have h := F.mem_tr.mpr ⟨hj,hr⟩
    rwa [he,mem_singleton] at h

omit [DecidableEq E] in
theorem charge (hp : P ⊆ F.X) :
    2 * P.card + (F.singles P).card ≤ 20 :=
  F.budget P hp _ (filter_subset _ _) (fun _ hx => F.once_iff.mpr (mem_filter.mp hx).2)

theorem count_singles :
    ∑ i ∈ P, F.ct P {i} = (F.singles P).card := by
  have inj : Function.Injective (fun i : E => ({i} : Finset E)) :=
    fun _ _ h => singleton_inj.mp h
  have a := sum_card_fiberwise_eq_card_filter F.B (P.image fun i => ({i} : Finset E)) (F.tr P)
  rw [sum_image inj.injOn] at a
  unfold ct fiber singles
  refine a.trans (congrArg Finset.card (filter_congr ?_))
  intro x _
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact card_eq_one.mpr ⟨i,hi.symm⟩
  · intro h
    obtain ⟨i,hi⟩ := card_eq_one.mp h
    have m : i ∈ F.tr P x := by rw [hi]; simp
    exact mem_image.mpr ⟨i,(F.mem_tr.mp m).1,hi.symm⟩

@[simp]
theorem tr_erase (P : Finset E) (i : E) (x : V) :
    F.tr (P.erase i) x = (F.tr P x).erase i := filter_erase _ _ _

theorem tr_insert (P : Finset E) (i : E) (x : V) :
    F.tr (insert i P) x = if F.R i x then insert i (F.tr P x) else F.tr P x := by
  exact filter_insert _ _ _

theorem drop (ht : i ∉ T) :
    F.ct (P.erase i) T = F.ct P T + F.ct P (insert i T) := by
  have part : F.fiber (P.erase i) T = F.fiber P T ∪ F.fiber P (insert i T) := by
    ext x
    simp only [mem_fiber, mem_union, tr_erase, ← and_or_left]
    by_cases hi : i ∈ F.tr P x
    · have ne : F.tr P x ≠ T := fun h => ht (h ▸ hi)
      simp only [ne, false_or]
      apply and_congr_right
      intro _
      constructor
      · rintro rfl
        exact (insert_erase hi).symm
      · intro he
        rw [he,erase_insert ht]
    · have ne : F.tr P x ≠ insert i T := fun h => hi (h.symm ▸ mem_insert_self _ _)
      simp [erase_eq_of_notMem hi,ne]
  have dis : Disjoint (F.fiber P T) (F.fiber P (insert i T)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have eq := (F.mem_fiber.mp hx).2.symm.trans (F.mem_fiber.mp hy).2
    exact ht (eq.symm ▸ mem_insert_self _ _)
  exact (congrArg Finset.card part).trans (card_union_of_disjoint dis)

theorem erase_miss (P : Finset E) (i : E) :
    F.miss (P.erase i) = F.miss P + F.ct P {i} :=
  F.drop (notMem_empty _)

theorem mean (hp : P ⊆ F.X) :
    (∑ i ∈ P, F.miss (P.erase i)) + 2 * P.card ≤ P.card * F.miss P + 20 := by
  simp only [erase_miss, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,
    count_singles]
  have hh := F.charge hp
  omega

def Bound (s c : ℕ) : Prop := ∀ ⦃P : Finset E⦄, P ⊆ F.X → P.card = s → c ≤ F.miss P

theorem step {s c b : ℕ} (h : F.Bound s c)
    (ine : ∀ t : ℕ, (s+1)*c + 2*(s+1) ≤ (s+1)*t+20 → b ≤ t) :
    F.Bound (s+1) b := by
  intro P hp hc
  have lb : ∑ _i ∈ P, c ≤ ∑ i ∈ P, F.miss (P.erase i) := by
    refine sum_le_sum (fun i hi => h (Subset.trans (erase_subset i P) hp) ?_)
    rw [card_erase_of_mem hi,hc]
    rfl
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, hc] at lb
  have a := F.mean hp
  rw [hc] at a
  exact ine _ ((Nat.add_le_add_right lb _).trans a)

theorem bound0 : F.Bound 0 36 := by
  intro P _ hc
  rw [card_eq_zero.mp hc,F.empty_miss]
theorem bound1 : F.Bound 1 18 := F.step F.bound0 (by intro t; omega)
theorem bound2 : F.Bound 2 10 := F.step F.bound1 (by intro t; omega)
theorem bound3 : F.Bound 3 6 := F.step F.bound2 (by intro t; omega)
theorem bound4 : F.Bound 4 3 := F.step F.bound3 (by intro t; omega)
theorem bound5 : F.Bound 5 1 := F.step F.bound4 (by intro t; omega)

/-- Under equality, every one of the summands is minimal. -/
theorem tight_drop {s c : ℕ} (hp : P ⊆ F.X) (hc : P.card = s+1)
    (h : F.Bound s c) (eq : (s+1) * F.miss P + 20 = (s+1)*c + 2*(s+1))
    (hi : i ∈ P) : F.miss (P.erase i) = c := by
  have lb (j : E) (hj : j ∈ P) : c ≤ F.miss (P.erase j) := by
    apply h (Subset.trans (erase_subset j P) hp)
    rw [card_erase_of_mem hj,hc]
    rfl
  have ub := F.mean hp
  rw [hc,eq,← sum_erase_add P _ hi] at ub
  have rest : ∑ _j ∈ P.erase i, c ≤ ∑ j ∈ P.erase i, F.miss (P.erase j) :=
    sum_le_sum (fun j hj => lb j (mem_of_mem_erase hj))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi,hc,Nat.add_sub_cancel] at rest
  rw [Nat.succ_mul s c] at ub
  have low := lb i hi
  omega

theorem tight5 (hp : P ⊆ F.X) (hc : P.card = 5)
    (eq : F.miss P = 1) (hi : i ∈ P) : F.miss (P.erase i) = 3 :=
  F.tight_drop hp hc F.bound4 (by rw [eq]) hi

theorem tight4 (hp : P ⊆ F.X) (hc : P.card = 4)
    (eq : F.miss P = 3) (hi : i ∈ P) : F.miss (P.erase i) = 6 :=
  F.tight_drop hp hc F.bound3 (by rw [eq]) hi

/-- A minimum cover must have six columns. -/
theorem cover6 : ∃ P ⊆ F.X, P.card = 6 ∧ F.miss P = 0 := by
  let K := F.X.powerset.filter (fun A => Covers F.R A F.B)
  have hm : F.X ∈ K := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,F.covered⟩
  obtain ⟨A,ha,hle⟩ := exists_min_image K Finset.card ⟨F.X,hm⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp hs
  have zero := F.miss_zero.mpr hc
  have h1 (i : E) (hi : i ∈ A) : 1 ≤ F.ct A {i} := by
    by_contra! hh
    have hz : F.miss (A.erase i) = 0 := by rw [F.erase_miss]; omega
    have hK : A.erase i ∈ K := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) sub),F.miss_zero.mp hz⟩
    have lt := hle _ hK
    rw [card_erase_of_mem hi] at lt
    have pos := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
    omega
  have per : ∑ _i ∈ A, 1 ≤ ∑ i ∈ A, F.ct A {i} := sum_le_sum h1
  rw [F.count_singles,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at per
  have bound := F.charge sub
  refine ⟨A,sub,?_,zero⟩
  have a : A.card ≠ 0 := fun h => by have := F.bound0 sub h; omega
  have b : A.card ≠ 1 := fun h => by have := F.bound1 sub h; omega
  have c : A.card ≠ 2 := fun h => by have := F.bound2 sub h; omega
  have d : A.card ≠ 3 := fun h => by have := F.bound3 sub h; omega
  have e : A.card ≠ 4 := fun h => by have := F.bound4 sub h; omega
  have f : A.card ≠ 5 := fun h => by have := F.bound5 sub h; omega
  omega

end Frame
end ExactOne
