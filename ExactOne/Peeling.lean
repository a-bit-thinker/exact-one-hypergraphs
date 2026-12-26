module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Finset

/-!
# Removing private vertices of nested covers

Any finite incidence system with no isolated vertices in which each
selection of edges covers at most n vertices exactly once has at most
sum_{1 ≤ k ≤ n} floor(n/k) vertices. Each round keeps an inclusion-minimal
subcover and removes one witness for each edge that remains.
-/
namespace ExactOne

variable {E V : Type} (R : E → V → Prop)

/-- Every listed vertex belongs to some listed edge. -/
def Covers (A : Finset E) (B : Finset V) : Prop :=
  ∀ x ∈ B, ∃ i ∈ A, R i x

/-- The vertex x belongs to exactly one of the selected edges in S. -/
def Once (S : Finset E) (x : V) : Prop :=
  ∃ i ∈ S, R i x ∧ ∀ j ∈ S, R j x → j = i

/-- After k rounds each selected edge has k distinct former witnesses. -/
def Budget (A : Finset E) (B : Finset V) (n k : ℕ) : Prop :=
  ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once R S x) → k * S.card + D.card ≤ n

/-- One round. There is a smaller vertex set, and the previously charged
edges still in use can be charged once more without losing any test. -/
theorem peel {A : Finset E} {B : Finset V} {n k : ℕ}
    (hv : B.Nonempty) (hc : Covers R A B) (hb : Budget R A B n k) :
    ∃ P : Finset E, ∃ C : Finset V,
      P ⊆ A ∧ C ⊆ B ∧ Covers R P C ∧ Budget R P C n (k+1) ∧
      P.card ≤ n/(k+1) ∧ C.card + P.card = B.card ∧ 0 < P.card := by
  classical
  let L := A.powerset.filter (fun S => Covers R S B)
  have ha : A ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hc⟩
  obtain ⟨P, hP, hmin⟩ := exists_min_image L Finset.card ⟨A, ha⟩
  obtain ⟨hs, hp⟩ := mem_filter.mp hP
  have sub := mem_powerset.mp hs
  obtain ⟨v, hV⟩ := hv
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
  obtain ⟨i,hi,_⟩ := hp v hV
  refine ⟨P,C,sub,sdiff_subset,fun x hx => hp x (mem_sdiff.mp hx).1,next,
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by rw [mul_comm]; exact bd), ?_,
    card_pos.mpr ⟨i,hi⟩⟩
  have hct := card_sdiff_add_card_eq_card img
  rwa [card_image_of_injOn inj] at hct

def remaining (n k r : ℕ) : ℕ := ∑ t ∈ range r, n / (k + t + 1)

theorem remaining_succ (n k r : ℕ) :
    remaining n k (r+1) = remaining n (k+1) r + n/(k+1) := by
  unfold remaining
  rw [sum_range_succ']
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [show k + (t+1) = k + 1 + t by omega]

theorem charge_bound {A : Finset E} {B : Finset V} {n k : ℕ}
    (r : ℕ) (hr : n ≤ k+r) (hc : Covers R A B) (hb : Budget R A B n k) :
    B.card ≤ remaining n k r := by
  induction r generalizing A B k with
  | zero =>
    by_cases h : B.Nonempty
    · obtain ⟨P,C,_,_,_,_,hp,_,hP⟩ := peel R h hc hb
      rw [Nat.div_eq_of_lt (by omega : n < k+1)] at hp
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ r ih =>
    by_cases h : B.Nonempty
    · obtain ⟨P,C,_,_,cc,bb,hp,he,_⟩ := peel R h hc hb
      have hc' := ih (by omega : n ≤ k+1+r) cc bb
      rw [remaining_succ]
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- No isolated vertices and no exact-one partition larger than n
imply the divisor summatory bound. No regularity is assumed. -/
theorem divisor_bound {A : Finset E} {B : Finset V} {n : ℕ}
    (hc : Covers R A B)
    (hb : ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once R S x) → D.card ≤ n) :
    B.card ≤ ∑ i ∈ range n, n / (i + 1) := by
  have h : Budget R A B n 0 := by simpa [Budget] using hb
  simpa [remaining] using charge_bound R n (by omega : n ≤ 0+n) hc h

theorem seven {A : Finset E} {B : Finset V}
    (hc : Covers R A B)
    (hb : ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once R S x) → D.card ≤ 7) :
    B.card ≤ 16 :=
  (charge_bound R 7 (by decide : 7 ≤ 0+7) hc (by simpa [Budget] using hb)).trans
    (by decide : remaining 7 0 7 ≤ 16)

theorem twenty {A : Finset E} {B : Finset V}
    (hc : Covers R A B)
    (hb : ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once R S x) → D.card ≤ 20) :
    B.card ≤ 66 :=
  (charge_bound R 20 (by decide : 20 ≤ 0+20) hc (by simpa [Budget] using hb)).trans
    (by decide : remaining 20 0 20 ≤ 66)

/-- A 66-vertex witness forces a tight system of 36 residual vertices
on just ten edge indices. Each index consumes two units of budget. -/
theorem tight_twenty {A : Finset E} {B : Finset V}
    (hc : Covers R A B)
    (hb : ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once R S x) → D.card ≤ 20)
    (large : 66 ≤ B.card) :
    ∃ P ⊆ A, ∃ C ⊆ B, P.card = 10 ∧ C.card = 36 ∧
      Covers R P C ∧ Budget R P C 20 2 ∧ ∀ v ∈ C, ¬ Once R P v := by
  have h0 : Budget R A B 20 0 := by simpa [Budget] using hb
  have ne : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨U,W,hu,hw,c1,b1,h1,l1,_⟩ := peel R ne hc h0
  have u : U.card ≤ 20 := h1
  have neW : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨P,C,hp,hs,c2,b2,h2,l2,_⟩ := peel R neW c1 b1
  have p : P.card ≤ 10 := h2
  have c : C.card ≤ 36 :=
    (charge_bound R 18 (by decide : 20 ≤ 2+18) c2 b2).trans
      (by decide : remaining 20 2 18 ≤ 36)
  have eq : P.card = 10 := by omega
  refine ⟨P,Subset.trans hp hu,C,Subset.trans hs hw,eq,by omega,c2,b2,?_⟩
  intro v hv ht
  have budget := b2 P Subset.rfl {v} (singleton_subset_iff.mpr hv) (by simpa using ht)
  rw [eq, card_singleton] at budget
  omega

/-- Masks of the vertices of one concrete example, in base ten.
A bit at i means that the vertex belongs to edge i. -/
def masks : List ℕ := [1,2,4,8,16,28,32,42,51,64,66,95,104,117,127,127]

def atSeven (i x : ℕ) : Prop := (masks[x]?.getD 0).testBit i = true

instance (i x : ℕ) : Decidable (atSeven i x) := by unfold atSeven; infer_instance

theorem covers_seven : Covers atSeven (range 7) (range 16) := by
  unfold Covers
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem check_seven :
    ∀ S ∈ (range 7).powerset,
      ((range 16).filter fun x => (S.filter fun i => atSeven i x).card = 1).card ≤ 7 := by
  decide

theorem lower_seven :
    Covers atSeven (range 7) (range 16) ∧
    ∀ S ⊆ range 7, ∀ D ⊆ range 16, (∀ x ∈ D, Once atSeven S x) → D.card ≤ 7 := by
  refine ⟨covers_seven, ?_⟩
  intro S hS D hD h
  apply le_trans _ (check_seven S (mem_powerset.mpr hS))
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,hr,hu⟩ := h x hx
  refine mem_filter.mpr ⟨hD hx, card_eq_one.mpr ⟨i, ?_⟩⟩
  ext j
  simp only [mem_filter, mem_singleton]
  exact ⟨fun hj => hu j hj.1 hj.2, fun he => he.symm ▸ ⟨hi, hr⟩⟩

end ExactOne
