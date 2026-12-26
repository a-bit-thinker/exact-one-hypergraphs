module

public import ExactOne.Twenty.Frame

@[expose] public section

/-!
# The motions of the deletion count on a six-column cover
-/

open Finset
open scoped Classical

noncomputable section
namespace ExactOne

namespace Frame
variable {E V : Type} [DecidableEq E] (F : Frame E V)
variable {P T U : Finset E} {i j k : E} {x : V}

structure Six (P : Finset E) : Prop where
  sub : P ⊆ F.X
  six : P.card = 6
  zero : F.miss P = 0

def light (P : Finset E) := P.filter (fun i => F.ct P {i} = 1)
def heavy (P : Finset E) := P \ F.light P
def loss (P T : Finset E) := F.miss (P \ T)

@[simp] theorem mem_light : i ∈ F.light P ↔ i ∈ P ∧ F.ct P {i} = 1 := mem_filter
@[simp] theorem mem_heavy : i ∈ F.heavy P ↔ i ∈ P ∧ i ∉ F.light P := mem_sdiff
theorem light_sub : F.light P ⊆ P := filter_subset _ _
theorem heavy_sub : F.heavy P ⊆ P := sdiff_subset

theorem kind (h : i ∈ P) : i ∈ F.light P ∨ i ∈ F.heavy P :=
  or_iff_not_imp_left.mpr (fun hi => F.mem_heavy.mpr ⟨h,hi⟩)

theorem heavy_ne_light (hi : i ∈ F.heavy P) (hj : j ∈ F.light P) : i ≠ j :=
  fun he => (F.mem_heavy.mp hi).2 (he.symm ▸ hj)

theorem private_lb (p : F.Six P) (hi : i ∈ P) : 1 ≤ F.ct P {i} := by
  have a := F.bound5 (Subset.trans (erase_subset i P) p.sub)
    (by rw [card_erase_of_mem hi,p.six])
  rwa [F.erase_miss,p.zero,Nat.zero_add] at a

theorem enough_light (p : F.Six P) : 4 ≤ (F.light P).card := by
  have tot := F.charge p.sub
  have lb : ∑ _i ∈ P, 2 ≤ ∑ i ∈ P, (F.ct P {i} + if F.ct P {i} = 1 then 1 else 0) := by
    apply sum_le_sum
    intro i hi
    have a := F.private_lb p hi
    split <;> omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, F.count_singles,
    sum_boole, Nat.cast_id] at lb
  unfold light
  have := p.six
  omega

theorem loss_pair (p : F.Six P) (hi : i ∈ F.light P) (hj : j ∈ P)
    (ij : i ≠ j) : F.loss P {i,j} = 3 := by
  obtain ⟨hi,ho⟩ := F.mem_light.mp hi
  rw [loss,pair_comm,sdiff_insert,sdiff_singleton_eq_erase]
  exact F.tight5 (Subset.trans (erase_subset i P) p.sub)
    (by rw [card_erase_of_mem hi,p.six]) (by rw [F.erase_miss,p.zero,ho])
    (mem_erase.mpr ⟨ij.symm,hj⟩)

theorem loss_triple (p : F.Six P) (hi : i ∈ F.light P) (hj : j ∈ P) (hk : k ∈ P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : F.loss P {i,j,k} = 6 := by
  rw [loss,pair_comm j k,insert_comm i k,sdiff_insert]
  refine F.tight4 (Subset.trans sdiff_subset p.sub) ?_ (F.loss_pair p hi hj ij) ?_
  · rw [card_sdiff_of_subset (insert_subset (F.light_sub hi) (singleton_subset_iff.mpr hj)),p.six]
    simp [ij]
  · exact mem_sdiff.mpr ⟨hk,by simp [ik.symm,jk.symm]⟩

theorem count2 (p : F.Six P) (ij : i ≠ j) :
    F.loss P {i,j} = F.ct P {i} + F.ct P {j} + F.ct P {i,j} := by
  rw [loss, sdiff_insert, sdiff_singleton_eq_erase, erase_miss, erase_miss, p.zero,
    F.drop (by simp [ij.symm] : j ∉ ({i} : Finset E)),pair_comm j i]
  omega

theorem ordinary_pair (p : F.Six P) (hi : i ∈ F.light P) (hj : j ∈ F.light P)
    (ij : i ≠ j) : F.ct P {i,j} = 1 := by
  have h := F.loss_pair p hi (F.light_sub hj) ij
  rw [F.count2 p ij,(F.mem_light.mp hi).2,(F.mem_light.mp hj).2] at h
  omega

theorem special_ct (p : F.Six P) (hi : i ∈ F.heavy P) : F.ct P {i} = 2 := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (F.light P).card from
    lt_of_lt_of_le (by decide) (F.enough_light p))
  have ij := F.heavy_ne_light hi hj
  have h := F.loss_pair p hj (F.heavy_sub hi) ij.symm
  rw [F.count2 p ij.symm,(F.mem_light.mp hj).2] at h
  have nz := F.private_lb p (F.heavy_sub hi)
  have ne : F.ct P {i} ≠ 1 :=
    fun he => (F.mem_heavy.mp hi).2 (F.mem_light.mpr ⟨F.heavy_sub hi, he⟩)
  omega

theorem mixed_pair (p : F.Six P) (hi : i ∈ F.heavy P) (hj : j ∈ F.light P) :
    F.ct P {i,j} = 0 := by
  have ij := F.heavy_ne_light hi hj
  have h := F.loss_pair p hj (F.heavy_sub hi) ij.symm
  rw [F.count2 p ij.symm,(F.mem_light.mp hj).2,F.special_ct p hi,pair_comm j i] at h
  omega

theorem count3 (p : F.Six P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    F.loss P {i,j,k} = F.ct P {i} + F.ct P {j} + F.ct P {k} +
      F.ct P {i,j} + F.ct P {i,k} + F.ct P {j,k} + F.ct P {i,j,k} := by
  have z : F.ct P ∅ = 0 := p.zero
  have one (a : E) : ({a} : Finset E) = insert a ∅ := rfl
  simp (disch := simp [ij,ik,jk,ij.symm,ik.symm,jk.symm]) only [loss,miss,sdiff_insert,
    sdiff_empty,F.drop,z,one,insert_comm]
  omega

theorem count4 {l : E} (p : F.Six P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    F.loss P {i,j,k,l} = F.ct P {i} + F.ct P {j} + F.ct P {k} + F.ct P {l} +
      F.ct P {i,j} + F.ct P {i,k} + F.ct P {i,l} +
      F.ct P {j,k} + F.ct P {j,l} + F.ct P {k,l} +
      F.ct P {i,j,k} + F.ct P {i,j,l} + F.ct P {i,k,l} + F.ct P {j,k,l} +
      F.ct P {i,j,k,l} := by
  have z : F.ct P ∅ = 0 := p.zero
  have one (a : E) : ({a} : Finset E) = insert a ∅ := rfl
  simp (disch := simp [ij,ik,jk,il,jl,kl,ij.symm,ik.symm,jk.symm,il.symm,jl.symm,kl.symm]) only [loss,miss,
    sdiff_insert,sdiff_empty,F.drop,z,one,insert_comm]
  omega

theorem no_three (p : F.Six P) (hi : i ∈ F.light P) (hj : j ∈ F.light P)
    (hk : k ∈ F.light P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    F.ct P {i,j,k} = 0 := by
  have a := F.loss_triple p hi (F.light_sub hj) (F.light_sub hk) ij ik jk
  rw [F.count3 p ij ik jk,(F.mem_light.mp hi).2,(F.mem_light.mp hj).2,
    (F.mem_light.mp hk).2,F.ordinary_pair p hi hj ij,F.ordinary_pair p hi hk ik,
    F.ordinary_pair p hj hk jk] at a
  omega

theorem one_three (p : F.Six P) (hi : i ∈ F.heavy P) (hj : j ∈ F.light P)
    (hk : k ∈ F.light P) (jk : j ≠ k) : F.ct P {i,j,k} = 1 := by
  have ij := F.heavy_ne_light hi hj
  have ik := F.heavy_ne_light hi hk
  have a := F.loss_triple p hj (F.heavy_sub hi) (F.light_sub hk) ij.symm jk ik
  rw [insert_comm j i,F.count3 p ij ik jk,F.special_ct p hi,(F.mem_light.mp hj).2,
    (F.mem_light.mp hk).2,F.mixed_pair p hi hj,F.mixed_pair p hi hk,
    F.ordinary_pair p hj hk jk] at a
  omega

/-- A four-set with one heavy column already contains eleven rows of smaller size. -/
theorem eleven {h : E} (p : F.Six P) (hh : h ∈ F.heavy P) (hi : i ∈ F.light P)
    (hj : j ∈ F.light P) (hk : k ∈ F.light P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    F.loss P {h,i,j,k} = 11 + F.ct P {h,i,j,k} := by
  rw [F.count4 p (F.heavy_ne_light hh hi) (F.heavy_ne_light hh hj) ij
    (F.heavy_ne_light hh hk) ik jk,F.special_ct p hh,(F.mem_light.mp hi).2,
    (F.mem_light.mp hj).2,(F.mem_light.mp hk).2,F.mixed_pair p hh hi,
    F.mixed_pair p hh hj,F.mixed_pair p hh hk,F.ordinary_pair p hi hj ij,
    F.ordinary_pair p hi hk ik,F.ordinary_pair p hj hk jk,
    F.one_three p hh hi hj ij,F.one_three p hh hi hk ik,F.one_three p hh hj hk jk,
    F.no_three p hi hj hk ij ik jk]

theorem triple_budget (hi : i ∈ F.X) (hj : j ∈ F.X) (hk : k ∈ F.X)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (he : F.miss {i,j,k} = 6) :
    F.miss {j,k} + (F.miss {i,k} + F.miss {i,j}) ≤ 32 := by
  have a := F.mean (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
  rw [he] at a
  simp [ij,ik,jk,erase_insert_of_ne] at a
  omega

omit [DecidableEq E] in
theorem two_others_aux (S : Finset E) (hs : 4 ≤ S.card) (hi : i ∈ S) (hj : j ∈ S)
    (ij : i ≠ j) :
    ∃ k ∈ S, ∃ l ∈ S, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l := by
  classical
  have big : 1 < (S \ {i,j}).card := by
    rw [card_sdiff_of_subset (insert_subset hi (singleton_subset_iff.mpr hj))]
    simp [ij]; omega
  obtain ⟨k,hk⟩ := card_pos.mp (lt_trans (by decide) big)
  obtain ⟨l,hl,ne⟩ := exists_mem_ne big k
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or,← ne_eq] at hk hl
  exact ⟨k,hk.1,l,hl.1,hk.2.1.symm,hk.2.2.symm,hl.2.1.symm,hl.2.2.symm,ne.symm⟩

end Frame
end ExactOne
