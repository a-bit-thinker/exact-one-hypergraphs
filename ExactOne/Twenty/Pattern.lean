module

public import ExactOne.Twenty.Covers

@[expose] public section

/-!
# Detecting the heavy columns from pair deficits
-/

open Finset
open scoped Classical

noncomputable section
namespace ExactOne

namespace Frame
variable {E V : Type} [DecidableEq E] (F : Frame E V)
variable {P T U : Finset E} {i j k : E} {x : V}

/-- Complete two known members to a three-element set. -/
theorem third (hp : P.card = 3) (hi : i ∈ P) (hj : j ∈ P) (ij : i ≠ j) :
    ∃ r ∈ P, i ≠ r ∧ j ≠ r ∧ P = {i,j,r} := by
  have a : (P \ {i,j}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset hi (singleton_subset_iff.mpr hj)),hp]
    simp [ij]
  obtain ⟨r,hr⟩ := card_eq_one.mp a
  have h : r ∈ P \ {i,j} := hr.symm ▸ mem_singleton_self _
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or,← ne_eq] at h
  refine ⟨r,h.1,h.2.1.symm,h.2.2.symm,?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset hi (insert_subset hj
    (singleton_subset_iff.mpr h.1)))
  simp [hp,ij,h.2.1.symm,h.2.2.symm]

/-- Pick one heavy and two light columns. The complement consists of
two further lights and one heavy. All the relevant bounds are tight. -/
theorem four_lights {h l : E} (p : F.Six P) (hh : h ∈ F.heavy P)
    (hi : i ∈ F.light P) (hj : j ∈ F.light P) (hk : k ∈ F.light P) (hl : l ∈ F.light P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ r ∈ F.heavy P, h ≠ r ∧ F.heavy P = {h,r} ∧
      F.miss {k,l} = 10 ∧ F.miss {l,r} = 11 ∧ F.ct P {h,i,j,k} = 0 := by
  have hi' := F.heavy_ne_light hh hi
  have hj' := F.heavy_ne_light hh hj
  have hk' := F.heavy_ne_light hh hk
  have hl' := F.heavy_ne_light hh hl
  have sub : ({h,i,j} : Finset E) ⊆ P := insert_subset (F.heavy_sub hh)
    (insert_subset (F.light_sub hi) (singleton_subset_iff.mpr (F.light_sub hj)))
  have sc : (P \ {h,i,j}).card = 3 := by
    rw [card_sdiff_of_subset sub,p.six]
    simp [hi',hj',ij]
  obtain ⟨r,hr,kr,lr,eq⟩ := third sc
    (mem_sdiff.mpr ⟨F.light_sub hk,by simp [hk'.symm,ik.symm,jk.symm]⟩)
    (mem_sdiff.mpr ⟨F.light_sub hl,by simp [hl'.symm,il.symm,jl.symm]⟩) kl
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or,← ne_eq] at hr
  have e := F.loss_triple p hi (F.heavy_sub hh) (F.light_sub hj) hi'.symm ij hj'
  rw [insert_comm i h,loss,eq] at e
  have b := F.triple_budget (p.sub (F.light_sub hk)) (p.sub (F.light_sub hl))
    (p.sub hr.1) kl kr lr e
  have x := F.eleven p hh hi hj hk ij ik jk
  have y := F.eleven p hh hi hj hl ij il jl
  rw [loss,show ({h,i,j,k} : Finset E) = {k,h,i,j} by
    ext; simp only [mem_insert,mem_singleton]; grind only,sdiff_insert,eq] at x
  rw [loss,show ({h,i,j,l} : Finset E) = {l,h,i,j} by
    ext; simp only [mem_insert,mem_singleton]; grind only,sdiff_insert,eq] at y
  rw [show ({k,h,i,j} : Finset E) = {h,i,j,k} by
    ext; simp only [mem_insert,mem_singleton]; grind only] at x
  simp [kl,kr] at x
  simp [lr,kl,erase_insert_of_ne] at y
  have a := F.bound2 (insert_subset (p.sub (F.light_sub hk))
    (singleton_subset_iff.mpr (p.sub (F.light_sub hl)))) (by simp [kl])
  have rheavy : r ∈ F.heavy P := by
    rcases F.kind hr.1 with hrl | hrh
    · have z := F.eleven p hh hi hj hrl ij hr.2.2.1.symm hr.2.2.2.symm
      rw [loss,show ({h,i,j,r} : Finset E) = {r,h,i,j} by
        ext; simp only [mem_insert,mem_singleton]; grind only,sdiff_insert,eq] at z
      simp [kr,lr,erase_insert_of_ne] at z
      omega
    · exact hrh
  have hne := hr.2.1.symm
  refine ⟨r,rheavy,hne,?_,by omega,by omega,by omega⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr rheavy))
  rw [heavy,card_sdiff_of_subset F.light_sub,p.six]
  have := F.enough_light p
  simp [hne]
  omega

theorem light_pair_miss (p : F.Six P) (hb : (F.heavy P).Nonempty)
    (hi : i ∈ F.light P) (hj : j ∈ F.light P) (ij : i ≠ j) :
    F.miss {i,j} = 10 := by
  obtain ⟨h,hh⟩ := hb
  obtain ⟨k,hk,l,hl,ik,jk,il,jl,kl⟩ := two_others_aux _ (F.enough_light p) hi hj ij
  obtain ⟨_,_,_,_,e,_⟩ :=
    F.four_lights p hh hk hl hi hj kl ik.symm il.symm jk.symm jl.symm ij
  exact e

theorem mixed_miss (p : F.Six P) (hi : i ∈ F.light P) (hj : j ∈ F.heavy P) :
    F.miss {i,j} = 11 := by
  obtain ⟨a,ha,ai⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) (F.enough_light p) :
    1 < (F.light P).card) i
  obtain ⟨k,hk,l,hl,ak,ik,al,il,kl⟩ := two_others_aux _ (F.enough_light p) ha hi ai
  obtain ⟨h,hh,jh,_,_⟩ := F.four_lights p hj hk hl ha hi kl ak.symm al.symm ik.symm il.symm ai
  obtain ⟨r,_,_,eq,_,m,_⟩ := F.four_lights p hh hk hl ha hi kl ak.symm al.symm ik.symm il.symm ai
  rw [eq,mem_insert,mem_singleton] at hj
  rcases hj with bad|rfl
  · exact (jh bad).elim
  · exact m

theorem no_four {h : E} (p : F.Six P) (hh : h ∈ F.heavy P)
    (hi : i ∈ F.light P) (hj : j ∈ F.light P) (hk : k ∈ F.light P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : F.ct P {h,i,j,k} = 0 := by
  have exist : (F.light P \ {i,j,k}).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (insert_subset hi (insert_subset hj
      (singleton_subset_iff.mpr hk)))]
    have := F.enough_light p
    simp [ij,ik,jk]
    omega
  obtain ⟨l,hl⟩ := exist
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or,← ne_eq] at hl
  obtain ⟨_,_,_,_,_,_,hz⟩ := F.four_lights p hh hi hj hk hl.1 ij ik jk
    hl.2.1.symm hl.2.2.1.symm hl.2.2.2.symm
  exact hz

end Frame
end ExactOne
