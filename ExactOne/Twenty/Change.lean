module

public import ExactOne.Twenty.Pattern

@[expose] public section

/-!
# Exchanging one column with an outside column
-/

open Finset
open scoped Classical

noncomputable section
namespace ExactOne

namespace Frame
variable {E V : Type} [DecidableEq E] (F : Frame E V)
variable {P T U : Finset E} {i j k : E} {x : V}

variable {d : E}

def swap (P : Finset E) (i d : E) : Finset E := insert d (P.erase i)

def Hit (P : Finset E) (d i : E) : Prop :=
  ∃ x ∈ F.B, F.tr P x = {i} ∧ F.R d x

def Outside (P : Finset E) (d : E) : Prop := d ∈ F.X ∧ d ∉ P

def Ordinary (P : Finset E) : Prop := ∀ ⦃j⦄, j ∈ P → j ∈ F.light P

theorem ordinary_or_heavy (P : Finset E) : F.Ordinary P ∨ (F.heavy P).Nonempty := by
  apply or_iff_not_imp_right.mpr
  intro hh i hi
  exact (F.kind hi).resolve_right (fun h => hh ⟨i,h⟩)

omit [DecidableEq E] in
theorem different (hd : F.Outside P d) (hi : i ∈ P) : d ≠ i :=
  fun e => hd.2 (e.symm ▸ hi)

theorem first_mem (P : Finset E) (i d : E) : d ∈ swap P i d := mem_insert_self _ _

theorem keep (d : E) (hj : j ∈ P) (ij : i ≠ j) : j ∈ swap P i d :=
  mem_insert_of_mem (mem_erase.mpr ⟨ij.symm,hj⟩)

theorem swap_tr (P : Finset E) (i d : E) (x : V) :
    F.tr (swap P i d) x =
     if F.R d x then insert d ((F.tr P x).erase i) else (F.tr P x).erase i := by
  rw [swap,tr_insert,tr_erase]

theorem exchange (p : F.Six P) (hd : F.Outside P d) (hi : i ∈ F.light P)
    (h : F.Hit P d i) : F.Six (swap P i d) := by
  have mi := F.light_sub hi
  refine ⟨insert_subset hd.1 (Subset.trans (erase_subset i P) p.sub),?_,F.miss_zero.mpr ?_⟩
  · rw [swap,card_insert_of_notMem (show d ∉ P.erase i from
      fun a => hd.2 (mem_of_mem_erase a)),card_erase_of_mem mi,p.six]
  intro x hx
  by_cases h0 : F.tr (P.erase i) x = ∅
  · obtain ⟨y,hy,ty,ry⟩ := h
    have hy' : F.tr (P.erase i) y = ∅ := by simp [ty]
    have sz : F.ct (P.erase i) ∅ = 1 := by
      change F.miss _ = _
      rw [F.erase_miss,p.zero,(F.mem_light.mp hi).2]
    have e := F.unique sz hx hy h0 hy'
    exact ⟨d,first_mem _ _ _,e.symm ▸ ry⟩
  · obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr h0
    exact ⟨j,mem_insert_of_mem (F.mem_tr.mp hj).1,(F.mem_tr.mp hj).2⟩

theorem exchanged_light (p : F.Six P) (hd : F.Outside P d) (hi : i ∈ F.light P)
    (h : F.Hit P d i) : d ∈ F.light (swap P i d) := by
  have a := F.erase_miss (swap P i d) d
  rw [(F.exchange p hd hi h).zero,Nat.zero_add,show (swap P i d).erase d = P.erase i from
    erase_insert (fun u => hd.2 (mem_of_mem_erase u)),F.erase_miss,p.zero,
    (F.mem_light.mp hi).2] at a
  exact F.mem_light.mpr ⟨first_mem _ _ _,a.symm⟩

theorem retained_light (p : F.Six P) (hd : F.Outside P d) (hi : i ∈ F.light P)
    (h : F.Hit P d i) (hj : j ∈ F.light P) (h' : F.Hit P d j) (ij : i ≠ j) :
    j ∈ F.light (swap P i d) := by
  have q := F.exchange p hd hi h
  obtain ⟨x,hx,tx,rx⟩ := h'
  have hc : 0 < F.ct (swap P i d) {d,j} := by
    apply F.positive.mpr
    exact ⟨x,hx,by rw [F.swap_tr,ite_eq_left rx,tx,erase_eq_of_notMem (by simp [ij])]⟩
  have m := keep d (F.light_sub hj) ij
  rcases F.kind m with l|b
  · exact l
  · rw [pair_comm,F.mixed_pair q b (F.exchanged_light p hd hi h)] at hc
    omega

theorem shared_light {Q : Finset E} (p : F.Six P) (q : F.Six Q)
    (pB : (F.heavy P).Nonempty)
    (hi : i ∈ F.light P) (hi' : i ∈ F.light Q)
    (hj : j ∈ F.light P) (hj' : j ∈ Q) : j ∈ F.light Q := by
  rcases F.kind hj' with yes|no
  · exact yes
  · have m := F.mixed_miss q hi' no
    rw [F.light_pair_miss p pB hi hj (F.heavy_ne_light no hi').symm] at m
    contradiction

theorem shared_heavy {Q : Finset E} (p : F.Six P) (q : F.Six Q)
    (qB : (F.heavy Q).Nonempty)
    (hi : i ∈ F.light P) (hi' : i ∈ F.light Q)
    (hj : j ∈ F.heavy P) (hj' : j ∈ Q) : j ∈ F.heavy Q := by
  refine F.mem_heavy.mpr ⟨hj',fun h => ?_⟩
  exact (F.mem_heavy.mp hj).2
    (F.shared_light q p qB hi' hi h (F.heavy_sub hj))

theorem shared_exists (p : F.Six P) (hd : F.Outside P d)
    (q : F.Six (swap P i d)) :
    ∃ j ∈ F.light P, j ∈ F.light (swap P i d) := by
  by_contra! no
  have sub : F.light P ∪ F.light (swap P i d) ⊆ insert d P := by
    refine union_subset (Subset.trans F.light_sub (subset_insert _ _))
      (Subset.trans F.light_sub ?_)
    exact insert_subset (mem_insert_self _ _) (Subset.trans (erase_subset _ _)
      (subset_insert _ _))
  have dis : Disjoint (F.light P) (F.light (swap P i d)) := disjoint_left.mpr no
  have a := card_le_card sub
  rw [card_union_of_disjoint dis,card_insert_of_notMem hd.2,p.six] at a
  have := F.enough_light p
  have := F.enough_light q
  omega

theorem light_row (hi : i ∈ F.light P) :
    ∃ x ∈ F.B, F.tr P x = {i} :=
  F.positive.mp ((F.mem_light.mp hi).2.symm ▸ Nat.zero_lt_one)

theorem third_light (p : F.Six P) (i j : E) :
    ∃ k ∈ F.light P, k ≠ i ∧ k ≠ j := by
  have a : (F.light P \ {i,j}).Nonempty := by
    have h := F.enough_light p
    by_contra no
    have le := card_le_card (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp no))
    have b := card_insert_le i ({j} : Finset E)
    rw [card_singleton] at b
    omega
  obtain ⟨k,hk⟩ := a
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or,← ne_eq] at hk
  exact ⟨k,hk⟩

theorem forced_hit (p : F.Six P) (hd : F.Outside P d) (hi : i ∈ F.light P)
    (h : F.Hit P d i) (hj : j ∈ F.light (swap P i d))
    (hk : k ∈ F.heavy (swap P i d)) (hx : x ∈ F.B) (tx : F.tr P x = {j,k})
    (ij : i ≠ j) (ik : i ≠ k) : F.R d x := by
  by_contra n
  have a := F.absent (F.mixed_pair (F.exchange p hd hi h) hk hj) hx
  apply a
  rw [F.swap_tr,ite_eq_right n,tx,erase_eq_of_notMem (by simp [ij,ik]),pair_comm]

end Frame
end ExactOne
