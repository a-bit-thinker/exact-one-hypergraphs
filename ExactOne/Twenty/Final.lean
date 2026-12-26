module

public import ExactOne.Twenty.Crowd

@[expose] public section

/-!
# Excluding the remaining pattern and proving the bound of sixty-five
-/

open Finset
open scoped Classical

noncomputable section
namespace ExactOne

namespace Frame
variable {E V : Type} [DecidableEq E] (F : Frame E V)
variable {P T U : Finset E} {i j k : E} {x : V}

variable {h d : E}

/-- Every private row has another column in the full frame. -/
theorem partner (p : F.Six P) (hi : i ∈ P) : ∃ d ∈ F.X \ P, F.Hit P d i := by
  obtain ⟨x,hx,tx⟩ := F.positive.mp (F.private_lb p hi)
  have u : x ∈ F.singles P := mem_filter.mpr ⟨hx,by rw [tx,card_singleton]⟩
  have z := F.charge (Subset.rfl : F.X ⊆ F.X)
  rw [F.labels] at z
  have emp : F.singles F.X = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨d,hd,rx⟩ := F.extra_column p.sub u (by rw [emp]; simp)
  exact ⟨d,hd,x,hx,tx,rx⟩

theorem preserve (p : F.Six P) (hd : F.Outside P d) (hi : i ∈ F.light P)
    (hit : F.Hit P d i) :
    (∀ ⦃h⦄, h ∈ F.heavy P → h ∈ F.heavy (swap P i d)) ∧
    (∀ ⦃k⦄, k ∈ F.light P → i ≠ k → k ∈ F.light (swap P i d)) := by
  have q := F.exchange p hd hi hit
  obtain ⟨j,hj,hj'⟩ := F.shared_exists p hd q
  exact ⟨fun _ hh => F.shared_heavy p q (F.heavy_exists q) hj hj' hh
    (keep d (F.heavy_sub hh) (F.heavy_ne_light hh hi).symm),
    fun _ hk ik => F.shared_light p q (F.heavy_exists p) hj hj' hk (keep d (F.light_sub hk) ik)⟩

theorem avoids_heavy (p : F.Six P) (hd : F.Outside P d) (hi : i ∈ F.light P)
    (hit : F.Hit P d i) (hh : h ∈ F.heavy P) : ¬ F.Hit P d h := by
  rintro ⟨x,hx,tx,rx⟩
  have q := F.exchange p hd hi hit
  have nh := (F.preserve p hd hi hit).1 hh
  apply F.absent (F.mixed_pair q nh (F.exchanged_light p hd hi hit)) hx
  have ih := (F.heavy_ne_light hh hi).symm
  rw [F.swap_tr,ite_eq_left rx,tx,erase_eq_of_notMem (by simp [ih]),pair_comm]

theorem one_light (p : F.Six P) (hd : F.Outside P d) (hi : i ∈ F.light P)
    (hit : F.Hit P d i) (hj : j ∈ F.light P) (hit' : F.Hit P d j) : i = j := by
  by_contra ij
  change i ≠ j at ij
  obtain ⟨h,hh⟩ := F.heavy_exists p
  obtain ⟨k,hk,ki,kj⟩ := F.third_light p i j
  obtain ⟨x,hx,tx⟩ := F.positive.mp
    (show 0 < F.ct P {h,i,k} by rw [F.one_three p hh hi hk ki.symm]; decide)
  have u := F.exchange p hd hi hit
  have v := F.exchange p hd hj hit'
  obtain ⟨a,b⟩ := F.preserve p hd hi hit
  obtain ⟨c,e⟩ := F.preserve p hd hj hit'
  have rx : F.R d x := by
    by_contra no
    apply F.absent (F.mixed_pair u (a hh) (b hk ki.symm)) hx
    rw [F.swap_tr,ite_eq_right no,tx,erase_insert_of_ne (F.heavy_ne_light hh hi),
      erase_insert (by simp [ki.symm])]
  have di := F.different hd (F.light_sub hi)
  have dk := F.different hd (F.light_sub hk)
  have jh := (F.heavy_ne_light hh hj).symm
  apply F.absent (F.no_four v (c hh) (F.exchanged_light p hd hj hit')
    (e hi ij.symm) (e hk kj.symm) di dk ki.symm) hx
  rw [F.swap_tr,ite_eq_left rx,tx,erase_eq_of_notMem (by simp [jh,ij.symm,kj.symm]),
    insert_comm d h]

/- A heavy column requires one of the four outsiders, but at least
four light columns require distinct other outsiders. -/
include F in
theorem impossible : False := by
  obtain ⟨P,sub,six,zero⟩ := F.cover6
  have p : F.Six P := ⟨sub,six,zero⟩
  obtain ⟨h,hh⟩ := F.heavy_exists p
  obtain ⟨d,hd,hith⟩ := F.partner p (F.heavy_sub hh)
  let W := (F.X \ P).erase d
  have pick (i : E) : ∃ b, i ∈ F.light P → b ∈ W ∧ F.Hit P b i := by
    by_cases hi : i ∈ F.light P
    · obtain ⟨b,hb,hit⟩ := F.partner p (F.light_sub hi)
      have ne : b ≠ d := by
        intro e
        exact F.avoids_heavy p (mem_sdiff.mp hb) hi hit hh (e.symm ▸ hith)
      exact ⟨b,fun _ => ⟨mem_erase.mpr ⟨ne,hb⟩,hit⟩⟩
    · exact ⟨d,fun h => (hi h).elim⟩
  let f (i : E) := Classical.choose (pick i)
  have hf (i : E) (hi : i ∈ F.light P) : f i ∈ W ∧ F.Hit P (f i) i :=
    Classical.choose_spec (pick i) hi
  have inj : Set.InjOn f ↑(F.light P) := by
    intro i hi j hj eq
    exact F.one_light p (mem_sdiff.mp (mem_of_mem_erase (hf i hi).1)) hi
      (hf i hi).2 hj (eq.symm ▸ (hf j hj).2)
  have le := card_le_card_of_injOn f (show Set.MapsTo f ↑(F.light P) ↑W from
    fun i hi => (hf i hi).1) inj
  unfold W at le
  rw [card_erase_of_mem hd,card_sdiff_of_subset sub,F.labels,six] at le
  have := F.enough_light p
  omega

end Frame

/-- Sharp upper bound for every finite exact-one incidence system at twenty. -/
theorem upper_twenty {E V : Type} (R : E → V → Prop) {A : Finset E} {B : Finset V}
    (hc : Covers R A B)
    (hb : ∀ S ⊆ A, ∀ D ⊆ B, (∀ x ∈ D, Once R S x) → D.card ≤ 20) :
    B.card ≤ 65 := by
  classical
  by_contra! large
  obtain ⟨P,_,C,_,hp,cv,cover,budget,_⟩ := tight_twenty R hc hb large
  let F : Frame E V := ⟨P,C,R,hp,cv,cover,budget⟩
  exact F.impossible

end ExactOne
