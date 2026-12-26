module

public import ExactOne.Twenty.Change

@[expose] public section

/-!
# An outside column meeting two private rows in the ordinary pattern
-/

open Finset
open scoped Classical

noncomputable section
namespace ExactOne

namespace Frame
variable {E V : Type} [DecidableEq E] (F : Frame E V)
variable {P T U : Finset E} {i j k : E} {x : V}

variable {d : E}

theorem from_swap (hk : k ∈ swap P i d) (kd : k ≠ d) : k ∈ P ∧ k ≠ i := by
  obtain ⟨ne,m⟩ := mem_erase.mp ((mem_insert.mp hk).resolve_left kd)
  exact ⟨m,ne⟩

theorem pair_row (p : F.Six P) (pa : F.Ordinary P) (hi : i ∈ P)
    (hj : j ∈ P) (ij : i ≠ j) : ∃ x ∈ F.B, F.tr P x = {i,j} :=
  F.positive.mp (by rw [F.ordinary_pair p (pa hi) (pa hj) ij]; decide)

/-- If a second exchange is possible, the first exchange keeps all columns
ordinary. For a putative heavy h, two old pair rows force both a new pair
and a new triple. The common column d transports light status. -/
theorem exchange_ordinary (p : F.Six P) (pa : F.Ordinary P) (hd : F.Outside P d)
    (hi : i ∈ P) (hj : j ∈ P) (ij : i ≠ j) (hit : F.Hit P d i) (hit' : F.Hit P d j) :
    F.Ordinary (swap P i d) := by
  have u := F.exchange p hd (pa hi) hit
  have v := F.exchange p hd (pa hj) hit'
  have du := F.exchanged_light p hd (pa hi) hit
  have dv := F.exchanged_light p hd (pa hj) hit'
  have ju := F.retained_light p hd (pa hi) hit (pa hj) hit' ij
  intro h hm
  rcases F.kind hm with yes|hh
  · exact yes
  have hd' := F.heavy_ne_light hh du
  have hj' := F.heavy_ne_light hh ju
  obtain ⟨hp,hi'⟩ := from_swap hm hd'
  obtain ⟨x,hx,tx⟩ := F.pair_row p pa hj hp hj'.symm
  have rx := F.forced_hit p hd (pa hi) hit ju hh hx tx ij hi'.symm
  have hv : h ∈ F.light (swap P j d) := by
    rcases F.kind (keep d hp hj'.symm) with yes|no
    · exact yes
    · exfalso
      apply F.absent (F.mixed_pair v no dv) hx
      rw [F.swap_tr,ite_eq_left rx,tx,erase_insert (by simp [hj'.symm]),pair_comm]
  obtain ⟨k,ku,kd,kj⟩ := F.third_light u d j
  have hk := F.heavy_ne_light hh ku
  obtain ⟨kp,ki⟩ := from_swap (F.light_sub ku) kd
  have kv := F.shared_light u v ⟨h,hh⟩ du dv ku (keep d kp kj.symm)
  obtain ⟨y,hy,ty⟩ := F.pair_row p pa kp hp hk.symm
  have ry := F.forced_hit p hd (pa hi) hit ku hh hy ty ki.symm hi'.symm
  exfalso
  apply F.absent (F.no_three v dv kv hv kd.symm hd'.symm hk.symm) hy
  rw [F.swap_tr,ite_eq_left ry,ty,erase_eq_of_notMem (by simp [kj.symm,hj'.symm])]

/-- Two private rows use the same outside column. -/
def Double (P : Finset E) (d : E) :=
  ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ F.Hit P d i ∧ F.Hit P d j

theorem another (m : F.Double P d) (k : E) : ∃ j ∈ P, j ≠ k ∧ F.Hit P d j := by
  obtain ⟨i,hi,j,hj,ij,hit,hit'⟩ := m
  by_cases e : i = k
  · exact ⟨j,hj,e ▸ ij.symm,hit'⟩
  · exact ⟨i,hi,e,hit⟩

theorem keeps_type (p : F.Six P) (pa : F.Ordinary P) (hd : F.Outside P d)
    (m : F.Double P d) (hi : i ∈ P) (hit : F.Hit P d i) :
    F.Ordinary (swap P i d) := by
  obtain ⟨j,hj,ji,h⟩ := F.another m i
  exact F.exchange_ordinary p pa hd hi hj ji.symm hit h

theorem no_mark_except (p : F.Six P) (pa : F.Ordinary P) (hd : F.Outside P d)
    (m : F.Double P d) (hi : i ∈ P) (hit : F.Hit P d i)
    (hj : j ∈ P) (hk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hx : x ∈ F.B) (tx : F.tr P x = {j,k}) : ¬ F.R d x := by
  intro rx
  have q := F.exchange p hd (pa hi) hit
  have qa := F.keeps_type p pa hd m hi hit
  apply F.absent (F.no_three q (qa (first_mem _ _ _)) (qa (keep d hj ij))
    (qa (keep d hk ik)) (F.different hd hj) (F.different hd hk) jk) hx
  rw [F.swap_tr,ite_eq_left rx,tx,erase_eq_of_notMem (by simp [ij,ik])]

theorem all_hit (p : F.Six P) (pa : F.Ordinary P) (hd : F.Outside P d)
    (m : F.Double P d) (hk : k ∈ P) : F.Hit P d k := by
  by_contra no
  obtain ⟨i,hi,j,hj,ij,hit,hit'⟩ := m
  have mm : F.Double P d := ⟨i,hi,j,hj,ij,hit,hit'⟩
  have ik : i ≠ k := fun e => no (e ▸ hit)
  have jk : j ≠ k := fun e => no (e ▸ hit')
  obtain ⟨x,hx,tx⟩ := F.pair_row p pa hi hk ik
  have rx := F.no_mark_except p pa hd mm hj hit' hi hk ij.symm jk ik hx tx
  obtain ⟨y,hy,ty⟩ := F.light_row (pa hk)
  have ry : ¬ F.R d y := fun h => no ⟨y,hy,ty,h⟩
  have lk := F.keeps_type p pa hd mm hi hit (keep d hk ik)
  have e := F.unique (F.mem_light.mp lk).2 hx hy
    (by rw [F.swap_tr,ite_eq_right rx,tx,erase_insert (by simp [ik])])
    (by rw [F.swap_tr,ite_eq_right ry,ty,erase_eq_of_notMem (by simp [ik])])
  have bad : i ∈ F.tr P x := tx.symm ▸ mem_insert_self _ _
  simp [e,ty,ik] at bad

theorem no_pair_hit (p : F.Six P) (pa : F.Ordinary P) (hd : F.Outside P d)
    (m : F.Double P d) (hj : j ∈ P) (hk : k ∈ P) (jk : j ≠ k)
    (hx : x ∈ F.B) (tx : F.tr P x = {j,k}) : ¬ F.R d x := by
  obtain ⟨i,li,ij,ik⟩ := F.third_light p j k
  have hi := F.light_sub li
  exact F.no_mark_except p pa hd m hi (F.all_hit p pa hd m hi) hj hk ij ik jk hx tx

theorem hits_specific (hi : i ∈ F.light P) (h : F.Hit P d i)
    (hx : x ∈ F.B) (tx : F.tr P x = {i}) : F.R d x := by
  obtain ⟨y,hy,ty,ry⟩ := h
  exact F.unique (F.mem_light.mp hi).2 hy hx ty tx ▸ ry

end Frame
end ExactOne
