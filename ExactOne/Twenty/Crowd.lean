module

public import ExactOne.Twenty.Marked

@[expose] public section

/-!
# Counting the outside columns needed to mark private rows
-/

open Finset
open scoped Classical

noncomputable section
namespace ExactOne

namespace Frame
variable {E V : Type} [DecidableEq E] (F : Frame E V)
variable {P T U : Finset E} {i j k : E} {x : V}

variable {d : E}

theorem singles_lb (p : F.Six P) : 6 ≤ (F.singles P).card := by
  have ub : ∑ _i ∈ P, 1 ≤ ∑ i ∈ P, F.ct P {i} := sum_le_sum (fun i hi => F.private_lb p hi)
  rwa [F.count_singles,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,p.six] at ub

theorem extra_column {Q : Finset E} (sub : P ⊆ Q)
    (hx : x ∈ F.singles P) (hz : x ∉ F.singles Q) :
    ∃ d ∈ Q \ P, F.R d x := by
  by_contra! no
  have eq : F.tr Q x = F.tr P x := by
    ext i
    rw [mem_tr,mem_tr]
    refine ⟨fun h => ⟨?_,h.2⟩, fun h => ⟨sub h.1,h.2⟩⟩
    by_contra hp
    exact no i (mem_sdiff.mpr ⟨h.1,hp⟩) h.2
  exact hz (by simpa only [singles,mem_filter,eq] using hx)

omit [DecidableEq E] in
theorem singleton_column (hx : x ∈ F.singles P) (rx : F.R d x) :
    ∃ i ∈ P, F.tr P x = {i} ∧ F.Hit P d i := by
  obtain ⟨h,one⟩ := mem_filter.mp hx
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have m : i ∈ F.tr P x := hi.symm ▸ mem_singleton_self _
  exact ⟨i,(F.mem_tr.mp m).1,hi,x,h,hi,rx⟩

/-- Four private rows among at most three outsiders force a repeated mark.
We state the pigeonhole step without fixing the size of the larger test. -/
theorem repeat_mark {Q : Finset E} (pa : F.Ordinary P) (sub : P ⊆ Q)
    (lt : (Q \ P).card + (F.singles Q).card < (F.singles P).card) :
    ∃ d ∈ Q \ P, F.Double P d := by
  let U := F.singles P \ F.singles Q
  have cnt : (Q \ P).card < U.card := by
    have := card_le_card_sdiff_add_card (s := F.singles P) (t := F.singles Q)
    unfold U
    omega
  obtain ⟨d₀,_⟩ := card_pos.mp (show 0 < F.X.card by rw [F.labels]; decide)
  have pick (x : V) : ∃ d, x ∈ U → d ∈ Q \ P ∧ F.R d x := by
    by_cases h : x ∈ U
    · obtain ⟨hx,hz⟩ := mem_sdiff.mp h
      obtain ⟨d,hd,rx⟩ := F.extra_column sub hx hz
      exact ⟨d, fun _ => ⟨hd,rx⟩⟩
    · exact ⟨d₀, fun hh => (h hh).elim⟩
  let f (x : V) := Classical.choose (pick x)
  have hf (x : V) (hx : x ∈ U) : f x ∈ Q \ P ∧ F.R (f x) x :=
    Classical.choose_spec (pick x) hx
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to cnt
    (f := f) (fun z hz => (hf z hz).1)
  have ax := (mem_sdiff.mp hx).1
  have ay := (mem_sdiff.mp hy).1
  obtain ⟨i,hi,tx,hix⟩ := F.singleton_column ax (hf x hx).2
  obtain ⟨j,hj,ty,hjy⟩ := F.singleton_column ay (hf y hy).2
  refine ⟨f x,(hf x hx).1,i,hi,j,hj,?_,hix,eq.symm ▸ hjy⟩
  intro e
  exact ne (F.unique (F.mem_light.mp (pa hi)).2 (mem_filter.mp ax).1
    (mem_filter.mp ay).1 tx (e.symm ▸ ty))

theorem double_somewhere (p : F.Six P) (pa : F.Ordinary P) :
    ∃ d, F.Outside P d ∧ F.Double P d := by
  obtain ⟨d,hd,m⟩ := F.repeat_mark pa p.sub (by
    rw [card_sdiff_of_subset p.sub,p.six,F.labels]
    have a := F.charge (Subset.rfl : F.X ⊆ F.X)
    rw [F.labels] at a
    have := F.singles_lb p
    omega)
  exact ⟨d,mem_sdiff.mp hd,m⟩

theorem double_away (p : F.Six P) (pa : F.Ordinary P) (hd : F.Outside P d) :
    ∃ b ∈ (F.X.erase d) \ P, F.Double P b := by
  have sub : P ⊆ F.X.erase d :=
    fun _ hi => mem_erase.mpr ⟨(F.different hd hi).symm,p.sub hi⟩
  apply F.repeat_mark pa sub
  have q := F.charge (erase_subset d F.X)
  rw [card_sdiff_of_subset sub,p.six]
  rw [card_erase_of_mem hd.1,F.labels] at q ⊢
  have := F.singles_lb p
  omega

/-- Omit i after inserting the common column d. A repeated mark
from any other outsider b now hits exactly one private row back in P.
It also hits a pair row in P, preventing any second private hit. -/
theorem individual (p : F.Six P) (pa : F.Ordinary P) (hd : F.Outside P d)
    (m : F.Double P d) (hi : i ∈ P) :
    ∃ b ∈ F.X \ P, F.Hit P b i ∧ ¬ F.Double P b := by
  have hit := F.all_hit p pa hd m hi
  have q := F.exchange p hd (pa hi) hit
  have qa := F.keeps_type p pa hd m hi hit
  have io : F.Outside (swap P i d) i :=
    ⟨p.sub hi,by simp [swap,(F.different hd hi).symm]⟩
  obtain ⟨b,hb,m'⟩ := F.double_away q qa io
  obtain ⟨he,bq⟩ := mem_sdiff.mp hb
  obtain ⟨bi,bx⟩ := mem_erase.mp he
  have bo : F.Outside P b := ⟨bx,fun bp => bq (keep d bp bi.symm)⟩
  have bh : ∀ ⦃x : V⦄ ⦃j : E⦄, j ∈ swap P i d → x ∈ F.B →
      F.tr (swap P i d) x = {j} → F.R b x :=
    fun _ _ hj => F.hits_specific (qa hj) (F.all_hit q qa ⟨bx,bq⟩ m' hj)
  refine ⟨b,mem_sdiff.mpr bo,?_,?_⟩
  · obtain ⟨x,hx,tx,rx⟩ := hit
    refine ⟨x,hx,tx,bh (first_mem _ _ _) hx ?_⟩
    simp [F.swap_tr,tx,rx]
  · intro m0
    obtain ⟨j,hj,ji⟩ := exists_mem_ne (by rw [p.six]; decide : 1 < P.card) i
    obtain ⟨y,hy,ty⟩ := F.pair_row p pa hi hj ji.symm
    have ry := F.no_pair_hit p pa hd m hi hj ji.symm hy ty
    apply F.no_pair_hit p pa bo m0 hi hj ji.symm hy ty
    apply bh (keep d hj ji.symm) hy
    rw [F.swap_tr,ite_eq_right ry,ty,erase_insert (by simp [ji.symm])]

theorem not_ordinary (p : F.Six P) : ¬ F.Ordinary P := by
  intro pa
  obtain ⟨d,hd,m⟩ := F.double_somewhere p pa
  have pick (i : E) : ∃ b, i ∈ P → b ∈ F.X \ P ∧ F.Hit P b i ∧ ¬ F.Double P b := by
    by_cases hi : i ∈ P
    · obtain ⟨b,hb,h⟩ := F.individual p pa hd m hi
      exact ⟨b,fun _ => ⟨hb,h⟩⟩
    · exact ⟨d,fun h => (hi h).elim⟩
  let f (i : E) := Classical.choose (pick i)
  have hf (i : E) (hi : i ∈ P) :
      f i ∈ F.X \ P ∧ F.Hit P (f i) i ∧ ¬ F.Double P (f i) :=
    Classical.choose_spec (pick i) hi
  have lt : (F.X \ P).card < P.card := by
    rw [card_sdiff_of_subset p.sub,F.labels,p.six]
    decide
  obtain ⟨i,hi,j,hj,ij,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt
    (f := f) (fun a ha => (hf a ha).1)
  exact (hf i hi).2.2 ⟨i,hi,j,hj,ij,(hf i hi).2.1,eq.symm ▸ (hf j hj).2.1⟩

theorem heavy_exists (p : F.Six P) : (F.heavy P).Nonempty :=
  (F.ordinary_or_heavy P).resolve_left (F.not_ordinary p)

end Frame
end ExactOne
