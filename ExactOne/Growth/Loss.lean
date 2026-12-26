module

public import ExactOne.Growth.Three
public import ExactOne.Hypergraph

@[expose] public section

open Finset
open scoped Classical

/-!
# A linear shortfall in the divisor bound

The three-slack inequality improves the elementary bound in every
sufficiently large dimension. The estimates use only natural numbers
and apply to set-valued hypergraphs as well as the incidence model.
-/

namespace ExactOne

variable {E V : Type} {R : E → V → Prop}

theorem reach_charge [Nonempty V] {A : Finset E} {U : Finset V} {n k : ℕ}
    (d : ℕ) (hc : Covers R A U) (hb : Budget R A U n k) :
    ∃ B W, Covers R B W ∧ Budget R B W n (k + d) ∧
      U.card ≤ remaining n k d + W.card := by
  induction d generalizing A U k with
  | zero => exact ⟨A,U,hc,hb,by simp [remaining]⟩
  | succ d ih =>
    obtain ⟨P,Q,_,_,cc,bb,pp,ee⟩ := min_step hc hb
    obtain ⟨B,W,cw,bw,le⟩ := ih cc bb
    refine ⟨B,W,cw,by rw [show k + (d+1) = k+1+d by omega]; exact bw,?_⟩
    have w : P.card ≤ n / (k+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      (by rw [Nat.mul_comm]; exact pp)
    rw [remaining_succ]
    omega

theorem fifth_to_eighth (n : ℕ) (hn : 8 ≤ n) :
    remaining n 0 n = remaining n 0 5 + n / 6 + n / 7 + n / 8 + remaining n 8 (n-8) := by
  conv_lhs => arg 3; rw [show n = (n-8)+1+1+1+1+1+1+1+1 by omega]
  simp only [remaining_succ]
  simp [remaining]
  omega

theorem rounded_slacks {n a b c : ℕ} (aa : 6 * a ≤ n) (bb : 7 * b ≤ n) (cc : 8 * c ≤ n)
    (h : n ≤ 56 * (n - 6 * a) + 120 * (n - 7 * b) + 105 * (n - 8 * c)) :
    840 * (a + b + c) + n ≤ 840 * (n / 6 + n / 7 + n / 8) + 1735 := by
  have h6 : 56 * (n - 6 * a) + 840 * a ≤ 840 * (n / 6) + 280 := by omega
  have h7 : 120 * (n - 7 * b) + 840 * b ≤ 840 * (n / 7) + 720 := by omega
  have h8 : 105 * (n - 8 * c) + 840 * c ≤ 840 * (n / 8) + 735 := by omega
  omega

/-- A linear improvement over the sum of the floor bounds on all rounds. -/
theorem linear_loss {A : Finset E} {U : Finset V} {n : ℕ}
    (hc : Covers R A U)
    (hb : ∀ S ⊆ A, ∀ D ⊆ U, (∀ x ∈ D, Once R S x) → D.card ≤ n) :
    840 * U.card + n ≤ 840 * (∑ i ∈ range n, n / (i + 1)) + 1735 := by
  have base := divisor_bound R hc hb
  by_cases small : n < 8
  · omega
  by_cases ne : U.Nonempty
  · obtain ⟨v,hv⟩ := ne
    obtain ⟨i,_⟩ := hc v hv
    let _ : Nonempty E := ⟨i⟩
    let _ : Nonempty V := ⟨v⟩
    have b0 : Budget R A U n 0 := by simpa [Budget] using hb
    obtain ⟨P,R0,hp,h0,c0⟩ := reach_charge 5 hc b0
    obtain ⟨B,W,_,_,c1,b1,p1,s1⟩ := min_step hp h0
    obtain ⟨C,F,f,u,c2,b2,p2,s2⟩ := min_step c1 b1
    obtain ⟨D,G,g,v,c3,b3,p3,s3⟩ := min_step c2 b2
    have drop := rounded_slacks p1 p2 p3 (three_slacks u v b1 b2 b3)
    have tail := charge_bound R (n-8) (by omega : n ≤ 8+(n-8)) c3 b3
    rw [show (∑ i ∈ range n, n / (i+1)) = remaining n 0 n by simp [remaining]]
    rw [fifth_to_eighth n (by omega)]
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    have l : n ≤ ∑ i ∈ range n, n / (i+1) := by
      have h := single_le_sum (f := fun i => n/(i+1))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < n by omega))
      simpa using h
    omega

/-- This holds for any finite set of vertices of an admissible hypergraph. -/
theorem admissible_loss {H : Set (Set V)} {n : ℕ} (h : Admissible H n) (B : Finset V) :
    840 * B.card + n ≤ 840 * (∑ i ∈ range n, n / (i + 1)) + 1735 := by
  obtain ⟨_,hc,hb⟩ := as_relation h B
  exact linear_loss hc hb

theorem size_loss {m n : ℕ} (h : m ∈ sizes n) :
    840 * m + n ≤ 840 * (∑ i ∈ range n, n / (i + 1)) + 1735 := by
  obtain ⟨V,f,rfl,H,ha⟩ := h
  simpa using admissible_loss ha (univ : Finset V)

end ExactOne
