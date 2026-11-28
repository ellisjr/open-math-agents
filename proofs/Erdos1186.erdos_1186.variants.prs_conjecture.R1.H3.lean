import OMAReductions.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1
import Mathlib

-- Credit: @ellisjr. The block colouring is due to Parrilo, Robertson and Saracino.

/-!
Mixed endpoint-midpoint pairs of the twelve-block colouring. Partition an endpoint into
548 blocks of width 2w, and a midpoint into 1096 blocks of width w. The two possible
boundary positions each have exactly w² residue pairs. The remaining finite sum is
the same for every positive w.
-/
open Finset

namespace OMA.PRSReferencePairs

def col (a : ℕ) : Bool :=
  a < 28 || (34 ≤ a && a < 62) || (99 ≤ a && a < 158) ||
  (274 ≤ a && a < 390) || (449 ≤ a && a < 486) || (514 ≤ a && a < 520)

def first (a j : ℕ) : ℕ :=
  if col a ≠ col (j/2) ∧ a ≤ j ∧ j < a + 548 then 1 else 0

def second (a j : ℕ) : ℕ :=
  if col a ≠ col (j/2) ∧ a < j ∧ j ≤ a + 548 then 1 else 0

def blockColour (a : ℕ) : Bool :=
  a.blt 28 || (Nat.ble 34 a && a.blt 62) || (Nat.ble 99 a && a.blt 158) ||
  (Nat.ble 274 a && a.blt 390) || (Nat.ble 449 a && a.blt 486) ||
  (Nat.ble 514 a && a.blt 520)

def pairWeight (a j : ℕ) : ℕ :=
  bif blockColour a == blockColour (j/2) then 0 else
    (bif Nat.ble a j && j.blt (a+548) then 1 else 0) +
    (bif a.blt j && Nat.ble j (a+548) then 1 else 0)

lemma colours_eq (a : ℕ) : col a = blockColour a := by
  have lt' (u v : ℕ) : decide (u < v) = u.blt v := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
  have le' (u v : ℕ) : decide (u ≤ v) = Nat.ble u v := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]
  simp only [col, blockColour, lt', le']

lemma weights_eq (a j : ℕ) : first a j + second a j = pairWeight a j := by
  unfold first second pairWeight
  simp only [← colours_eq]
  by_cases h : col a = col (j/2)
  · simp [h]
  · simp only [h, Bool.beq_eq_decide_eq, decide_false, cond_false]
    have lt' (u v : ℕ) : u.blt v = decide (u < v) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
    have le' (u v : ℕ) : Nat.ble u v = decide (u ≤ v) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]
    by_cases h₁ : a ≤ j <;> by_cases h₂ : j < a+548 <;> by_cases h₃ : a < j <;>
      by_cases h₄ : j ≤ a+548 <;> simp [h, h₁, h₂, h₃, h₄, le', lt']

def sumNat (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun k prev => prev + f k) n

lemma sumNat_eq (f : ℕ → ℕ) (n : ℕ) : ∑ k ∈ range n, f k = sumNat f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem census : ∑ a ∈ range 548, ∑ j ∈ range 1096, (first a j + second a j) = 322224 := by
  simp only [weights_eq, sumNat_eq]
  decide +kernel

end OMA.PRSReferencePairs



open Finset
namespace OMA.PRSReferencePairs

lemma sum_blocks (f : ℕ → ℕ) (m k : ℕ) :
    ∑ i ∈ range (m*k), f i = ∑ a ∈ range m, ∑ r ∈ range k, f (k*a+r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm k m]

lemma sum_one_based (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma block_rectangle (f : ℕ → ℕ → ℕ) (m k n l : ℕ) :
    ∑ i ∈ range (m*k), ∑ v ∈ range (n*l), f i v =
      ∑ a ∈ range m, ∑ j ∈ range n, ∑ s ∈ range l, ∑ r ∈ range k,
        f (k*a+r) (l*j+s) := by
  rw [sum_blocks (fun i => ∑ v ∈ range (n*l), f i v)]
  apply sum_congr rfl
  intro a _
  simp_rw [sum_blocks (f _) n l]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

lemma residue_halves (w P Q : ℕ) :
    ∑ s ∈ range w, ∑ r ∈ range (2*w), (if r ≤ 2*s then P else Q) = w^2*(P+Q) := by
  have one (s : ℕ) (hs : s ∈ range w) :
      ∑ r ∈ range (2*w), (if r ≤ 2*s then P else Q) =
        (2*s+1)*P + (2*w-(2*s+1))*Q := by
    have hs' := mem_range.mp hs
    have cut : 2*w = (2*s+1) + (2*w-(2*s+1)) := by omega
    conv_lhs => rw [cut, sum_range_add]
    have head : ∑ r ∈ range (2*s+1), (if r ≤ 2*s then P else Q) = (2*s+1)*P := by
      calc
        _ = ∑ _r ∈ range (2*s+1), P := sum_congr rfl (fun r hr => if_pos (by
          have := mem_range.mp hr
          omega))
        _ = _ := by simp
    have tail : ∑ r ∈ range (2*w-(2*s+1)), (if 2*s+1+r ≤ 2*s then P else Q) =
        (2*w-(2*s+1))*Q := by
      simp [show ∀ r : ℕ, ¬ 2*s+1+r ≤ 2*s by omega]
    rw [head, tail]
  have odd (n : ℕ) : ∑ s ∈ range n, (2*s+1) = n^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have rem : ∑ s ∈ range w, (2*w - (2*s+1)) = w^2 := by
    have t : (∑ s ∈ range w, (2*w - (2*s+1))) + ∑ s ∈ range w, (2*s+1) = w*(2*w) := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _s ∈ range w, 2*w := sum_congr rfl (fun s hs => by
          have := mem_range.mp hs
          omega)
        _ = _ := by simp
    rw [odd] at t
    nlinarith
  rw [sum_congr rfl one, sum_add_distrib, ← sum_mul, ← sum_mul, odd, rem]
  ring

lemma block_le (k u v r s : ℕ) (hr : r < k) (hs : s < k) :
    k*u+r ≤ k*v+s ↔ u < v ∨ u = v ∧ r ≤ s := by
  constructor
  · intro le
    rcases lt_trichotomy u v with huv | eq | hvu
    · exact Or.inl huv
    · subst v; exact Or.inr ⟨rfl, by omega⟩
    · have gap := Nat.mul_le_mul_left k (show v+1 ≤ u by omega)
      rw [Nat.mul_succ] at gap
      omega
  · rintro (hlt | ⟨rfl, hle⟩)
    · have gap := Nat.mul_le_mul_left k (show u+1 ≤ v by omega)
      rw [Nat.mul_succ] at gap
      omega
    · omega

lemma sum_reference (w : ℕ) (hw : 0 < w) :
    let n := 1096*w
    let b (x : ℕ) := col ((x-1)/(2*w))
    let R := ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ => p.1+1 ≤ 2*p.2 ∧ 2*p.2 ≤ p.1+n)
    (R.filter (fun p => b p.1 ≠ b p.2)).card = 322224*w^2 := by
  intro n b R
  let k := 2*w
  have hk : 0 < k := by dsimp [k]; omega
  let f (i v : ℕ) : ℕ := if col (i/k) ≠ col (v/k) ∧ i ≤ 2*v ∧ 2*v < i+n then 1 else 0
  have count : (R.filter (fun p => b p.1 ≠ b p.2)).card =
      ∑ i ∈ range n, ∑ v ∈ range n, f i v := by
    dsimp only [R]
    rw [filter_filter, card_filter, sum_product, sum_one_based]
    apply sum_congr rfl
    intro i _
    rw [sum_one_based]
    apply sum_congr rfl
    intro v _
    dsimp only [b, f, k, Nat.add_sub_cancel]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      exact ⟨hc, by omega, by omega⟩
    · rintro ⟨hc, ha, hb⟩
      exact ⟨⟨by omega, by omega⟩, hc⟩
  have quotient (j s : ℕ) (hs : s < w) : (w*j+s)/k = j/2 := by
    rw [show k = w*2 by dsimp [k]; ring, ← Nat.div_div_eq_div_mul]
    rw [add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hs, zero_add]
  have cell (a j r s : ℕ) (hr : r < k) (hs : s < w) :
      f (k*a+r) (w*j+s) =
        if r ≤ 2*s then first a j else second a j := by
    have hs2 : 2*s < k := by dsimp [k]; omega
    have lo := block_le k a j r (2*s) hr hs2
    have hi := block_le k (a+548) j r (2*s) hr hs2
    have hi' : k*j+2*s < k*(a+548)+r ↔ ¬(a+548 < j ∨ a+548 = j ∧ r ≤ 2*s) :=
      lt_iff_not_ge.trans (not_congr hi)
    have e1 : 2*(w*j+s) = k*j+2*s := by dsimp [k]; ring
    have e2 : k*a+r+n = k*(a+548)+r := by dsimp [n,k]; ring
    have qa : (k*a+r)/k = a := by
      rw [add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hr, zero_add]
    dsimp only [f, first, second]
    rw [qa, quotient j s hs, e1, e2]
    by_cases h : r ≤ 2*s
    · rw [if_pos h]
      apply if_congr _ rfl rfl
      apply and_congr_right
      intro _
      rw [lo, hi']
      omega
    · rw [if_neg h]
      apply if_congr _ rfl rfl
      apply and_congr_right
      intro _
      rw [lo, hi']
      omega
  have in_cell (a j : ℕ) :
      ∑ s ∈ range w, ∑ r ∈ range k, f (k*a+r) (w*j+s) = w^2*(first a j+second a j) := by
    calc
      _ = ∑ s ∈ range w, ∑ r ∈ range k, (if r ≤ 2*s then first a j else second a j) :=
        sum_congr rfl (fun s hs => sum_congr rfl (fun r hr =>
          cell a j r s (mem_range.mp hr) (mem_range.mp hs)))
      _ = _ := residue_halves w _ _
  have align : 548*k = n := by dsimp [n,k]; ring
  rw [count]
  calc
    _ = ∑ a ∈ range 548, ∑ j ∈ range 1096, ∑ s ∈ range w, ∑ r ∈ range k,
        f (k*a+r) (w*j+s) := by
          have rect := block_rectangle f 548 k 1096 w
          rw [align] at rect
          exact rect
    _ = ∑ a ∈ range 548, ∑ j ∈ range 1096, w^2*(first a j+second a j) := by
      simp_rw [in_cell]
    _ = 322224*w^2 := by simp_rw [← mul_sum]; rw [census]; ring

end OMA.PRSReferencePairs

theorem OMA.solution : OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1.H3 := by
  intro w hw
  exact (OMA.PRSReferencePairs.sum_reference w hw).le
