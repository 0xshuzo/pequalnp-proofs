import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10007.Parity
open Finset
open scoped BigOperators
abbrev V := Fin 31
abbrev F := ZMod 2
def rows : Array ℕ := #[1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def N : Matrix V V F := fun p l => if (rows[p.val]!).testBit l.val then 0 else 1
def L {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix V (Fin k) F :=
  fun p t => if p ∈ (R t).1 then 1 else 0
def H {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix (Fin k) V F :=
  fun t l => if l ∈ (R t).2 then 1 else 0
def parityError {k : ℕ} (R : Fin k → Finset V × Finset V) : Matrix V V F :=
  N - L R * H R

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem orthogonal : N * N.transpose = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel

private theorem matrix_rank_add_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hsum : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [hsum]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono : Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  omega


theorem unrestricted {k : ℕ} (R : Fin k → Finset V × Finset V) :
    31 ≤ k + (parityError R).rank := by
  have left : 31 ≤ N.rank := by
    have h := Matrix.rank_mul_le_left N N.transpose
    rw [orthogonal, Matrix.rank_one, Fintype.card_fin] at h
    exact h
  have prod : (L R * H R).rank ≤ k := by
    calc (L R * H R).rank ≤ (L R).rank := Matrix.rank_mul_le_left _ _
         _ = Module.finrank F (LinearMap.range (L R).mulVecLin) := rfl
         _ ≤ Module.finrank F (Fin k → F) := LinearMap.finrank_range_le _
         _ = Fintype.card (Fin k) := Module.finrank_pi F
         _ = k := Fintype.card_fin k
  have split : L R * H R + parityError R = N := by unfold parityError; abel
  have sum := matrix_rank_add_le (L R * H R) (parityError R)
  rw [split] at sum
  omega

theorem seventeen (R : Fin 17 → Finset V × Finset V) : 14 ≤ (parityError R).rank := by
  have h := unrestricted R
  omega

theorem entry {k : ℕ} (R : Fin k → Finset V × Finset V) (p l : V) :
    (L R * H R) p l =
      (((univ.filter fun t => p ∈ (R t).1 ∧ l ∈ (R t).2).card : ℕ) : F) := by
  rw [Matrix.mul_apply, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  by_cases a : p ∈ (R t).1 <;> by_cases b : l ∈ (R t).2 <;> simp [L, H, a, b]

private theorem selected (A : Finset V) (i : V) (f : V → F) :
    (∑ r : ↥A, if i = r.val then f r.val else 0) = if i ∈ A then f i else 0 := by
  classical
  by_cases hi : i ∈ A
  · let r : ↥A := ⟨i, hi⟩
    rw [Finset.sum_eq_single r]
    · simp [r, hi]
    · intro b _ ne
      have diff : i ≠ b.val := by
        intro e
        exact ne (Subtype.ext e.symm)
      simp [diff]
    · simp
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro b _
    have diff : i ≠ b.val := fun e => hi (e.symm ▸ b.property)
    simp [diff]

theorem supportCover (E : Matrix V V F) (A B : Finset V)
    (h : ∀ i ∉ A, ∀ j ∉ B, E i j = 0) : E.rank ≤ A.card + B.card := by
  classical
  let P : Matrix V (↥A ⊕ ↥B) F := fun i t =>
    match t with
    | .inl a => if i = a.val then 1 else 0
    | .inr b => if i ∈ A then 0 else E i b.val
  let Q : Matrix (↥A ⊕ ↥B) V F := fun t j =>
    match t with
    | .inl a => E a.val j
    | .inr b => if j = b.val then 1 else 0
  have eq : P * Q = E := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change (∑ r : ↥A, (if i = r.val then (1 : F) else 0) * E r.val j) +
      (∑ b : ↥B, (if i ∈ A then (0 : F) else E i b.val) * (if j = b.val then 1 else 0)) = E i j
    have leq : (∑ r : ↥A, (if i = r.val then (1 : F) else 0) * E r.val j) =
        (∑ r : ↥A, if i = r.val then E r.val j else 0) := by simp only [ite_mul, one_mul, zero_mul]
    have req : (∑ b : ↥B, (if i ∈ A then (0 : F) else E i b.val) * (if j = b.val then 1 else 0)) =
        (∑ b : ↥B, if j = b.val then (if i ∈ A then 0 else E i b.val) else 0) := by
      simp only [mul_ite, mul_one, mul_zero]
    rw [leq, req, selected A i (fun a => E a j), selected B j (fun b => if i ∈ A then 0 else E i b)]
    by_cases hi : i ∈ A
    · simp [hi]
    · by_cases hj : j ∈ B
      · simp [hi, hj]
      · simp [hi, hj, h i hi j hj]
  rw [← eq]
  calc (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
       _ = Module.finrank F (LinearMap.range P.mulVecLin) := rfl
       _ ≤ Module.finrank F (↥A ⊕ ↥B → F) := LinearMap.finrank_range_le _
       _ = Fintype.card (↥A ⊕ ↥B) := Module.finrank_pi F
       _ = A.card + B.card := by simp

theorem fourteenRowsCols (R : Fin 17 → Finset V × Finset V) (A B : Finset V)
    (h : ∀ i ∉ A, ∀ j ∉ B, (parityError R) i j = 0) : 14 ≤ A.card + B.card :=
  (seventeen R).trans (supportCover _ A B h)

end PEqualNP.Outside.L_meta_10007.Parity

namespace PEqualNP.Outside.L_meta_10007.Parity
open Finset
open scoped BigOperators
def mult {k : Nat} (R : Fin k → Finset V × Finset V) (i j : V) :=
  (univ.filter fun t => i ∈ (R t).1 ∧ j ∈ (R t).2).card
def overCount {k : Nat} (R : Fin k → Finset V × Finset V) (w : V → V → Nat) (i : V) :=
  ∑ j, w i j * (mult R i j - 1)
set_option maxHeartbeats 800000 in
theorem rankPaid {k : Nat} (R : Fin k → Finset V × Finset V) (A : Finset V)
    (w : V → V → Nat) (m : Nat)
    (ok : ∀ i ∉ A, ∀ j, N i j = 0 → mult R i j = 0)
    (cov : ∀ i ∉ A, ∀ j, N i j ≠ 0 → 1 ≤ mult R i j)
    (price : ∀ i ∉ A, ∀ j, N i j ≠ 0 → m ≤ w i j) :
    (31 - k - A.card)*m ≤ ∑ i, overCount R w i := by
  classical
  let B := univ.filter (fun i => i ∉ A ∧ ∃ j, parityError R i j ≠ 0)
  have supp : ∀ i ∉ A ∪ B, ∀ j ∉ (∅ : Finset V), (parityError R) i j = 0 := by
    intro i hn j _
    by_contra h
    have ha : i ∉ A := fun hi => hn (mem_union_left _ hi)
    exact hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ha,j,h⟩))
  have rank := supportCover (parityError R) (A∪B) ∅ supp
  have lo := unrestricted R
  have uc := card_union_le A B
  simp only [card_empty,Nat.add_zero] at rank
  have br : 31-k-A.card ≤ B.card := by omega
  have each : ∀ i ∈ B, m ≤ overCount R w i := by
    intro i hi
    obtain ⟨_,ha,j,hj⟩ := mem_filter.mp hi
    have e := entry R i j
    change (L R * H R) i j = (mult R i j : F) at e
    change N i j - (L R * H R) i j ≠ 0 at hj
    rw [e] at hj
    have n : N i j ≠ 0 := by
      intro eq
      have zero := ok i ha j eq
      simp [eq,zero] at hj
    have one : N i j = 1 := by
      unfold N at n ⊢
      split <;> simp_all
    have many : 2 ≤ mult R i j := by
      have le := cov i ha j n
      by_contra! sm
      have eq : mult R i j = 1 := by omega
      simp [eq,one] at hj
    have amt : w i j ≤ w i j * (mult R i j-1) := by
      have hm : 1 ≤ mult R i j - 1 := by omega
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (w i j) hm
    let cost (t : V) : Nat := w i t * (mult R i t - 1)
    have hcost : cost j ≤ ∑ t : V, cost t :=
      Finset.single_le_sum (f := cost) (fun t _ => Nat.zero_le (cost t)) (mem_univ j)
    change m ≤ ∑ t : V, cost t
    exact (price i ha j n).trans (amt.trans hcost)
  calc
    (31-k-A.card)*m ≤ B.card*m := Nat.mul_le_mul_right _ br
    _ = ∑ _i ∈ B,m := by simp
    _ ≤ ∑ i ∈ B,overCount R w i := sum_le_sum each
    _ ≤ ∑ i,overCount R w i := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem noEleven {k : Nat} (R : Fin k → Finset V × Finset V) (A : Finset V)
    (w : V → V → Nat) (hcard : A.card=6) (hk : k≤11)
    (ok : ∀ i ∉ A, ∀ j, N i j = 0 → mult R i j = 0)
    (cov : ∀ i ∉ A, ∀ j, N i j ≠ 0 → 1 ≤ mult R i j)
    (price : ∀ i ∉ A, ∀ j, N i j ≠ 0 → 11200 ≤ w i j)
    (budget : ∑ i, overCount R w i ≤ 82548) : False := by
  have h := rankPaid R A w 11200 ok cov price
  omega
theorem noElevenCompact {k : Nat} (R : Fin k → Finset V × Finset V) (A : Finset V)
    (w : V → V → Nat) (hcard : A.card=6) (hk : k≤11)
    (ok : ∀ i ∉ A, ∀ j, N i j = 0 → mult R i j = 0)
    (cov : ∀ i ∉ A, ∀ j, N i j ≠ 0 → 1 ≤ mult R i j)
    (price : ∀ i ∉ A, ∀ j, N i j ≠ 0 → 3 ≤ w i j)
    (budget : ∑ i, overCount R w i ≤ 37) : False := by
  have h := rankPaid R A w 3 ok cov price
  omega
end PEqualNP.Outside.L_meta_10007.Parity
namespace PEqualNP.Outside.L_meta_10007.Parity
open Finset
open scoped BigOperators

def boxWeight (w : V → V → Nat) (r : Finset V × Finset V) :=
  ∑ i : V, ∑ j : V, if i ∈ r.1 ∧ j ∈ r.2 then w i j else 0

private theorem multiplicityBill {k : Nat} (R : Fin k → Finset V × Finset V)
    (w : V → V → Nat) (i j : V) :
    w i j * mult R i j =
      ∑ t : Fin k, if i ∈ (R t).1 ∧ j ∈ (R t).2 then w i j else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp [mult,Nat.mul_comm]

theorem totalBill {k : Nat} (R : Fin k → Finset V × Finset V) (w : V → V → Nat) :
    (∑ i : V, ∑ j : V, w i j * mult R i j) = ∑ t : Fin k, boxWeight w (R t) := by
  classical
  simp only [multiplicityBill,boxWeight]
  calc
    _ = ∑ i : V, ∑ t : Fin k, ∑ j : V,
          if i ∈ (R t).1 ∧ j ∈ (R t).2 then w i j else 0 := by
          apply sum_congr rfl
          intro i _
          exact sum_comm
    _ = _ := sum_comm

theorem priced {k : Nat} (R : Fin k → Finset V × Finset V) (A : Finset V)
    (w : V → V → Nat) (m c : Nat)
    (ok : ∀ i ∉ A, ∀ j, N i j = 0 → mult R i j = 0)
    (cov : ∀ i ∉ A, ∀ j, N i j ≠ 0 → 1 ≤ mult R i j)
    (positive : ∀ i ∉ A, ∀ j, N i j ≠ 0 → m ≤ w i j)
    (zeros : ∀ i j, i ∈ A ∨ N i j = 0 → w i j=0)
    (cap : ∀ t, boxWeight w (R t) ≤ c) :
    (∑ i : V, ∑ j : V, w i j) + (31-k-A.card)*m ≤ k*c := by
  classical
  have cost (i j : V) : w i j + w i j * (mult R i j-1) = w i j * mult R i j := by
    by_cases b : i ∈ A ∨ N i j = 0
    · simp [zeros _ _ b]
    · have pos := cov i (fun h => b (Or.inl h)) j (fun h => b (Or.inr h))
      have id : mult R i j = (mult R i j-1)+1 := by omega
      calc
        _ = w i j * ((mult R i j-1)+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
        _ = _ := by rw [←id]
  have exactCost : (∑ i : V, ∑ j : V,w i j) + (∑ i : V, overCount R w i) = ∑ t, boxWeight w (R t) := by
    rw [←totalBill]
    simp only [overCount,← Finset.sum_add_distrib,cost]
  have below := rankPaid R A w m ok cov positive
  have pay : (∑ t, boxWeight w (R t)) ≤ ∑ _ : Fin k,c :=
    sum_le_sum fun t _ => cap t
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at pay
  calc
    _ ≤ (∑ i : V, ∑ j : V, w i j) + ∑ i : V, overCount R w i :=
      Nat.add_le_add_left below _
    _ = _ := exactCost
    _ ≤ k*c := pay
end PEqualNP.Outside.L_meta_10007.Parity
namespace PEqualNP.Outside.L_meta_10007.Parity
open Finset
open scoped BigOperators

def bad {k : Nat} (R : Fin k → Finset V × Finset V) (A B : Finset V) (i j : V) : Prop :=
  i ∉ A ∧ j ∉ B ∧ parityError R i j ≠ 0

noncomputable def unitBill {k : Nat} (R : Fin k → Finset V × Finset V) (A B : Finset V) (i j : V) : Nat := by
  classical
  exact if bad R A B i j then 1 else 0

theorem layerBound {k : Nat} (R : Fin k → Finset V × Finset V) (A B : Finset V) :
    31 ≤ k + A.card + B.card + ∑ i : V, ∑ j : V,unitBill R A B i j := by
  classical
  let dirty := (univ : Finset V).filter (fun i => ∃ j, bad R A B i j)
  have supp : ∀ i ∉ A ∪ dirty, ∀ j ∉ B, parityError R i j=0 := by
    intro i hi j hj
    by_contra err
    have ha : i ∉ A := fun h => hi (mem_union_left _ h)
    exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,j,ha,hj,err⟩))
  have lo := unrestricted R
  have cover := supportCover (parityError R) (A∪dirty) B supp
  have join := card_union_le A dirty
  have cells : dirty.card ≤ ∑ i : V, ∑ j : V,unitBill R A B i j := by
    calc
      dirty.card = ∑ _i ∈ dirty,1 := by simp
      _ ≤ ∑ i ∈ dirty, ∑ j : V,unitBill R A B i j := by
        apply sum_le_sum
        intro i hi
        obtain ⟨_,j,hj⟩ := mem_filter.mp hi
        have x := Finset.single_le_sum (f := fun j => unitBill R A B i j)
          (fun _ _ => Nat.zero_le _) (mem_univ j)
        simpa only [unitBill,if_pos hj] using x
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  omega

end PEqualNP.Outside.L_meta_10007.Parity
namespace PEqualNP.Outside.L_meta_10007.Parity
open Finset
open scoped BigOperators

def visible (A B : Finset V) (i j : V) (n : Nat) := if i∉A ∧ j∉B then n else 0

theorem errorTwo {k : Nat} (R : Fin k → Finset V × Finset V) (i j : V)
    (ok : N i j=0 → mult R i j=0)
    (cov : N i j≠0 → 1 ≤ mult R i j)
    (err : parityError R i j ≠ 0) : 2 ≤ mult R i j := by
  have e := entry R i j
  change (L R * H R) i j = (mult R i j : F) at e
  change N i j - (L R * H R) i j ≠ 0 at err
  rw [e] at err
  have nz : N i j ≠ 0 := by intro h; simp [h,ok h] at err
  have one : N i j = 1 := by unfold N at nz ⊢; split <;> simp_all
  have hc := cov nz
  by_contra! sm
  have eq : mult R i j=1 := by omega
  simp [one,eq] at err

theorem physicalLayers {T k : Nat} (R : Fin k → Finset V × Finset V)
    (er ec : Finset V) (A B : Fin T → Finset V) (amt : Fin T → Nat) (w : V → V → Nat)
    (ok : ∀ i ∉ er, ∀ j ∉ ec, N i j=0 → mult R i j=0)
    (cov : ∀ i ∉ er, ∀ j ∉ ec, N i j≠0 → 1 ≤ mult R i j)
    (extendR : ∀ l, er ⊆ A l) (extendC : ∀ l, ec ⊆ B l)
    (prices : ∀ i j, N i j≠0 → ∑ l, visible (A l) (B l) i j (amt l) ≤ w i j) :
    (∑ l, amt l*31) ≤
        (∑ l, amt l*(k+(A l).card+(B l).card)) + ∑ i,overCount R w i := by
  classical
  let fee (l : Fin T) (i j : V) := amt l * unitBill R (A l) (B l) i j
  have per (i j : V) : ∑ l,fee l i j ≤ w i j*(mult R i j-1) := by
    by_cases h : i∈er ∨ j∈ec
    · have zero (l : Fin T) : fee l i j=0 := by
        rcases h with h|h
        · simp [fee,unitBill,bad,extendR l h]
        · simp [fee,unitBill,bad,extendC l h]
      simp [zero]
    · have ri : i ∉ er := fun hi => h (Or.inl hi)
      have cj : j ∉ ec := fun hj => h (Or.inr hj)
      by_cases e : parityError R i j ≠ 0
      · have count := errorTwo R i j (ok i ri j cj) (cov i ri j cj) e
        have nz : N i j≠0 := by intro z; have eq := ok i ri j cj z; omega
        have agrees (l : Fin T) : fee l i j = visible (A l) (B l) i j (amt l) := by
          by_cases a : i ∈ A l <;> by_cases b : j ∈ B l <;> simp [fee,unitBill,bad,visible,a,b,e]
        simp only [agrees]
        exact (prices i j nz).trans (by
          have lo : 1 ≤ mult R i j-1 := by omega
          simpa using Nat.mul_le_mul_left (w i j) lo)
      · have zero (l : Fin T) : fee l i j=0 := by simp [fee,unitBill,bad,not_not.mp e]
        simp [zero]
  have localBill (l : Fin T) : amt l*31 ≤ amt l*(k+(A l).card+(B l).card) + ∑ i, ∑ j,fee l i j := by
    have h := Nat.mul_le_mul_left (amt l) (layerBound R (A l) (B l))
    simpa only [Nat.mul_add,Finset.mul_sum,fee] using h
  have summed := Finset.sum_le_sum (s := (univ : Finset (Fin T))) (fun l _ => localBill l)
  rw [Finset.sum_add_distrib] at summed
  apply summed.trans
  apply Nat.add_le_add_left
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact sum_le_sum fun j _ => per i j
end PEqualNP.Outside.L_meta_10007.Parity
namespace PEqualNP.Outside.L_meta_10007.Parity.Hardest
open Finset
open scoped BigOperators

abbrev T := Fin 5
def amts : Array Nat := #[51,389,609,98,209]
def lows : Array Nat := #[1107296383,63,63,63,63]
def highs : Array Nat := #[0,0,896,1073744784,1073745873]
def tbl : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2310,0,1414,1306,1000,0,2310,390,390,390,0,1000,0,0,1854,3847,3560,2691,2691,1854,2068,1306,1306,1414,1306,2068,0,1306,1306,1306,1000,1148,2186,0,2188,1332,1357,0,441,441,441,1148,0,1649,0,0,3053,4169,3053,2009,3504,1827,2624,1357,2624,1649,2188,1827,0,1357,1357,1332,1148,1357,2348,0,1412,1843,1148,0,441,838,1282,1295,0,2219,0,0,1357,2174,1972,2281,1471,2524,1357,2478,2218,1534,1387,2427,0,2006,1537,1148,1357,1357,3081,0,1357,1148,778,0,778,3006,2713,1357,0,2300,0,0,1507,1507,2300,1357,1792,1792,1357,3081,1357,1357,1357,1357,0,2713,3006,1357,1357,1357,2713,0,1148,778,778,0,1148,2713,3081,2300,0,1507,0,0,1507,2300,1357,1357,1357,1792,1357,3081,1357,1357,1792,1357,0,0,2055,1780,2553,1247,2055,0,441,441,441,0,1247,2553,2477,2477,0,1456,0,0,2477,2553,1780,1780,1780,2553,2553,2553,1780,1780,2055,1247,1148,0,1792,1357,2713,1357,3006,0,778,778,1148,0,1357,2300,2300,1507,0,1507,0,0,3081,1357,1357,1357,1357,1357,3081,1792,1357,1357,2713,1282,1843,0,1471,1295,2006,1148,838,0,441,1148,1537,0,2281,2219,1972,1357,0,2174,0,0,2348,2427,1357,1387,2218,1534,2478,2524,1357,1412,1148,2006,2524,0,1537,1357,1282,441,838,0,1148,1412,1471,0,2281,2174,1357,1972,0,2219,0,0,2478,2427,1534,1387,2218,1357,2348,1843,1295,1148,1357,1357,1827,0,1357,1148,441,441,441,0,1332,2188,3504,0,2009,4169,3053,3053,0,1649,0,0,1357,1827,1649,2188,2624,2624,2186,1332,1148,2060,2312,1523,1050,0,1148,441,441,441,1148,0,1357,1357,2971,0,3193,3353,2182,3056,0,2798,0,0,2005,1459,1946,1683,2041,1357,1050,1148,1504,2345,1969,1050,2023,0,441,655,655,1148,1448,0,2855,2855,1934,0,1934,3963,4072,1357,0,1357,0,0,1969,1357,2345,1357,2023,1050,1282,1357,2427,1534,1537,2006,1148,0,838,441,1148,1295,2218,0,2219,2174,1357,0,1972,2281,1387,2478,0,2524,0,0,1471,2348,1357,1843,1412,1148,2006,1357,1387,1295,1843,1282,441,0,838,1148,1412,1534,2281,0,1972,1357,2174,0,2219,2218,2427,2348,0,1471,0,0,2524,2478,1357,1537,1148,1843,2478,2218,1412,1357,1148,838,441,0,1282,1537,1387,2219,2281,0,1357,1972,2174,0,1534,1357,2524,2348,0,1471,0,0,2427,2006,1295,1148,2023,1357,1357,1448,2023,1148,655,441,655,0,1050,1969,4072,2855,3963,0,1934,1934,2855,0,2345,2345,1357,1357,0,1969,0,0,1504,1050,1148,2060,1683,1459,1050,1357,1148,441,441,441,1148,0,2005,2971,1357,3353,3193,0,2182,3056,1946,0,2041,2798,1357,1523,0,2312,0,0,1050,1148,1357,2798,1357,1050,2060,1148,441,441,441,1148,1050,0,2971,3056,3353,3193,2182,0,1357,1523,2041,0,1683,1459,1946,2005,0,2312,0,0,0,1357,2624,1649,1332,2186,1148,441,441,441,1148,1332,1827,0,3504,3053,4169,2009,3053,0,2188,1357,2624,0,2188,1827,1649,1357,0,1357,0,0,0,1306,2068,1000,1306,2310,390,390,390,2310,1000,1306,1854,0,2691,3560,3847,2691,1854,0,1414,1306,1306,0,1306,2068,1414,1306,0,1000,1148,0,0,2005,1050,2060,1148,441,441,441,1148,1050,1946,1357,3056,0,3193,2182,3353,2971,1459,0,2798,2312,1523,0,1357,2041,1683,1357,0,0,2023,0,0,1050,1504,1148,655,655,441,1148,1050,1357,2855,4072,1934,0,3963,1934,2855,1969,1357,0,2345,1969,1357,0,1357,2345,2023,1448,1148,0,2041,0,0,1357,1148,441,441,441,1148,1050,1523,3056,1357,2182,3193,0,3353,2971,1357,2312,1683,0,1946,2005,1459,0,2798,2060,1050,1148,1357,0,1946,0,0,1148,441,441,441,1148,1050,1459,3056,2971,2182,3193,3353,0,1357,2005,1683,2312,2041,0,1357,1523,2798,0,2060,1050,2310,1306,1306,0,1000,0,0,390,390,390,2310,1000,2068,1854,1854,2691,3560,2691,3847,0,1306,1306,1414,1306,2068,0,1306,1306,1414,0,1000]

def amt (l : T) := amts.getD l.val 0
def shore (n : Nat) : Finset V := univ.filter (fun i => n.testBit i.val = true)
def er := shore 63
def A (l : T) := shore (lows.getD l.val 0)
def B (l : T) := shore (highs.getD l.val 0)
def w (i j : V) := tbl.getD (31*i.val+j.val) 0
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem extended : ∀ l : T, er⊆A l := by decide +kernel
theorem mass : (∑ i : V, ∑ j : V,w i j) = 1086604 := by decide +kernel
theorem charges : (∑ l : T, amt l*31) = 42036 ∧ (∑ l : T, amt l*(11+(A l).card+(B l).card)) = 27501 := by decide +kernel

def rowTest (i : V) := ∀ j : V, (N i j ≠ 0 → ∑ l : T, visible (A l) (B l) i j (amt l) ≤ w i j) ∧
       ((i∈er ∨ N i j=0) → w i j=0)
instance (i : V) : Decidable (rowTest i) := by unfold rowTest; infer_instance
theorem check0 : rowTest 0 := by decide +kernel
theorem check1 : rowTest 1 := by decide +kernel
theorem check2 : rowTest 2 := by decide +kernel
theorem check3 : rowTest 3 := by decide +kernel
theorem check4 : rowTest 4 := by decide +kernel
theorem check5 : rowTest 5 := by decide +kernel
theorem check6 : rowTest 6 := by decide +kernel
theorem check7 : rowTest 7 := by decide +kernel
theorem check8 : rowTest 8 := by decide +kernel
theorem check9 : rowTest 9 := by decide +kernel
theorem check10 : rowTest 10 := by decide +kernel
theorem check11 : rowTest 11 := by decide +kernel
theorem check12 : rowTest 12 := by decide +kernel
theorem check13 : rowTest 13 := by decide +kernel
theorem check14 : rowTest 14 := by decide +kernel
theorem check15 : rowTest 15 := by decide +kernel
theorem check16 : rowTest 16 := by decide +kernel
theorem check17 : rowTest 17 := by decide +kernel
theorem check18 : rowTest 18 := by decide +kernel
theorem check19 : rowTest 19 := by decide +kernel
theorem check20 : rowTest 20 := by decide +kernel
theorem check21 : rowTest 21 := by decide +kernel
theorem check22 : rowTest 22 := by decide +kernel
theorem check23 : rowTest 23 := by decide +kernel
theorem check24 : rowTest 24 := by decide +kernel
theorem check25 : rowTest 25 := by decide +kernel
theorem check26 : rowTest 26 := by decide +kernel
theorem check27 : rowTest 27 := by decide +kernel
theorem check28 : rowTest 28 := by decide +kernel
theorem check29 : rowTest 29 := by decide +kernel
theorem check30 : rowTest 30 := by decide +kernel
theorem each (i : V) : rowTest i := by
  fin_cases i <;> first
  | exact check0
  | exact check1
  | exact check2
  | exact check3
  | exact check4
  | exact check5
  | exact check6
  | exact check7
  | exact check8
  | exact check9
  | exact check10
  | exact check11
  | exact check12
  | exact check13
  | exact check14
  | exact check15
  | exact check16
  | exact check17
  | exact check18
  | exact check19
  | exact check20
  | exact check21
  | exact check22
  | exact check23
  | exact check24
  | exact check25
  | exact check26
  | exact check27
  | exact check28
  | exact check29
  | exact check30
end PEqualNP.Outside.L_meta_10007.Parity.Hardest
namespace PEqualNP.Outside.L_meta_10007.Parity.Hardest
open Finset
open scoped BigOperators

theorem excluded (R : Fin 11 → Finset V × Finset V)
    (ok : ∀ i ∉ er, ∀ j, N i j=0 → mult R i j=0)
    (cov : ∀ i ∉ er, ∀ j, N i j≠0 → 1 ≤ mult R i j)
    (cap : ∀ t, boxWeight w (R t) ≤ 100042) : False := by
  classical
  have cash := physicalLayers R er ∅ A B amt w
    (fun i hi j _ => ok i hi j) (fun i hi j _ => cov i hi j)
    extended (fun _ => empty_subset _) (fun i j hn => ((each i) j).1 hn)
  have credit : (∑ t : Fin 11, boxWeight w (R t)) ≤ ∑ _ : Fin 11,100042 :=
    sum_le_sum fun t _ => cap t
  have cost (i j : V) : w i j + w i j*(mult R i j-1) = w i j*mult R i j := by
    by_cases ex : i∈er ∨ N i j=0
    · simp [((each i) j).2 ex]
    · have pos := cov _ (fun h => ex (Or.inl h)) _ (fun h => ex (Or.inr h))
      have id : mult R i j=(mult R i j-1)+1 := by omega
      calc
        _ = w i j * ((mult R i j-1)+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
        _ = _ := by rw [←id]
  have exactCost : (∑ i : V, ∑ j : V,w i j) + (∑ i : V, overCount R w i) =
      ∑ t, boxWeight w (R t) := by
    rw [←totalBill]
    simp only [overCount,← Finset.sum_add_distrib,cost]
  rw [mass] at exactCost
  rw [charges.1,charges.2] at cash
  have fix : (∑ _ : Fin 11,100042) = (1100462 : Nat) := by decide +kernel
  rw [fix] at credit
  omega
end PEqualNP.Outside.L_meta_10007.Parity.Hardest
