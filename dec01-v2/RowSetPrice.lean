import Mathlib

namespace MatchingRectangleFloor.DyadicRows

def firstMass : List ℚ → ℚ
  | [] => 0
  | b::bs => b+firstMass bs/2

def secondMass : List ℚ → ℚ
  | [] => 0
  | b::bs => b+secondMass bs/4

/-- When every selected squared-score bin has mass at most M, an indicator
row set can attain at most 3M of the squared norm for dyadically spaced scores. -/
theorem energy (bs : List ℚ) (M : ℚ) (mp : 0≤M)
    (bounded : ∀ b∈bs,0≤b ∧ b≤M) :
    firstMass bs≤2*M ∧ (firstMass bs)^2≤3*M*secondMass bs := by
  induction bs with
  | nil => simp [firstMass,secondMass,mp]
  | cons b bs ih =>
    obtain ⟨bn,bm⟩ := bounded b (by simp)
    obtain ⟨cap,ind⟩ := ih (fun z hz => bounded z (by simp [hz]))
    dsimp only [firstMass,secondMass]
    constructor
    · linarith only [cap,bm]
    · nlinarith only [ind,mul_le_mul_of_nonneg_right cap bn,mul_le_mul_of_nonneg_right bm bn]

theorem row_fraction (bs : List ℚ) (M : ℚ) (mp : 0≤M)
    (balanced_sign : ∀ b∈bs,0≤b ∧ b≤M/2) :
    2*(firstMass bs)^2 ≤ 3*M*secondMass bs := by
  have bound := (energy bs (M/2) (by linarith) balanced_sign).2
  linarith only [bound]
end MatchingRectangleFloor.DyadicRows
namespace MatchingRectangleFloor.DyadicRows
open Finset
def blocks : ℕ → (ℕ→ℚ) → List ℚ
  | 0,_ => []
  | n+1,b => b 0 :: blocks n (fun j => b (j+1))
def discounted (r : ℚ) : List ℚ → ℚ
  | [] => 0
  | a::s => a+discounted r s/r

theorem discounted_eq (r : ℚ) (n : ℕ) (b : ℕ→ℚ) :
    discounted r (blocks n b) = ∑ j∈range n,b j/r^j := by
  induction n generalizing b with
  | zero => simp [discounted,blocks]
  | succ n ih =>
    rw [blocks,discounted,ih,sum_range_succ']
    simp [pow_succ,div_mul_eq_div_div,Finset.sum_div];ring

theorem first_eq (bs : List ℚ) : firstMass bs=discounted 2 bs := by
  induction bs with | nil => rfl | cons a bs ih => simp only [firstMass,discounted,ih]
theorem second_eq (bs : List ℚ) : secondMass bs=discounted 4 bs := by
  induction bs with | nil => rfl | cons a bs ih => simp only [secondMass,discounted,ih]

theorem blocks_mem (n : ℕ) (b : ℕ→ℚ) {v : ℚ} (h : v∈blocks n b) : ∃ j<n,v=b j := by
  induction n generalizing b with
  | zero => simp [blocks] at h
  | succ n ih =>
    obtain old|next := List.mem_cons.mp h
    · exact ⟨0,by omega,old⟩
    · obtain ⟨j,hj,e⟩ := ih _ next; exact ⟨j+1,by omega,e⟩

theorem bounded_bins (n : ℕ) (f : ℕ→ℚ) (M : ℚ) (mp : 0≤M)
    (cap : ∀j<n,0≤f j ∧ 4^j*f j≤ M/2) :
    2*(∑ j∈range n,2^j*f j)^2 ≤ 3*M*(∑ j∈range n,f j) := by
  let b := fun j => (4:ℚ)^j*f j
  have h := row_fraction (blocks n b) M mp (fun v hv => by
    obtain ⟨j,hj,rfl⟩ := blocks_mem n b hv
    exact ⟨mul_nonneg (by positivity) (cap j hj).1,(cap j hj).2⟩)
  have first (j : ℕ) : b j/2^j=2^j*f j := by
    change (4:ℚ)^j*f j/2^j=_
    rw [show (4:ℚ)=2*2 by norm_num,mul_pow]
    field_simp
  have second (j : ℕ) : b j/4^j=f j := by dsimp only [b];field_simp
  simpa only [first_eq,second_eq,discounted_eq,first,second] using h

variable {I : Type} [Fintype I] [DecidableEq I]
def mult (U : Finset I) (lev : I→ℕ) (j : ℕ) := (U.filter fun i => lev i=j).card

theorem gather (U : Finset I) (lev : I→ℕ) (n : ℕ) (h : ∀ i∈U,lev i<n) (F : ℕ→ℚ) :
    (∑ i∈U,F (lev i))=∑ j∈range n,F j*(mult U lev j:ℚ) := by
  classical
  have hit (i : I) (hi : i∈U) : F (lev i)=(∑ j∈range n,if lev i=j then F j else 0) := by
    simp [h i hi]
  rw [sum_congr rfl hit,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem side_bound (U : Finset I) (lev : I→ℕ) (n : ℕ) (h : ∀ i∈U,lev i<n) (M : ℚ)
    (mp : 0≤M) (cap : ∀j<n,(4:ℚ)^j*(mult U lev j:ℚ) ≤ M/2) :
    2*(∑ i∈U,(2:ℚ)^(lev i))^2 ≤ 3*M*U.card := by
  rw [gather U lev n h (fun j => (2:ℚ)^j)]
  have total := gather U lev n h (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at total
  rw [total]
  exact bounded_bins n (fun j => (mult U lev j:ℚ)) M mp (fun j hj => ⟨by positivity,cap j hj⟩)

theorem signed_set (U : Finset I) (lev : I→ℕ) (score : I→ℚ) (n : ℕ) (bounded : ∀i,lev i<n)
    (shape : ∀i,|score i|=(2:ℚ)^lev i) (M : ℚ) (mp : 0≤M)
    (upper : ∀ (pos : Bool) j, (4:ℚ)^j *
      (mult (univ.filter fun i => decide (0<score i)=pos) lev j:ℚ) ≤ M/2) :
    2*(∑ i∈U,score i)^2 ≤ 3*M*U.card := by
  classical
  let bins := fun b : Bool => U.filter (fun i => decide (0<score i)=b)
  let total := fun b : Bool => ∑ i∈bins b,(2:ℚ)^(lev i)
  have non (b : Bool) : 0≤total b := by dsimp [total];positivity
  have bound (b : Bool) : 2*(total b)^2 ≤ 3*M*U.card := by
    have sub : bins b⊆U := filter_subset _ _
    have counts (j : ℕ) : mult (bins b) lev j ≤ mult (univ.filter fun i => decide (0<score i)=b) lev j := by
      apply card_le_card
      intro i hi
      simp only [bins,mult,mem_filter,mem_univ,true_and] at hi ⊢
      exact ⟨hi.1.2,hi.2⟩
    have c := side_bound (bins b) lev n (fun i _ => bounded i) M mp (fun j _ => by
      apply le_trans _ (upper b j)
      gcongr
      exact counts j)
    exact c.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sub) (by positivity))
  have val (i : I) : score i = (if decide (0<score i)=true then (2:ℚ)^lev i else 0) -
      (if decide (0<score i)=false then (2:ℚ)^lev i else 0) := by
    by_cases h : 0<score i
    · simpa [h,abs_of_pos h] using shape i
    · have e := shape i
      rw [abs_of_nonpos (le_of_not_gt h)] at e
      simp [h];linarith
  have decomp : (∑i∈U,score i)=total true-total false := by
    rw [sum_congr rfl (fun i _ => val i),sum_sub_distrib]
    simp only [total,bins,sum_filter]
  rw [decomp]
  by_cases h : total true≤total false
  · nlinarith only [bound false,mul_nonneg (non true) (sub_nonneg.mpr h),sq_nonneg (total true)]
  · nlinarith only [bound true,mul_nonneg (non false) (sub_nonneg.mpr (le_of_not_ge h)),sq_nonneg (total false)]
end MatchingRectangleFloor.DyadicRows
