import Mathlib
namespace MatchingRectangleFloor.Partition
open Finset
variable {R C L : Type} [Fintype R] [DecidableEq R] [DecidableEq C] [Fintype L] [DecidableEq L]
def rows (B : Finset C) (ell : R → C → L) (l : L) := univ.filter (fun p => ∃ c ∈ B, ell p c = l)
def cols (B : Finset C) (ell : R → C → L) (l : L) : Finset C := B.filter (fun c => ∃ p, ell p c = l)
def IsRectangle (B : Finset C) (ell : R → C → L) : Prop :=
  ∀ p r,∀ c∈B,∀ d∈B,ell p c=ell r d → ell p d=ell p c
theorem active {B : Finset C} {ell : R → C → L} (rect : IsRectangle B ell)
    {a p c} (hp : p∈rows B ell a) (hc : c∈cols B ell a) : ell p c = a := by
  obtain ⟨d,hd,ep⟩ := (mem_filter.mp hp).2
  obtain ⟨q,eq⟩ := (mem_filter.mp hc).2
  exact (rect p q d hd c (mem_filter.mp hc).1 (ep.trans eq.symm)).trans ep

theorem total {B : Finset C} {ell : R → C → L} (rect : IsRectangle B ell) (weight : R → C → ℚ) :
    (∑ a : L,∑ p∈rows B ell a,∑ c∈cols B ell a,weight p c)=∑ p : R,∑ c∈B, weight p c := by
  classical
  have expand (a : L) : (∑ p∈rows B ell a,∑ c∈cols B ell a,weight p c)=∑ p : R,∑ c∈B,
      if ell p c=a then weight p c else 0 := by
    unfold rows cols
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases seen : ∃ c∈B,ell p c=a
    · rw [if_pos seen,sum_filter]
      apply sum_congr rfl
      intro c hc
      by_cases e : ell p c=a
      · simp [e,show ∃ q,ell q c=a from ⟨p,e⟩]
      · have nil : ¬∃ q,ell q c=a := fun q => e (active rect (a:=a) (p:=p) (c:=c)
            (mem_filter.mpr ⟨mem_univ _,seen⟩) (mem_filter.mpr ⟨hc,q⟩))
        simp [nil,e]
    · rw [if_neg seen]
      symm
      apply sum_eq_zero
      intro c hc
      exact if_neg (fun e => seen ⟨c,hc,e⟩)
  simp only [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp

theorem split {W : Type} [DecidableEq W] (S : Finset R) (h : R → W) (f : R → ℚ) :
    (∑ w∈S.image h,∑ p∈S.filter (fun r => h r=w),f p) = ∑ p∈S,f p := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  simp [mem_image_of_mem h hp]

theorem area {B : Finset C} {ell : R → C → L} (rect : IsRectangle B ell) :
    (∑ l : L,((rows B ell l).card : ℚ)*(cols B ell l).card) = (Fintype.card R : ℚ)*B.card := by
  simpa [nsmul_eq_mul] using total rect (fun _ _ => (1:ℚ))

end MatchingRectangleFloor.Partition
