import Mathlib
namespace MatchingRectangleFloor.IntegralRectangles
open Finset
variable {R C A L : Type} [Fintype R] [Fintype C] [Fintype L] [DecidableEq L]

/-- Column-by-column upper bound on the integer weight of a rectangle having
a given row set and public answer. Negative column contributions may be discarded. -/
noncomputable def cap (w : R → C → ℤ) (allow : R → C → A → Bool)
    (U : Finset R) (j : A) (c : C) : ℤ := by
  classical
  exact if ∀ r ∈ U, allow r c j=true then max (∑ r ∈ U,w r c) 0 else 0

theorem transfer (w : R → C → ℤ) (allow : R → C → A → Bool)
    (ell : R → C → L) (ans : L → A)
    (rect : ∀ r s c d,ell r c=ell s d → ell r d=ell r c)
    (ok : ∀ r c,allow r c (ans (ell r c))=true)
    (den : ℤ) (localCap : ∀ U j, (∑ c,cap w allow U j c) ≤ den) :
    (∑ c,∑ r,w r c) ≤ (Fintype.card L : ℤ)*den := by
  classical
  let mass := fun l c => ∑ r : R, if ell r c=l then w r c else 0
  have one (l : L) : (∑ c : C,mass l c) ≤ den := by
    let U : Finset R := univ.filter (fun r => ∃ c,ell r c=l)
    apply le_trans _ (localCap U (ans l))
    apply sum_le_sum
    intro c _
    by_cases active : ∃ s,ell s c=l
    · obtain ⟨s,sc⟩ := active
      have atCol (r : R) (inside : r∈U) : ell r c=l := by
        obtain ⟨d,rd⟩ := (mem_filter.mp inside).2
        exact (rect r s d c (rd.trans sc.symm)).trans rd
      have safe : ∀ r∈U,allow r c (ans l)=true := by
        intro r hr
        simpa [atCol r hr] using ok r c
      have same : mass l c=∑ r ∈ U,w r c := by
        dsimp only [mass,U]
        rw [sum_filter]
        apply sum_congr rfl
        intro r _
        by_cases hit : ell r c=l
        · have some : ∃ z,ell r z=l := ⟨c,hit⟩
          simp [hit,some]
        · have nil : ¬∃ z,ell r z=l := fun h => hit (atCol r (mem_filter.mpr ⟨mem_univ _,h⟩))
          simp [hit,nil]
      rw [same]
      simpa only [cap,if_pos safe] using (le_max_left (∑ r ∈ U,w r c) 0)
    · have nil (r : R) : ell r c≠l := fun hit => active ⟨r,hit⟩
      have zero : mass l c=0 := by simp [mass,nil]
      rw [zero]
      unfold cap
      split <;> simp
  have all := sum_le_sum (s := (univ : Finset L)) (g := fun _ => den) (fun l _ => one l)
  have rearrange : (∑ l : L,∑ c : C,mass l c) = ∑ c,∑ r,w r c := by
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    unfold mass
    rw [sum_comm]
    simp
  rw [rearrange] at all
  simpa [nsmul_eq_mul] using all

end MatchingRectangleFloor.IntegralRectangles
