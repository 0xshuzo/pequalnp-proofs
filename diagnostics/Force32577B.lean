import PEqualNP.Defs

namespace PEqualNP.Outside.Force32577
open Finset
variable {E : Type} [DecidableEq E]
def Solution (clash : E → E → Prop) (A : Finset E) (rows : List (Finset E)) (M : Finset E) :=
  M⊆A ∧ (∀x∈M,∀y∈M,x≠y → ¬clash x y) ∧ ∀R∈rows,∃z∈M,z∈R

def remaining (e : E) (rows : List (Finset E)) := rows.filter (fun R => e∉R)
noncomputable def available (clash : E→E→Prop) (A : Finset E) (e : E) := by
  classical
  exact A.filter (fun z => z≠e ∧ ¬clash e z ∧ ¬clash z e)

theorem must {clash : E→E→Prop} {A : Finset E} {rows : List (Finset E)} {R M : Finset E} {e : E}
    (inRows : R∈rows) (one : ∀x∈A,x∈R → x=e) (ok : Solution clash A rows M) : e∈M := by
  obtain ⟨z,hz,hR⟩ := ok.2.2 R inRows
  rwa [one z (ok.1 hz) hR] at hz

theorem erased {clash : E→E→Prop} {A : Finset E} {rows : List (Finset E)} {M : Finset E} {e : E}
    (ok : Solution clash A rows M) (he : e∈M) :
    Solution clash (available clash A e) (remaining e rows) (M.erase e) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨ok.1 mem,ne,ok.2.1 e he x mem ne.symm,ok.2.1 x mem e he ne⟩
  · intro x hx y hy ne
    exact ok.2.1 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) ne
  · intro R hR
    obtain ⟨r,hh⟩ := List.mem_filter.mp hR
    have no : e∉R := of_decide_eq_true hh
    obtain ⟨z,hz,inside⟩ := ok.2.2 R r
    exact ⟨z,mem_erase.mpr ⟨by rintro rfl; exact no inside,hz⟩,inside⟩

theorem inserted {clash : E→E→Prop} {A : Finset E} {rows : List (Finset E)} {M : Finset E} {e : E}
    (he : e∈A) (ok : Solution clash (available clash A e) (remaining e rows) M) :
    Solution clash A rows (insert e M) := by
  classical
  have clean : ∀x∈M,x∈A ∧ x≠e ∧ ¬clash e x ∧ ¬clash x e :=
    fun _ hx => mem_filter.mp (ok.1 hx)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact he
    · exact (clean _ hx).1
  · intro x hx y hy ne
    by_cases xe : x=e
    · subst x
      exact (clean _ ((mem_insert.mp hy).resolve_left ne.symm)).2.2.1
    · have xold := (mem_insert.mp hx).resolve_left xe
      by_cases ye : y=e
      · subst y; exact (clean _ xold).2.2.2
      · exact ok.2.1 _ xold _ ((mem_insert.mp hy).resolve_left ye) ne
  · intro R hR
    by_cases h : e∈R
    · exact ⟨e,mem_insert_self _ _,h⟩
    · obtain ⟨z,hz,inside⟩ := ok.2.2 R (List.mem_filter.mpr ⟨hR,decide_eq_true h⟩)
      exact ⟨z,mem_insert_of_mem hz,inside⟩

noncomputable def peel (clash : E→E→Prop) (A : Finset E) (rows : List (Finset E))
    (R : Finset E) (e : E) (hR : R∈rows) (he : e∈A) (one : ∀x∈A,x∈R → x=e) :
    {M // Solution clash A rows M} ≃ {M // Solution clash (available clash A e) (remaining e rows) M} where
  toFun M := ⟨M.1.erase e,erased M.2 (must hR one M.2)⟩
  invFun M := ⟨insert e M.1,inserted he M.2⟩
  left_inv M := Subtype.ext (insert_erase (must hR one M.2))
  right_inv M := by
    classical
    have absent : e∉M.1 := fun h => (mem_filter.mp (M.2.1 h)).2.1 rfl
    exact Subtype.ext (erase_insert absent)

theorem advance (clash : E→E→Prop) (A : Finset E) (e : E) (h : e∈A) :
    (available clash A e).card < A.card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
  intro eq
  have mem : e∈available clash A e := by rw [eq]; exact h
  exact (mem_filter.mp mem).2.1 rfl
end PEqualNP.Outside.Force32577
