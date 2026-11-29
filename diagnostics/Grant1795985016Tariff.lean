import PEqualNP.Defs

namespace ChartTariff9471
open scoped BigOperators
variable {A I : Type} [DecidableEq A]
def cost (w : A → Nat) (s : Finset A) := ∑ a ∈ s,w a

theorem join (w : A → Nat) (s t : Finset A) :
    cost w (s ∪ t) ≤ cost w s + cost w t := by
  classical
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
  unfold cost
  omega

def union (sets : I → Finset A) : List I → Finset A
  | [] => ∅
  | a::as => sets a ∪ union sets as

theorem charges (w : A → Nat) (s : I → Finset A) (q : List I) (fee : I → Nat)
    (each : ∀ i∈q,cost w (s i) ≤ fee i) : cost w (union s q) ≤ (q.map fee).sum := by
  induction q with
  | nil => simp [union,cost]
  | cons a q ih =>
    have first := each a (by simp)
    have tail := ih (fun i hi => each i (List.mem_cons_of_mem _ hi))
    have both := join w (s a) (union s q)
    simpa only [union,List.map_cons,List.sum_cons] using both.trans (Nat.add_le_add first tail)

theorem holes (w : A → Nat) (univ taken : Finset A) (den deficit used : Nat)
    (bounded : ∀a∈univ,w a≤den) (charged : cost w taken ≤ used)
    (short : used + den*deficit < cost w univ) : deficit < (univ \ taken).card := by
  classical
  have all : univ ⊆ taken ∪ (univ \ taken) := by
    intro a ha
    by_cases h : a ∈ taken
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,h⟩)
  have a : cost w univ ≤ cost w (taken ∪ (univ \ taken)) :=
    Finset.sum_le_sum_of_subset_of_nonneg all (fun _ _ _ => Nat.zero_le _)
  have b := join w taken (univ \ taken)
  have c : cost w (univ \ taken) ≤ (univ \ taken).card*den := by
    calc
      _ ≤ ∑ _i ∈ univ \ taken, den := Finset.sum_le_sum (fun i hi => bounded i (Finset.mem_sdiff.mp hi).1)
      _ = _ := by simp
  by_contra! small
  have d := Nat.mul_le_mul_right den small
  have h := calc
    cost w univ ≤ cost w taken + cost w (univ \ taken) := a.trans b
    _ ≤ used + (univ \ taken).card*den := Nat.add_le_add charged c
    _ ≤ used + deficit*den := Nat.add_le_add_left d _
  rw [Nat.mul_comm deficit den] at h
  omega
end ChartTariff9471
