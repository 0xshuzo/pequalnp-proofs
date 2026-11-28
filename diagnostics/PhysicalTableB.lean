import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.PhysicalTable
open Finset
open scoped BigOperators
abbrev V := Fin 31
abbrev Box := Finset V × Finset V

def price (w : V → V → Nat) (a b : Finset V) :=
  ∑ i ∈ a, ∑ j ∈ b,w i j

def cols (M : V → V → Bool) (a : Finset V) : Finset V :=
  univ.filter fun j => ∀ i ∈ a, M i j=false

def audit (M : V → V → Bool) (w : V → V → Nat) (c : Nat) :
    List V → Finset V → Bool
  | [],a => decide (price w a (cols M a) ≤ c)
  | i::is,a => audit M w c is a && audit M w c is (insert i a)

theorem descend (M : V → V → Bool) (w : V → V → Nat) (c : Nat) (l : List V)
    (a r : Finset V) (available : r ⊆ l.toFinset) (verified : audit M w c l a = true) :
    price w (a∪r) (cols M (a∪r)) ≤ c := by
  induction l generalizing a r with
  | nil =>
    have emp : r=∅ := by simpa using available
    simpa [emp,audit] using verified
  | cons i is ih =>
    obtain ⟨skip,keep⟩ := Bool.and_eq_true_iff.mp verified
    by_cases mem : i∈r
    · have rest : r.erase i ⊆ is.toFinset := by
        intro x hx
        have h := available (mem_of_mem_erase hx)
        simpa [List.toFinset_cons,ne_of_mem_erase hx] using h
      have same : (insert i a) ∪ (r.erase i) = a ∪ r := by
        ext x
        by_cases eq : x=i
        · subst x; simp [mem]
        · simp [eq]
      simpa only [same] using ih (insert i a) (r.erase i) rest keep
    · have rest : r ⊆ is.toFinset := by
        intro x hx
        have h := available hx
        have ne : x≠i := fun e => mem (e ▸ hx)
        simpa [List.toFinset_cons,ne] using h
      exact ih a r rest skip

theorem physical (M : V → V → Bool) (w : V → V → Nat) (c : Nat) (l : List V)
    (zero : ∀ i ∉ l.toFinset, ∀ j, w i j=0) (verified : audit M w c l ∅ = true)
    (r b : Finset V) (legal : ∀ i ∈ r, ∀ j ∈ b, M i j=false) : price w r b ≤ c := by
  classical
  let projected := r ∩ l.toFinset
  have incl : projected ⊆ l.toFinset := inter_subset_right
  have h := descend M w c l ∅ projected incl verified
  simp only [empty_union] at h
  have keep : b ⊆ cols M projected := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => legal i (mem_inter.mp hi).1 j hj⟩
  have same : price w projected b = price w r b := by
    unfold price
    apply Finset.sum_subset inter_subset_left
    intro i hir hi
    have outside : i ∉ l.toFinset := by
      intro hv
      apply hi
      exact mem_inter.mpr ⟨hir,hv⟩
    simp [zero i outside]
  rw [←same]
  exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg keep (fun _ _ _ => Nat.zero_le _)).trans h
end PEqualNP.Outside.L_meta_10008.PhysicalTable
