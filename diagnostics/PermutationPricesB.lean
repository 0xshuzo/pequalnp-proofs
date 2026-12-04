import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_181.PermutationPrices
open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [AddCommGroup A]

def permCost (m : I → I → A) (p : Equiv.Perm I) : A := ∑ x, m x (p x)

theorem rectangle (m : I → I → A) (o i j : I)
    (constant : ∀ p q : Equiv.Perm I, permCost m p = permCost m q) :
    m i j + m o o = m i o + m o j := by
  classical
  by_cases hi : i = o
  · subst i; exact add_comm _ _
  by_cases hj : j = o
  · subst j; rfl
  let s : Equiv.Perm I := Equiv.swap i j
  let t : Equiv.Perm I := (Equiv.swap o i).trans s
  let rest : Finset I := (Finset.univ.erase i).erase o
  have split (p : Equiv.Perm I) :
      permCost m p = (∑ x ∈ rest, m x (p x)) + m o (p o) + m i (p i) := by
    have mem : o ∈ (Finset.univ : Finset I).erase i := Finset.mem_erase.mpr ⟨(Ne.symm hi), Finset.mem_univ _⟩
    calc
      permCost m p = (∑ x ∈ Finset.univ.erase i, m x (p x)) + m i (p i) :=
        (Finset.sum_erase_add Finset.univ (fun x => m x (p x)) (Finset.mem_univ i)).symm
      _ = (∑ x ∈ rest, m x (p x)) + m o (p o) + m i (p i) := by
        exact congrArg (fun z => z + m i (p i))
          (Finset.sum_erase_add (Finset.univ.erase i) (fun x => m x (p x)) mem).symm
  have same : (∑ x ∈ rest, m x (s x)) = ∑ x ∈ rest, m x (t x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have ho := (Finset.mem_erase.mp hx).1
    have hi' := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [t, Equiv.swap_apply_of_ne_of_ne ho hi']
  have hs : s o = o := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)
  have si : s i = j := Equiv.swap_apply_left i j
  have to' : t o = j := by simp [t,si]
  have ti : t i = o := by simp [t,hs]
  have eq := constant s t
  rw [split,split,same,hs,si,to',ti,add_assoc,add_assoc] at eq
  have tail := add_left_cancel eq
  simpa only [add_comm] using tail

theorem constant_iff (m : I → I → A) (o : I) :
    (∀ p q : Equiv.Perm I, permCost m p = permCost m q) ↔
      ∃ (r c : I → A), ∀ i j, m i j = r i + c j := by
  constructor
  · intro h
    refine ⟨fun i => m i o, fun j => m o j - m o o, ?_⟩
    intro i j
    have eq := rectangle m o i j h
    rw [← add_sub_cancel_right (m i j) (m o o),eq]
    abel
  · rintro ⟨r,c,h⟩ p q
    simp only [permCost,h,Finset.sum_add_distrib,Equiv.sum_comp]

end PEqualNP.Outside.L_pcx_181.PermutationPrices
