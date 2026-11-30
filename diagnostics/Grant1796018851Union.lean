import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.Union
open Finset
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

def bank (F : I → Finset E) : Finset (I × E) :=
  univ.filter (fun x : I × E => x.2 ∈ F x.1)

def part (M : Finset (I × E)) (i : I) : Finset E :=
  univ.filter (fun e : E => (i,e) ∈ M)

theorem part_bank (F : I → Finset E) (i : I) : part (bank F) i = F i := by
  ext e
  simp [part,bank]

theorem bank_part (M : Finset (I × E)) : bank (part M) = M := by
  ext x
  simp [part,bank]

def valid {α : Type} (allow : α → Prop) (conflict : α → α → Prop) (M : Finset α) : Prop :=
  (∀ e∈M, allow e) ∧ (∀ e∈M, ∀ f∈M, e≠f → ¬conflict e f)

def clash (conflict : I → E → E → Prop) (a b : I × E) : Prop :=
  a.1=b.1 ∧ conflict a.1 a.2 b.2

theorem disjointGraph (A : I → E → Prop) (C : I → E → E → Prop) (M : Finset (I × E)) :
    valid (fun p => A p.1 p.2) (clash C) M ↔ ∀ i, valid (A i) (C i) (part M i) := by
  constructor
  · intro h i
    constructor
    · intro e he
      exact h.1 (i,e) ((mem_filter.mp he).2)
    · intro e he f hf ne hc
      exact h.2 (i,e) (mem_filter.mp he).2 (i,f) (mem_filter.mp hf).2
        (fun eq => ne (congrArg Prod.snd eq)) ⟨rfl,hc⟩
  · intro all
    constructor
    · rintro ⟨i,e⟩ h
      exact (all i).1 e (mem_filter.mpr ⟨mem_univ _,h⟩)
    · rintro ⟨i,e⟩ he ⟨j,f⟩ hf ne ⟨rfl,hc⟩
      exact (all i).2 e (mem_filter.mpr ⟨mem_univ _,he⟩)
        f (mem_filter.mpr ⟨mem_univ _,hf⟩)
        (fun eq => ne (congrArg (fun v => (i,v)) eq)) hc

theorem bankSum (F : I → Finset E) (w : I → E → Nat) (prefix : I → Nat) :
    (bank F).sum (fun p => prefix p.1*w p.1 p.2) =
      ∑ i, prefix i * (F i).sum (w i) := by
  classical
  unfold bank
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have inside : ∑ e : E, (if e ∈ F i then prefix i*w i e else 0) =
      (F i).sum (fun e => prefix i*w i e) := by
    rw [←sum_filter]
    simp
  rw [mul_sum]
  exact inside

end PEqualNP.Outside.L_meta_33669.Union
