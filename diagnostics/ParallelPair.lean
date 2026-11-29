import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.ParallelPair

inductive Op | conj | disj | leftDiff | rightDiff
def applyOp : Op → Bool → Bool → Bool
  | .conj, x,y => x && y
  | .disj, x,y => x || y
  | .leftDiff, x,y => x && !y
  | .rightDiff, x,y => !x && y

/-- For each pair of normalized primitive heads there exist different raw
    two-bit assignments with the same pair of head values. -/
theorem collision (f g : Op) :
    ∃ a b c d : Bool, (a≠c ∨ b≠d) ∧
      applyOp f a b = applyOp f c d ∧ applyOp g a b = applyOp g c d := by
  cases f <;> cases g <;> decide +kernel

theorem twoContexts (f g : Op) (readLeft readRight : Bool → Bool → Bool)
    (left : ∀ a b, readLeft (applyOp f a b) (applyOp g a b) = a)
    (right : ∀ a b, readRight (applyOp f a b) (applyOp g a b) = b) : False := by
  obtain ⟨a,b,c,d,distinct,hf,hg⟩ := collision f g
  have aa := left a b
  have bb := right a b
  rw [hf,hg,left] at aa
  rw [hf,hg,right] at bb
  exact distinct.elim (fun n => n aa.symm) (fun n => n bb.symm)

open Finset
variable {V : Type} [DecidableEq V] [Fintype V]
def assignment (t : Finset V) (i j : V) (a b : Bool) : Finset V :=
  (univ.filter (fun x => x∉t ∧ x≠j)) ∪
    (if a then {i} else ∅) ∪ (if b then {j} else ∅)
def hit (s x : Finset V) : Prop := ∃ v∈s, v∈x

theorem coordinate (t : Finset V) (i j : V) (inside : i∈t) (outside : j∉t)
    (a b : Bool) : hit t (assignment t i j a b) ↔ a=true := by
  constructor
  · rintro ⟨v,hv,h⟩
    by_contra off
    cases a <;> cases b <;> simp_all [assignment]
  · intro ha
    exact ⟨i,inside,by simp [assignment,ha]⟩

theorem other (S t : Finset V) (i j : V) (a b : Bool)
    (three : 3 ≤ S.card) (linear : (S ∩ t).card ≤ 1) :
    hit S (assignment t i j a b) := by
  have off : ¬ S ⊆ insert j (S ∩ t) := by
    intro h
    have le := card_le_card h
    have c := card_insert_le j (S ∩ t)
    omega
  obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp off
  have vj : v ≠ j := by rintro rfl; exact hn (mem_insert_self _ _)
  have vt : v∉t := fun h => hn (mem_insert_of_mem (mem_inter.mpr ⟨hv,h⟩))
  exact ⟨v,hv,mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,vt,vj⟩))⟩

end PEqualNP.Outside.L_meta_9838.ParallelPair
