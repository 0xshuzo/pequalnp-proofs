import PEqualNP.Defs
open PEqualNP.ProofComplexity PEqualNP.Search
namespace StagedOwner
abbrev V := Fin 6 × Fin 5
abbrev C := Clause V
abbrev X := V → Bool
def P (p : Fin 6) (h : Fin 5) : Literal V := ((p,h),true)
def N (p : Fin 6) (h : Fin 5) : Literal V := ((p,h),false)
def posRow : C := Finset.univ.image fun j : Fin 5 => P 2 j
def badPair : C := {N 0 1,N 1 1}
def first : C := insert (P 0 0) badPair
def second : C := posRow ∪ {N 1 1,P 0 2,P 0 3,P 0 4}
def sat (x : X) (c : C) : Prop := ∃ l∈c,x l.1=l.2
def owner (x : X) := sat x first ∧ ¬sat x second
theorem rawLearn {db : Set C} {c d : C} (h : d∈db) (sub : d⊆c) : IsRUP db c := by
  refine ⟨d,h,?_⟩
  intro l hl
  exact UPForces.hyp ⟨l,sub hl,rfl⟩
theorem trace : IsRUPRun (PHP 6 5) [second,first] := by
  apply IsRUPRun.learn
  · apply IsRUPRun.learn
    · exact .nil
    · apply rawLearn (d:=badPair)
      · exact Or.inl (Or.inr ⟨0,1,1,by decide,rfl⟩)
      · exact Finset.subset_insert _ _
  · apply rawLearn (d:=posRow)
    · exact Or.inl (Or.inl ⟨2,rfl⟩)
    · exact Finset.subset_union_left
theorem profile {x : X} (o : owner x) :
    (∀ j,x (0,j)≠true) ∨ x (0,0)=true := by
  by_cases e : x (0,0)=true
  · exact Or.inr e
  · left
    have true11 : x (1,1)=true := by
      cases h : x (1,1) with
      | true => rfl
      | false => exact (o.2 ⟨N 1 1,by simp [second],h⟩).elim
    have false01 : x (0,1)≠true := by
      intro a
      obtain ⟨l,hl,v⟩ := o.1
      simp only [first,badPair,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with z|z|z <;> subst l
      · exact e v
      · change x (0,1)=false at v
        simp [a] at v
      · change x (1,1)=false at v
        simp [true11] at v
    intro j
    fin_cases j
    · exact e
    · exact false01
    · exact fun a => o.2 ⟨P 0 2,by simp [second],a⟩
    · exact fun a => o.2 ⟨P 0 3,by simp [second],a⟩
    · exact fun a => o.2 ⟨P 0 4,by simp [second],a⟩
theorem nextAbsent {x : X} (o : owner x) : ∀ j,x (2,j)≠true := by
  intro j e
  exact o.2 ⟨P 2 j,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩),e⟩
def witness (b : Bool) (v : V) : Bool := decide (v=(1,1) ∨ b=true ∧ (v=(0,0) ∨ v=(0,1)))
instance (x : X) (c : C) : Decidable (sat x c) := by unfold sat; infer_instance
instance (x : X) : Decidable (owner x) := by unfold owner; infer_instance
theorem bothOwners : owner (witness false) ∧ owner (witness true) := by decide +kernel
theorem noUniform : ¬((∀ x,owner x → x (0,0)=true) ∨
    (∀ x,owner x → ∀ j,x (0,j)=true → j=0)) := by
  rintro (all|thin)
  · have e := all _ bothOwners.1
    exact (by decide : witness false (0,0)≠true) e
  · have e := thin _ bothOwners.2 1 (by decide)
    exact (by decide : (1 : Fin 5)≠0) e
end StagedOwner
