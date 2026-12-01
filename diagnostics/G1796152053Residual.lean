import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025_residual
open Classical
noncomputable section
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
abbrev Rect (R C : Type) := Finset R × Finset C
variable (M : R → C → Bool)
def legal (a : Rect R C) : Prop := ∀ i∈a.1, ∀ j∈a.2, M i j=false
def covered (A : List (Rect R C)) (i : R) (j : C) : Prop :=
  ∃ a∈A, i∈a.1 ∧ j∈a.2
def bank (n : Nat) : Prop :=
  ∃ A : List (Rect R C), A.length≤n ∧ (∀ a∈A, legal M a) ∧
    ∀ i j, M i j=false → covered A i j
def remain (A : List (Rect R C)) (p : R × C) : Prop :=
  M p.1 p.2=false ∧ ¬covered A p.1 p.2
def compatible (A : List (Rect R C)) : Prop :=
  ∀ x y, remain M A x → remain M A y → M x.1 y.2=false
private def leftover (A : List (Rect R C)) : Finset (R × C) := by
  classical exact Finset.univ.filter (remain M A)
private def lastBox (A : List (Rect R C)) : Rect R C :=
  ((leftover M A).image Prod.fst,(leftover M A).image Prod.snd)

theorem one_more (n : Nat) :
    bank M (n+1) ↔ ∃ A : List (Rect R C),
      A.length≤n ∧ (∀ a∈A,legal M a) ∧ compatible M A := by
  classical
  constructor
  · rintro ⟨A,sz,ok,all⟩
    cases A with
    | nil =>
      refine ⟨[],by simp,by simp,?_⟩
      intro x y rx ry
      exact False.elim (rx.2 (all _ _ rx.1))
    | cons h t =>
      refine ⟨t,by simpa using sz,fun a ma => ok a (List.mem_cons_of_mem _ ma),?_⟩
      have forced (x : R × C) (rx : remain M t x) : x.1∈h.1 ∧ x.2∈h.2 := by
        obtain ⟨a,m,hi,hj⟩ := all _ _ rx.1
        rcases List.mem_cons.mp m with eq | inside
        · subst a
          exact ⟨hi,hj⟩
        · exact False.elim (rx.2 ⟨a,inside,hi,hj⟩)
      intro x y hx hy
      exact ok h (by simp) _ (forced x hx).1 _ (forced y hy).2
  · rintro ⟨A,sz,ok,compat⟩
    let B := lastBox M A
    refine ⟨B::A,by simpa using sz,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with eq | old
      · subst a
        intro i hi j hj
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
        exact compat x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      · exact ok a old
    · intro i j zero
      by_cases was : covered A i j
      · obtain ⟨a,ha,hi,hj⟩ := was
        exact ⟨a,List.mem_cons_of_mem _ ha,hi,hj⟩
      · have member : (i,j) ∈ leftover M A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero,was⟩
        exact ⟨B,by simp,Finset.mem_image.mpr ⟨(i,j),member,rfl⟩,
          Finset.mem_image.mpr ⟨(i,j),member,rfl⟩⟩

end
end PEqualNP.Outside.L_meta_10025_residual
