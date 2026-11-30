import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9471.HeadSubsets
open PEqualNP.ProofComplexity PEqualNP.Search
abbrev V := Fin 6 × Fin 5
abbrev C := Clause V
abbrev X := V → Bool
def Sat (x : X) (c : C) := ∃ l∈c,x l.1=l.2
def Stops (x : X) (p : Fin 6) (h : Fin 5) := (∀ k,x (p,k)≠true) ∨ x (p,h)=true
def slice (c : C) (p : Fin 6) (h g : Fin 5) : C :=
  insert ((p,h),true) (insert ((p,g),false) c)

theorem subsumes {d b : C} (feasible : ∃ x : X,¬Sat x b) :
    (∀ x : X, ¬Sat x b → ¬Sat x d) ↔ d⊆b := by
  constructor
  · intro forced l hl
    by_contra absent
    obtain ⟨x,hx⟩ := feasible
    obtain ⟨v,pol⟩ := l
    let y : X := fun k => if k=v then pol else x k
    have hy : ¬Sat y b := by
      rintro ⟨⟨k,val⟩,hm,eqn⟩
      change y k=val at eqn
      by_cases same : k=v
      · subst k
        have vv : pol=val := by simpa [y] using eqn
        subst val
        exact absent hm
      · exact hx ⟨(k,val),hm,by simpa [y,same] using eqn⟩
    exact forced y hy ⟨(v,pol),hl,by simp [y]⟩
  · intro h x miss sat
    obtain ⟨l,hl,hit⟩ := sat
    exact miss ⟨l,h hl,hit⟩

theorem missed {x : X} {c : C} {p : Fin 6} {h g : Fin 5} :
    ¬Sat x (slice c p h g) ↔ ¬Sat x c ∧ x (p,g)=true ∧ x (p,h)=false := by
  constructor
  · intro miss
    refine ⟨?_,?_,?_⟩
    · rintro ⟨l,hl,hit⟩
      exact miss ⟨l,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl),hit⟩
    · cases e : x (p,g) with
      | true => rfl
      | false => exact (miss ⟨((p,g),false),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),e⟩).elim
    · cases e : x (p,h) with
      | false => rfl
      | true => exact (miss ⟨((p,h),true),Finset.mem_insert_self _ _,e⟩).elim
  · rintro ⟨miss,yes,no⟩ ⟨l,mem,hit⟩
    rcases Finset.mem_insert.mp mem with rfl|other
    · change x (p,h)=true at hit
      rw [no] at hit
      contradiction
    rcases Finset.mem_insert.mp other with rfl|ordinary
    · change x (p,g)=false at hit
      rw [yes] at hit
      contradiction
    · exact miss ⟨l,ordinary,hit⟩

theorem secondHead {d c : C} {p : Fin 6} {h : Fin 5} :
    (∀ x : X, Sat x d → ¬Sat x c → Stops x p h) ↔
    (∀ g : Fin 5, g ≠ h → (∃ y : X, ¬Sat y (slice c p h g)) → d ⊆ slice c p h g) := by
  classical
  constructor
  · intro head g _ feasible
    apply (subsumes feasible).mp
    intro x miss prior
    obtain ⟨target,yes,no⟩ := missed.mp miss
    rcases head x prior target with gone|hit
    · exact gone g yes
    · rw [no] at hit
      contradiction
  · intro bank x prior target
    by_cases hit : x (p,h)=true
    · exact Or.inr hit
    · left
      intro g yes
      have diff : g≠h := fun e => hit (e ▸ yes)
      have no : x (p,h)=false := by cases e : x (p,h) <;> simp_all
      have dead := (missed (x:=x) (c:=c) (p:=p) (h:=h) (g:=g)).mpr ⟨target,yes,no⟩
      have cap := bank g diff ⟨x,dead⟩
      exact (subsumes ⟨x,dead⟩).mpr cap x dead prior

end PEqualNP.Outside.L_meta_9471.HeadSubsets
