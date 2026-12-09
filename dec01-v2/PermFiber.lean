import Mathlib

namespace MatchingRectangleFloor.PermFiber

abbrev Rest {V : Type} (j : V) := {x : V // x≠j}
abbrev Fiber {V : Type} (j w : V) := {p : Equiv.Perm V // p j=w}

def fixEval {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j)) (x : V) : V :=
  if h : x=j then j else (p ⟨x,h⟩).val

theorem fix_rest {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j))
    (x : Rest j) : fixEval j p x = (p x).val := by simp [fixEval,x.property]

def extend {V : Type} [DecidableEq V] (j : V) (p : Equiv.Perm (Rest j)) : Fiber j j :=
  ⟨{ toFun := fixEval j p
     invFun := fixEval j p.symm
     left_inv := by
       intro x
       by_cases h : x=j
       · simp [h,fixEval]
       · let z : Rest j := ⟨x,h⟩
         change fixEval j p.symm (fixEval j p z) = z.val
         rw [fix_rest,fix_rest,p.symm_apply_apply]
     right_inv := by
       intro x
       by_cases h : x=j
       · simp [h,fixEval]
       · let z : Rest j := ⟨x,h⟩
         change fixEval j p (fixEval j p.symm z) = z.val
         rw [fix_rest,fix_rest,p.apply_symm_apply] },by simp [fixEval]⟩

def restrict {V : Type} (j : V) (p : Fiber j j) : Equiv.Perm (Rest j) where
  toFun x := ⟨p.val x,fun e => x.property (p.val.injective (e.trans p.property.symm))⟩
  invFun x := ⟨p.val.symm x,by
    intro h
    apply x.property
    rw [←p.property,←h,p.val.apply_symm_apply]⟩
  left_inv x := Subtype.ext (p.val.symm_apply_apply x)
  right_inv x := Subtype.ext (p.val.apply_symm_apply x)

def fixedEquiv {V : Type} [DecidableEq V] (j : V) :
    Fiber j j ≃ Equiv.Perm (Rest j) where
  toFun := restrict j
  invFun := extend j
  left_inv p := by
    apply Subtype.ext
    ext x
    change fixEval j (restrict j p) x = p.val x
    by_cases h : x=j
    · simpa [fixEval,h] using p.property.symm
    · simp [fixEval,h,restrict]
  right_inv p := by
    ext x
    change fixEval j p x = (p x).val
    exact fix_rest j p x

def move {V : Type} (j w z : V) (s : Equiv.Perm V) (hs : s w=z) : Fiber j w ≃ Fiber j z where
  toFun p := ⟨p.val.trans s,by change s (p.val j)=z;rw [p.property,hs]⟩
  invFun p := ⟨p.val.trans s.symm,by change s.symm (p.val j)=w;rw [p.property,←hs,s.symm_apply_apply]⟩
  left_inv p := by apply Subtype.ext;ext x;simp
  right_inv p := by apply Subtype.ext;ext x;simp

def chart {V : Type} [DecidableEq V] (j w : V) : Fiber j w ≃ Equiv.Perm (Rest j) :=
  (move j w j (Equiv.swap w j) (Equiv.swap_apply_left w j)).trans (fixedEquiv j)

theorem coord {V : Type} [DecidableEq V] (j w : V) (p : Fiber j w) (d : Rest j) :
    ((chart j w p) d).val=Equiv.swap w j (p.val d) := rfl

theorem marked {V : Type} [DecidableEq V] (j w : V) (p : Fiber j w) (d u : Rest j) :
    p.val d ∈ ({w,Equiv.swap w j u} : Finset V) ↔ (chart j w p) d=u := by
  have new : p.val d ≠ w := fun e => d.property (p.val.injective (e.trans p.property.symm))
  simp only [Finset.mem_insert,Finset.mem_singleton,new,false_or]
  rw [←Subtype.val_inj,coord]
  constructor
  · intro h
    rw [h,Equiv.swap_apply_self]
  · intro h
    exact (Equiv.swap w j).injective (by rw [h,Equiv.swap_apply_self])

theorem card {V : Type} [Fintype V] [DecidableEq V] (j : V) :
    Fintype.card (Equiv.Perm V)=Fintype.card V*Fintype.card (Equiv.Perm (Rest j)) := by
  classical
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun p : Equiv.Perm V => p j))
  have each (w : V) : Fintype.card (Fiber j w)=Fintype.card (Equiv.Perm (Rest j)) :=
    Fintype.card_congr (chart j w)
  rw [Fintype.card_sigma] at e
  change (∑ w : V,Fintype.card (Fiber j w))=Fintype.card (Equiv.Perm V) at e
  simpa [each] using e.symm

end MatchingRectangleFloor.PermFiber
