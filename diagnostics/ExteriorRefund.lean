import PEqualNP.MetaComplexity.Helpers.ForestElim

namespace PEqualNP.Outside.L_meta_9838.ExteriorRefund
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MetaComplexity.Helpers.Forest

def merge {n : Nat} (take : Fin n → Bool) (x : Fin n → Bool) (z : Bool) (j : Fin n) :=
  if take j then z else x j
def name {n : Nat} (take : Fin n → Bool) (j : Fin n) : Fin (n+1) :=
  if take j then Fin.last n else j.castSucc

theorem pull {n : Nat} (take : Fin n → Bool) (x : Fin n → Bool) (b : Bool) :
    ((Fin.snoc x b) ∘ name take) = merge take x b := by
  funext j
  cases t : take j <;> simp [name,merge,Function.comp_def,t]

theorem flip {n : Nat} (x : Fin n → Bool) (b : Bool) :
    Function.update (Fin.snoc x false) (Fin.last n) b = Fin.snoc x b := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp
  · simp [Function.update_of_ne (Fin.castSucc_ne_last k)]

/-- Paid gates from an arbitrary decoder can be refunded on a face even if
many different named taps collectively signal the same outside row. -/
theorem paid {n k : Nat} (take : Fin n → Bool) (f : (Fin n → Bool) → Bool)
    (outside : ∃ x, f (merge take x true) ≠ f (merge take x false))
    (inside : ∃ a b, f (merge take a false) ≠ f (merge take b false))
    (size : HasCircuitSize n f (k+1)) :
    HasCircuitSize n (fun x => f (merge take x false)) k := by
  let g : (Fin (n+1) → Bool) → Bool := fun x => f (x ∘ name take)
  have fits : HasCircuitSize (n+1) g (k+1) := relabel_size (name take) f _ size
  obtain ⟨x,hx⟩ := outside
  have dep : ∃ y, g (Function.update y (Fin.last n) (!(y (Fin.last n)))) ≠ g y := by
    refine ⟨Fin.snoc x false,?_⟩
    simp only [Fin.snoc_last,Bool.not_false,flip,g,pull]
    exact hx
  obtain ⟨a,b,hab⟩ := inside
  have nc : ∃ y z, g (Function.update y (Fin.last n) false) ≠ g (Function.update z (Fin.last n) false) := by
    refine ⟨Fin.snoc a false,Fin.snoc b false,?_⟩
    simpa only [flip,g,pull] using hab
  have small := one_gate_at n g (Fin.last n) false k dep nc fits
  have hn : 0 < n := by
    by_contra hz
    have nn : n=0 := by omega
    subst n
    have e : merge take x true = merge take x false := by funext j; exact Fin.elim0 j
    exact hx (congrArg f e)
  let pi : Fin (n+1) → Fin n := Fin.lastCases ⟨0,hn⟩ id
  have merged (y : Fin n → Bool) : Function.update (y ∘ pi) (Fin.last n) false = Fin.snoc y false := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [Function.update_of_ne (Fin.castSucc_ne_last i),Function.comp_def,pi]
  have mapped := relabel_size pi (fun z => g (Function.update z (Fin.last n) false)) k small
  have eq : (fun y => g (Function.update (y ∘ pi) (Fin.last n) false)) =
      (fun y => f (merge take y false)) := by
    funext y
    rw [merged]
    exact congrArg f (pull take y false)
  rw [eq] at mapped
  exact mapped
end PEqualNP.Outside.L_meta_9838.ExteriorRefund
