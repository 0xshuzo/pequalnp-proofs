import PEqualNP.Outside.L_meta_5670

namespace PEqualNP.Outside.L_meta_9753.MaskedFork
open PEqualNP.MetaComplexity

abbrev X (n : Nat) := Fin n → Bool
def Possible {n : Nat} (care : X n → Prop) (goal : X n → Bool) (k : Nat) : Prop :=
  ∃ f : X n → Bool, (∀ x, care x → f x=goal x) ∧ HasCircuitSize n f k
def price {n : Nat} (care : X n → Prop) (goal : X n → Bool) (k : Nat) : Prop :=
  ∀ s, Possible care goal s → k ≤ s

theorem both {n s : Nat} (care : X (n+1) → Prop) (goal : X (n+1) → Bool)
    (real : Possible care goal s)
    (depends : ∃ x, care x ∧ care (Function.update x (Fin.last n) (!x (Fin.last n))) ∧
      goal (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ goal x)
    (separate : ∀ b : Bool, ∃ u v : X n, care (Fin.snoc u b) ∧ care (Fin.snoc v b) ∧
      goal (Fin.snoc u b) ≠ goal (Fin.snoc v b)) :
    ∃ (b : Bool) (t : Nat), t+2 ≤ s ∧
      Possible (fun z => care (Fin.snoc z b)) (fun z => goal (Fin.snoc z b)) t := by
  obtain ⟨f,ag,physical⟩ := real
  obtain ⟨x,cx,cd,dif⟩ := depends
  have key : ∃ u, f (Function.update u (Fin.last n) (!u (Fin.last n))) ≠ f u := by
    exact ⟨x,by rw [ag _ cd,ag _ cx]; exact dif⟩
  have nc (b : Bool) : ∃ u v : X n, f (Fin.snoc u b) ≠ f (Fin.snoc v b) := by
    obtain ⟨u,v,cu,cv,ne⟩ := separate b
    exact ⟨u,v,by rw [ag _ cu,ag _ cv]; exact ne⟩
  obtain ⟨b,t,save,res⟩ := PEqualNP.Outside.L_meta_5670.Base.gate_elim_two n f s key nc physical
  exact ⟨b,t,save,fun z => f (Fin.snoc z b),fun z h => ag _ h,res⟩

theorem charge {n k : Nat} (care : X (n+1) → Prop) (goal : X (n+1) → Bool)
    (depends : ∃ x, care x ∧ care (Function.update x (Fin.last n) (!x (Fin.last n))) ∧
      goal (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ goal x)
    (separate : ∀ b : Bool, ∃ u v : X n, care (Fin.snoc u b) ∧ care (Fin.snoc v b) ∧
      goal (Fin.snoc u b) ≠ goal (Fin.snoc v b))
    (fees : ∀ b : Bool, price (fun z => care (Fin.snoc z b)) (fun z => goal (Fin.snoc z b)) k) :
    price care goal (k+2) := by
  intro s h
  obtain ⟨b,t,save,sub⟩ := both care goal h depends separate
  have bound := fees b t sub
  omega
end PEqualNP.Outside.L_meta_9753.MaskedFork
