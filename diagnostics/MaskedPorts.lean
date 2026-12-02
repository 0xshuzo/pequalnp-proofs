import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18539.MaskedPorts
open PEqualNP.MetaComplexity.NestedCover PEqualNP.CircuitLowerBounds
def port (p : Fin n) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (i : Bool) :=
  if i then xor (x p) (f x) else x p

def decoder : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.and,[0,1]⟩,⟨.not,[3]⟩,⟨.and,[2,4]⟩],5⟩

theorem decoded (p : Fin n) (f : (Fin n → Bool) → Bool) (x) :
    decoder.eval [port p f x false,port p f x true]=f x := by
  cases h:x p <;> cases k:f x <;> simp [port,h,k] <;> decide

theorem noNegativeMatching (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : ∃ a b,G.Adj a b) (p : Fin n) :
    ¬∃ X : Finset Bool,
      (∀ x i, i∈X → port p (graphFun G ∅) x i=true → graphFun G ∅ x=true) ∧
      (∀ x,∃ y, graphFun G ∅ y=false ∧
        ∀ i, i∉X → port p (graphFun G ∅) x i=port p (graphFun G ∅) y i) := by
  let f := graphFun G ∅
  have eq (x : Fin n → Bool) : f x=true ↔ ∃ a b,G.Adj a b ∧ x a=true ∧ x b=true := by simp [f,graphFun]
  let single (a : Fin n) := decide (a=p)
  have no : f single=false := by
    apply Bool.eq_false_iff.mpr
    rw [eq]
    rintro ⟨a,b,ab,ha,hb⟩
    have a1 : a=p := of_decide_eq_true ha
    have b1 : b=p := of_decide_eq_true hb
    exact G.loopless p (a1 ▸ b1 ▸ ab)
  obtain ⟨a,b,ab⟩ := e
  let top (_ : Fin n) := true
  have yes : f top=true := (eq top).2 ⟨a,b,ab,rfl,rfl⟩
  rintro ⟨X,safe,rep⟩
  change ∀ x i,i∈X → port p f x i=true → f x=true at safe
  change ∀ x,∃ y, f y=false ∧ ∀ i,i∉X → port p f x i=port p f y i at rep
  have empty (i : Bool) : i∉X := by
    intro hi
    have h := safe single i hi (by cases i <;> simp [port,single,no])
    rw [no] at h
    contradiction
  obtain ⟨y,hy,matchY⟩ := rep top
  have h0 := matchY false (empty false)
  have h1 := matchY true (empty true)
  cases v:y p <;> simp [port,yes,hy,top,v] at h0 h1
end PEqualNP.Outside.L_meta_18539.MaskedPorts
