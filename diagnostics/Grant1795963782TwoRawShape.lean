import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.TwoRawShape
abbrev P := Fin 20
abbrev X := P → Bool
def one (j : P) : X := fun i => decide (i = j)
def zero : X := fun _ => false

/-- The positive literals and any constant term form g. The other two flags
record whether the respective raw complement occurs in this OR cone. -/
structure Port where
  g : X → Bool
  left : Bool
  right : Bool

def eval (A : Port) (a b : P) (x : X) : Bool :=
  A.g x || (A.left && !(x a)) || (A.right && !(x b))

theorem both (A : Port) (a b : P) (dif : a ≠ b) (h : A.left=true) (k : A.right=true) :
    ∀ j, eval A a b (one j)=true := by
  intro j
  by_cases aj : a=j
  · have bj : b ≠ j := fun e => dif (aj.trans e.symm)
    simp [eval,one,bj,k]
  · simp [eval,one,aj,h]

theorem liveAtZero (A : Port) (a b : P) (h : A.left=true ∨ A.right=true) :
    eval A a b zero=true := by
  rcases h with h|h <;> simp [eval,zero,h]

/-- After identifying every OR-only cone, a single AND that sees both
distinct complemented inputs is either high at zero or agrees on every
singleton with an operand having no negative literals. -/
theorem oneProduct (A B : Port) (a b : P) (dif : a ≠ b)
    (useA : A.left=true ∨ B.left=true) (useB : A.right=true ∨ B.right=true) :
    (eval A a b zero && eval B a b zero) = true ∨
    (A.left=false ∧ A.right=false ∧ ∀ j,
      (eval A a b (one j) && eval B a b (one j)) = A.g (one j)) ∨
    (B.left=false ∧ B.right=false ∧ ∀ j,
      (eval A a b (one j) && eval B a b (one j)) = B.g (one j)) := by
  by_cases aa : A.left=true ∨ A.right=true
  · by_cases bb : B.left=true ∨ B.right=true
    · exact Or.inl (by simp [liveAtZero A a b aa,liveAtZero B a b bb])
    · have bl : B.left=false := by cases h : B.left <;> simp_all
      have br : B.right=false := by cases h : B.right <;> simp_all
      have al : A.left=true := useA.resolve_right (by simp [bl])
      have ar : A.right=true := useB.resolve_right (by simp [br])
      exact Or.inr (Or.inr ⟨bl,br,fun j => by simp [both A a b dif al ar j,eval,bl,br]⟩)
  · have al : A.left=false := by cases h : A.left <;> simp_all
    have ar : A.right=false := by cases h : A.right <;> simp_all
    have bl : B.left=true := useA.resolve_left (by simp [al])
    have br : B.right=true := useB.resolve_left (by simp [ar])
    exact Or.inr (Or.inl ⟨al,ar,fun j => by simp [both B a b dif bl br j,eval,al,ar]⟩)

def union (S : Finset P) (x : X) : Bool := decide (∃ j∈S, x j=true)
theorem singletonDetermines (S T : Finset P)
    (same : ∀ j, union S (one j) = union T (one j)) : S = T := by
  ext j
  simpa [union,one] using same j
end PEqualNP.Outside.L_meta_9838.TwoRawShape
