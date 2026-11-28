import PEqualNP.Defs

namespace PEqualNP.Outside.MinorContraction9838

abbrev Table := Bool → Bool → Bool

/-- Changing the zero-row phase of every wire still permits an arbitrary
binary table at the gate. -/
def rephase (f : Table) (l r a b : Bool) : Bool :=
  f (a ^^ l) (b ^^ r) ^^ f l r

theorem rephase_zero (f : Table) (l r : Bool) : rephase f l r false false = false := by
  cases l <;> cases r <;> simp [rephase]

theorem rephase_eval (f : Table) (l r a b : Bool) :
    rephase f l r (a ^^ l) (b ^^ r) = (f a b ^^ f l r) := by
  cases l <;> cases r <;> cases a <;> cases b <;> rfl

inductive Link
  | pass (n : Nat)
  | gate (l r : Nat)

def choose (l r : Nat) : Link :=
  if l=0 then .pass r else if r=0 ∨ l=r then .pass l else .gate l r

def run {X : Type} (w : Nat → X → Bool) (g : Table) (t : Link) (x : X) : Bool :=
  match t with
  | .pass i => w i x
  | .gate i j => g (w i x) (w j x)

/-- The compact circuit may forward a single signal directly, even when the
old restricted unary table was identically false.  Its per-wire enable bit
absorbs this difference at all subsequent physical readers simultaneously. -/
theorem foldStep {X : Type} (w : Nat → X → Bool) (zero : ∀ x, w 0 x=false)
    (l r : Nat) (el er : Bool) (f : Table) (norm : f false false=false) :
    ∃ e : Bool, ∃ g : Table, g false false=false ∧ ∀ x,
      f (el && w l x) (er && w r x) = (e && run w g (choose l r) x) := by
  by_cases hl : l=0
  · subst l
    refine ⟨f false er,fun _ _ => false,rfl,?_⟩
    intro x
    simp only [choose,if_pos rfl,run,zero x,Bool.and_false]
    cases er <;> cases h : w r x <;> simp [h,norm]
  · by_cases hr : r=0
    · subst r
      refine ⟨f el false,fun _ _ => false,rfl,?_⟩
      intro x
      simp only [choose,if_neg hl,if_pos (Or.inl rfl),run,zero x,Bool.and_false]
      cases el <;> cases h : w l x <;> simp [h,norm]
    · by_cases eq : l=r
      · subst r
        refine ⟨f el er,fun _ _ => false,rfl,?_⟩
        intro x
        simp only [choose,if_neg hl,if_pos (Or.inr rfl),run]
        cases h : w l x <;> simp [h,norm]
      · refine ⟨true,fun a b => f (el && a) (er && b),by simpa using norm,?_⟩
        intro x
        simp [choose,hl,hr,eq,run]

end PEqualNP.Outside.MinorContraction9838
