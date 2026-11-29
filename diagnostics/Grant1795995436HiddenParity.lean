import PEqualNP.Defs

namespace PEqualNP.Outside.HiddenParity
open PEqualNP.ProofComplexity

/-- Each separator lies in the coordinate box of its two indexed obstructions,
except possibly on the pivot the ordinary residue is forbidden to read. -/
theorem price {V : Type} {n k : Nat} (pivot : V) (x : Fin n → V → Bool)
    (z : Fin n → Fin n → V → Bool) (T : Fin k → Clause V)
    (avoids : ∀ j l, l ∈ T j → l.1 ≠ pivot)
    (mixes : ∀ i j, i ≠ j → ∀ v, v ≠ pivot → z i j v = x i v ∨ z i j v = x j v)
    (separates : ∀ i j, i ≠ j → ∀ t, ClauseSat (z i j) (T t))
    (covers : ∀ i, ∃ t, ¬ClauseSat (x i) (T t)) : n ≤ k := by
  classical
  choose pick failure using covers
  have distinct : Function.Injective pick := by
    intro i j eq
    by_contra ne
    obtain ⟨l,hl,yes⟩ := separates i j ne (pick i)
    rcases mixes i j ne l.1 (avoids _ l hl) with a|b
    · exact failure i ⟨l,hl,a.symm.trans yes⟩
    · have hlj : l ∈ T (pick j) := eq ▸ hl
      exact failure j ⟨l,hlj,b.symm.trans yes⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick distinct

abbrev V := Fin 4 × Fin 3
def pivot : V := (0,0)
def row : Clause V := Finset.univ.image (fun j : Fin 3 => (((0 : Fin 4),j),true))
theorem isAxiom : row ∈ PHP 4 3 := Or.inl ⟨0,rfl⟩

def chart : Finset V := {(0,0),(1,0),(2,0),(3,0)}
def phase (a : V → Bool) : Bool := decide (Even (chart.filter (fun v => a v = true)).card)
def rowOK (a : V → Bool) : Bool := (a (0,0) || a (0,1) || a (0,2))
def badMask : Fin 4 → Nat := ![0,72,520,576]
def board (b : Nat) (v : V) : Bool := b.testBit (3*v.1.val+v.2.val)
def bad (i : Fin 4) := board (badMask i)
def goodMask : Fin 4 → Fin 4 → Nat := ![![1,9,9,65],
  ![9,1,9,65],
  ![9,9,1,513],
  ![65,65,513,1]]
def good (i j : Fin 4) := board (goodMask i j)
theorem badData : ∀ i, phase (bad i) = true ∧ rowOK (bad i) = false := by decide
theorem goodData : ∀ i j, i ≠ j → phase (good i j) = true ∧ rowOK (good i j) = true ∧
    ∀ v, v ≠ pivot → good i j v = bad i v ∨ good i j v = bad j v := by decide

theorem hiddenFour {k : Nat} (T : Fin k → Clause V)
    (avoids : ∀ j l, l ∈ T j → l.1 ≠ pivot)
    (represents : ∀ a, phase a = true → ((∀ j, ClauseSat a (T j)) ↔ rowOK a = true)) : 4 ≤ k := by
  apply price pivot bad good T avoids
  · exact fun i j h => (goodData i j h).2.2
  · intro i j ne
    obtain ⟨e,s,_⟩ := goodData i j ne
    exact (represents _ e).2 s
  · intro i
    classical
    by_contra! h
    have yes := (represents _ (badData i).1).1 h
    simp [ (badData i).2 ] at yes

end PEqualNP.Outside.HiddenParity
