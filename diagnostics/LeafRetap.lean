import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.LeafRetap

def selectBit (d0 d1 v : Bool) := if v then d1 else d0

theorem andTable (x y h a d0 d1 : Bool)
    (one : selectBit d0 d1 a = (h || y)) (zero : d0 = h)
    (phase : (y = true → a = true) ∨ (d0 = true → d1 = true)) :
    selectBit d0 d1 (x && y) = (h || (x && y)) := by
  cases x <;> cases y <;> cases h <;> cases a <;> cases d0 <;> cases d1 <;>
    simp_all [selectBit]

/-- A single AND reader of a leaf may be retapped to its literal neighbor.
    The suffix may be signed when the earlier partner is monotone along the
    neighbor, or the partner may be signed when the suffix is monotone. -/
theorem andRetap {Z : Type} (a y h : Z → Bool) (D : Z → Bool → Bool)
    (base : Z) (yb : y base = true) (hb : h base = false)
    (correct : ∀ z x, D z (x && a z) = (h z || (x && y z)))
    (phase : (∀ z, y z = true → a base = true → a z = true) ∨
        (∀ z, D z false = true → D z true = true)) :
    ∀ z x, D z (x && y z) = (h z || (x && y z)) := by
  have ab : a base = true := by
    have low := correct base false
    have high := correct base true
    cases eq : a base <;> simp_all
  intro z x
  have h0 := correct z false
  have h1 := correct z true
  have z0 : D z false = h z := by simpa using h0
  have z1 : selectBit (D z false) (D z true) (a z) = (h z || y z) := by
    cases e : a z <;> simpa [selectBit,e] using h1
  have branch : (y z = true → a z = true) ∨ (D z false = true → D z true = true) := by
    rcases phase with hp|hs
    · exact Or.inl (fun hy => hp z hy ab)
    · exact Or.inr (hs z)
  have result := andTable x (y z) (h z) (a z) (D z false) (D z true) z1 z0 branch
  cases v : (x && y z) <;> simpa [selectBit,v] using result

theorem orTable (x y t g a d0 d1 : Bool)
    (one : d1 = (g || (y && t) || y))
    (zero : selectBit d0 d1 a = (g || (y && t)))
    (phase : (a = true → t = false → g = true) ∨ (d0 = true → d1 = true)) :
    (selectBit d0 d1 (x || t) ≠ (g || (y && (x || t)))) ↔
      x=false ∧ t=false ∧ g=true ∧ a=true ∧ d0=false := by
  cases x <;> cases y <;> cases t <;> cases g <;> cases a <;> cases d0 <;> cases d1 <;>
    simp_all [selectBit]

theorem orRetap {Z : Type} (a y t g : Z → Bool) (D : Z → Bool → Bool)
    (turnOn : Z → Z) (ny : ∀z, y (turnOn z)=true)
    (nt : ∀z, t (turnOn z)=t z) (ng : ∀z, g (turnOn z)=g z)
    (correct : ∀ z x, D z (x || a z) = (g z || (y z && (x || t z))))
    (phase : (∀z, a z=true → a (turnOn z)=true) ∨
        (∀ z, D z false = true → D z true = true)) (z : Z) (x : Bool) :
    D z (x || t z) ≠ (g z || (y z && (x || t z))) ↔
      x=false ∧ t z=false ∧ g z=true ∧ a z=true ∧ D z false=false := by
  have h0 := correct z false
  have h1 := correct z true
  have low : selectBit (D z false) (D z true) (a z) = (g z || (y z && t z)) := by
    cases e : a z <;> simpa [selectBit,e] using h0
  have high : D z true = (g z || (y z && t z) || y z) := by
    cases ey : y z <;> cases eg : g z <;> simp_all
  have side : (a z = true → t z = false → g z = true) ∨ (D z false = true → D z true = true) := by
    rcases phase with hp|hs
    · left
      intro ha ht
      have l := correct (turnOn z) false
      have r := correct (turnOn z) true
      have eq := hp z ha
      cases e : g z <;> simp_all
    · exact Or.inr (hs z)
  have res := orTable x (y z) (t z) (g z) (a z) (D z false) (D z true) high low side
  cases e : (x || t z) <;> simpa [selectBit,e] using res
end PEqualNP.Outside.L_meta_9806.LeafRetap
