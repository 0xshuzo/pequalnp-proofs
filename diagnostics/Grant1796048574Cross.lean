import PEqualNP.Defs

namespace LocalCross8953
def L (s z : Fin 16) := z.val &&& s.val
def R (s z : Fin 16) := z.val &&& (15 ^^^ s.val)
def middle (z : Fin 16) :=
  (z.val.testBit 0 && z.val.testBit 1) || (z.val.testBit 1 && z.val.testBit 2) ||
    (z.val.testBit 2 && z.val.testBit 3)

theorem crossed : ∀ s : Fin 16, s≠0 → s≠15 → ∀ bit : Bool, ∃ p q z : Fin 16,
    middle p = bit ∧ middle q = bit ∧ middle z ≠ bit ∧ L s z = L s p ∧ R s z = R s q := by
  decide +kernel

theorem noSeparatedRoot (s : Fin 16) (hs : s≠0) (hs' : s≠15) (bit : Bool)
    (left right : Nat → Prop) :
    ¬ (∀ z : Fin 16, middle z = bit ↔ left (L s z) ∧ right (R s z)) := by
  intro h
  obtain ⟨p,q,z,hp,hq,hz,hl,hr⟩ := crossed s hs hs' bit
  apply hz
  apply (h z).mpr
  rw [hl,hr]
  exact ⟨((h p).mp hp).1,((h q).mp hq).2⟩

def repair (u v a b c d w : Bool) := w || (u && v) || (u && (a || b)) || (v && (c || d))

theorem restrictPath (z : Fin 16) : repair (z.val.testBit 1) (z.val.testBit 2)
    (z.val.testBit 0) false (z.val.testBit 3) false false = middle z := by
  revert z
  decide +kernel

end LocalCross8953
