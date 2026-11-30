import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177_FanoCut
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev I := Fin 7
def boards : I → Nat := ![921600,393345,917760,786435,525330,599040,270465]
def a : I → I := ![0,0,0,1,1,2,2]
def b : I → I := ![1,3,5,3,4,3,4]
def c : I → I := ![2,4,6,5,6,6,5]
def joint (i : I) : Nat := boards (a i) ^^^ boards (b i) ^^^ boards (c i)
theorem fano : ∀ color : I → Bool, ∃ i : I,
    color (a i) = color (b i) ∧ color (a i) = color (c i) := by decide +kernel

theorem twoFlat {P Q : Nat → Prop}
    (pa : ∀ u v w, P u → P v → P w → P (u ^^^ v ^^^ w))
    (qa : ∀ u v w, Q u → Q v → Q w → Q (u ^^^ v ^^^ w))
    (avoidP : ∀ i, ¬ P (joint i)) (avoidQ : ∀ i, ¬ Q (joint i)) :
    ¬ (∀ i, P (boards i) ∨ Q (boards i)) := by
  classical
  intro cover
  let color : I → Bool := fun i => decide (P (boards i))
  obtain ⟨i,ab,ac⟩ := fano color
  by_cases h : color (a i) = true
  · have h1 : P (boards (a i)) := of_decide_eq_true h
    have h2 : P (boards (b i)) := of_decide_eq_true (ab.symm.trans h)
    have h3 : P (boards (c i)) := of_decide_eq_true (ac.symm.trans h)
    exact avoidP i (pa _ _ _ h1 h2 h3)
  · have hq (j : I) (eq : color j = color (a i)) : Q (boards j) := by
      apply (cover j).resolve_left
      intro pj
      exact h (eq.symm.trans (decide_eq_true pj))
    exact avoidQ i (qa _ _ _ (hq _ rfl) (hq _ ab.symm) (hq _ ac.symm))

def cell (x : Nat) (p : Fin 5) (h : Fin 4) : Bool := x.testBit (4*p.val+h.val)
theorem reaches : ∀ i : I, ∀ p q : Fin 5, ∀ h : Fin 4,
    cell (boards i) p h = true → cell (boards i) q h = true → p=q := by decide +kernel
theorem demand : ∀ i : I, ∀ p : Fin 5, ∃ h : Fin 4, cell (joint i) p h = true := by decide +kernel
theorem collisions : ∀ i : I, ∀ p q : Fin 5, ∀ h : Fin 4, 2 ≤ h.val →
    cell (joint i) p h = true → cell (joint i) q h = true → p=q := by decide +kernel
end PEqualNP.Outside.L_pcx_177_FanoCut
