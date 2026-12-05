import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159914

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [5, 9]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.not, [11]⟩], 12⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem fit : PEqualNP.MetaComplexity.FanInTwo wit := by
  have legal : wit.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_159914

theorem PEqualNP.Outside.L_meta_159914 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68399467312709631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159914.wit, PEqualNP.Outside.L_meta_159914.fit, by decide, by decide +kernel⟩
