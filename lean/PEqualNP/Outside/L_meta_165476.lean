import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165476

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [11, 4]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_165476

theorem PEqualNP.Outside.L_meta_165476 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602943397888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165476.wit, PEqualNP.Outside.L_meta_165476.fit, by decide, by decide +kernel⟩
