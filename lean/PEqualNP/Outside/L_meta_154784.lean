import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154784

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [11, 6]⟩], 12⟩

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

end PEqualNP.Outside.L_meta_154784

theorem PEqualNP.Outside.L_meta_154784 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948897016830492535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154784.wit, PEqualNP.Outside.L_meta_154784.fit, by decide, by decide +kernel⟩
