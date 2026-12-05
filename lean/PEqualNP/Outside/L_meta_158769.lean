import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158769

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [9, 7]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [12, 9]⟩], 13⟩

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

end PEqualNP.Outside.L_meta_158769

theorem PEqualNP.Outside.L_meta_158769 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953138364415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_158769.wit, PEqualNP.Outside.L_meta_158769.fit, by decide, by decide +kernel⟩
