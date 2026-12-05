import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154263

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 5]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.or, [8, 9]⟩], 10⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem size0 : C0.size ≤ 5 := by decide

theorem ev0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = ((6187195872184718677 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_154263

theorem PEqualNP.Outside.L_meta_154263 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6187195872184718677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154263.C0, PEqualNP.Outside.L_meta_154263.ok0,
    PEqualNP.Outside.L_meta_154263.size0, PEqualNP.Outside.L_meta_154263.ev0⟩
