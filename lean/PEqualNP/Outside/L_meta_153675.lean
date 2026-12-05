import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153675

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_153675

theorem PEqualNP.Outside.L_meta_153675 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884621012787 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_153675.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153675.witness]
