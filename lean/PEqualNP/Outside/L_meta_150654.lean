import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150654

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150654

theorem PEqualNP.Outside.L_meta_150654 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280375465135308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150654.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150654.witness]
