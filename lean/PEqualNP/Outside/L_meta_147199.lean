import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147199 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846283520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 5]⟩], 12⟩
  refine ⟨circuit, ?_, by decide, by decide +kernel⟩
  intro gate member
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [PEqualNP.MetaComplexity.FanInTwo]
