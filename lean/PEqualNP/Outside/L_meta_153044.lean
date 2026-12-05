import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082077277408256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 6]⟩], 10⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp [C, PEqualNP.CircuitLowerBounds.Circuit.size]
  · decide
