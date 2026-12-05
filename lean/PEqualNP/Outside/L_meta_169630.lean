import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169630 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442502986777292480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 7]⟩,
      ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩
  refine ⟨circuit, ?_, (show 5 ≤ 6 from by decide), ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
