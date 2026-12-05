import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167088 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3391121524182200079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩,
      ⟨.and, [8, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 10]⟩], 11⟩
  refine ⟨circuit, ?_, (show 6 ≤ 7 from by decide), ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
