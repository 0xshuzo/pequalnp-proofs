import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152506 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432332551751204864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩,
      ⟨.and, [3, 4]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 8]⟩], 11⟩
  refine ⟨circuit, ?_, Nat.le_refl 6, ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
