import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152036 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613085796927709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 0]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 6]⟩,
      ⟨.not, [3]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 8]⟩], 11⟩
  refine ⟨circuit, ?_, Nat.le_refl 6, ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
