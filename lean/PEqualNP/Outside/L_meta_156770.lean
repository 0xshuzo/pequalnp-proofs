import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156770 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608349214746308720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 4]⟩,
      ⟨.not, [5]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [8, 7]⟩,
      ⟨.and, [10, 11]⟩], 12⟩
  refine ⟨circuit, ?_, Nat.le_refl 7, ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
