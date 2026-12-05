import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159203 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71494644101021696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 2]⟩,
      ⟨.and, [4, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩], 11⟩
  refine ⟨circuit, ?_, Nat.le_refl 6, ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
