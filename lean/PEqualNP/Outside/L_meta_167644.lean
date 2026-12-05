import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167644 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084258154553803520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 1]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 5]⟩,
      ⟨.not, [2]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩
  refine ⟨circuit, ?_, (show 6 ≤ 8 from by decide), ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
