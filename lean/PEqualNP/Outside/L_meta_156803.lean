import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156803 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899584102265072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 5]⟩,
      ⟨.or, [8, 2]⟩], 9⟩
  refine ⟨circuit, ?_, (show 4 ≤ 7 from by decide), ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
