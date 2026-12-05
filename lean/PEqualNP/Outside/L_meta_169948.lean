import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169948 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432369939148483208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 0]⟩,
      ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
  refine ⟨circuit, ?_, (show 5 ≤ 7 from by decide), ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
