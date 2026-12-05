import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156038 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950366746112080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [6]⟩,
      ⟨.or, [8, 3]⟩, ⟨.and, [9, 7]⟩], 10⟩
  refine ⟨circuit, ?_, (show 5 ≤ 6 from by decide), ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
