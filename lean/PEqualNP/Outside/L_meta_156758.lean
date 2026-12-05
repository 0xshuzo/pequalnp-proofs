import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156758 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689560749044137983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 4]⟩,
      ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩
  refine ⟨circuit, ?_, (show 5 ≤ 7 from by decide), ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
