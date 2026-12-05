import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170912 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348813886062640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 7]⟩,
      ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩
  refine ⟨circuit, ?_, (show 5 ≤ 8 from by decide), ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
