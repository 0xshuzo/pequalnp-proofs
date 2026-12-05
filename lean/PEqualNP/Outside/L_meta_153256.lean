import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153256 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961132610077934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩,
      ⟨.or, [6, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 9]⟩], 13⟩
  refine ⟨circuit, ?_, Nat.le_refl 8, ?_⟩
  · intro gate hgate
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [circuit]
    decide +kernel
