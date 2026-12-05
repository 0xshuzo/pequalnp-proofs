import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_170506_aux

private def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 5]⟩, ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_170506_aux

open PEqualNP.Outside.L_meta_170506_aux

theorem PEqualNP.Outside.L_meta_170506 :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432951799850729472 : ℕ).testBit (tableIndex x)) 7 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
