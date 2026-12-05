import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158282_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158282_aux

theorem PEqualNP.Outside.L_meta_158282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035472220931 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158282_aux.witness, PEqualNP.Outside.L_meta_158282_aux.basis, by decide, ?_⟩
  decide +kernel
