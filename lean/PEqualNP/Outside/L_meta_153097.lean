import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153097
open PEqualNP.CircuitLowerBounds

private def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩

private theorem fan : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153097



theorem PEqualNP.Outside.L_meta_153097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497853138708725759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_153097.circuit, PEqualNP.Outside.L_meta_153097.fan, by decide, by decide +kernel⟩
