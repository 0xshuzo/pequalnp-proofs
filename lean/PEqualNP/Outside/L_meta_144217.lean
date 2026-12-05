import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144217_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144217_aux

theorem PEqualNP.Outside.L_meta_144217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919056694140731392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_144217_aux.C0, PEqualNP.Outside.L_meta_144217_aux.fan, by decide, by decide +kernel⟩
