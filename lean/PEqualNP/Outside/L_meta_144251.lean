import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144251_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144251_aux

theorem PEqualNP.Outside.L_meta_144251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71870672782972415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_144251_aux.C0, PEqualNP.Outside.L_meta_144251_aux.fan, by decide, by decide +kernel⟩
