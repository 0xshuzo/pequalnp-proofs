import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152393_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152393_aux

theorem PEqualNP.Outside.L_meta_152393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278211840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152393_aux.C0, PEqualNP.Outside.L_meta_152393_aux.fan, by decide, by decide +kernel⟩
