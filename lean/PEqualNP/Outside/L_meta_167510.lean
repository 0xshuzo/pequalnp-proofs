import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167510_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167510_aux

theorem PEqualNP.Outside.L_meta_167510 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365880162080312524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167510_aux.C0, PEqualNP.Outside.L_meta_167510_aux.fan, by decide, by decide +kernel⟩
