import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164931_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164931_aux

theorem PEqualNP.Outside.L_meta_164931 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8070732004808785919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_164931_aux.C0, PEqualNP.Outside.L_meta_164931_aux.fan, by decide, by decide +kernel⟩
