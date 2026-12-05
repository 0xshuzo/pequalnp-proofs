import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144628_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144628_aux

theorem PEqualNP.Outside.L_meta_144628 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394674852088900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_144628_aux.C0, PEqualNP.Outside.L_meta_144628_aux.fan, by decide, by decide +kernel⟩
