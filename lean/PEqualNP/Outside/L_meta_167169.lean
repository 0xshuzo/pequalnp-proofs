import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167169_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167169_aux

theorem PEqualNP.Outside.L_meta_167169 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688504380362850303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167169_aux.C0, PEqualNP.Outside.L_meta_167169_aux.fan, by decide, by decide +kernel⟩
