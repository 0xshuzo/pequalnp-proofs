import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167126_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167126_aux

theorem PEqualNP.Outside.L_meta_167126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071705198796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167126_aux.C0, PEqualNP.Outside.L_meta_167126_aux.fan, by decide, by decide +kernel⟩
