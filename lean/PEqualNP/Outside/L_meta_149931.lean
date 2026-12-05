import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149931_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149931_aux

theorem PEqualNP.Outside.L_meta_149931 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070283604940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_149931_aux.C0, PEqualNP.Outside.L_meta_149931_aux.fan, by decide, by decide +kernel⟩
