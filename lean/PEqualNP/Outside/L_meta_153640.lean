import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153640_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153640_aux

theorem PEqualNP.Outside.L_meta_153640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446593955153593412 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_153640_aux.C0, PEqualNP.Outside.L_meta_153640_aux.fan, by decide, by decide +kernel⟩
