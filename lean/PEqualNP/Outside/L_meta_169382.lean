import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169382_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [12, 2]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169382_aux

theorem PEqualNP.Outside.L_meta_169382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521892971672306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_169382_aux.C0, PEqualNP.Outside.L_meta_169382_aux.fan, by decide, by decide +kernel⟩
