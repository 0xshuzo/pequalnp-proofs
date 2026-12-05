import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167578_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167578_aux

theorem PEqualNP.Outside.L_meta_167578 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (218150833647716103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167578_aux.C0, PEqualNP.Outside.L_meta_167578_aux.fan, by decide, by decide +kernel⟩
