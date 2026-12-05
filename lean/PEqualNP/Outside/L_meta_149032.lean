import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149032_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149032_aux

theorem PEqualNP.Outside.L_meta_149032 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858559311052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_149032_aux.C0, PEqualNP.Outside.L_meta_149032_aux.fan, by decide, by decide +kernel⟩
