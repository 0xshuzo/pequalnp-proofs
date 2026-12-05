import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167836_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167836_aux

theorem PEqualNP.Outside.L_meta_167836 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172302608393370864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167836_aux.C0, PEqualNP.Outside.L_meta_167836_aux.fan, by decide, by decide +kernel⟩
