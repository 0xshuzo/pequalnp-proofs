import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167346_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167346_aux

theorem PEqualNP.Outside.L_meta_167346 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058058718085120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167346_aux.C0, PEqualNP.Outside.L_meta_167346_aux.fan, by decide, by decide +kernel⟩
