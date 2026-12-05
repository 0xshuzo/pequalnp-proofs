import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143523_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143523_aux

theorem PEqualNP.Outside.L_meta_143523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063189014033244160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143523_aux.C0, PEqualNP.Outside.L_meta_143523_aux.fan, by decide, by decide +kernel⟩
