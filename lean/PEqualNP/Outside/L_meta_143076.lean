import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143076_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143076_aux

theorem PEqualNP.Outside.L_meta_143076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432081677410308095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_143076_aux.C0, PEqualNP.Outside.L_meta_143076_aux.fan, by decide, by decide +kernel⟩
