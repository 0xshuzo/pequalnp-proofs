import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145235_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145235_aux

theorem PEqualNP.Outside.L_meta_145235 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57646071807790284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_145235_aux.C0, PEqualNP.Outside.L_meta_145235_aux.fan, by decide, by decide +kernel⟩
