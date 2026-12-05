import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145251_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145251_aux

theorem PEqualNP.Outside.L_meta_145251 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26741218020884735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_145251_aux.C0, PEqualNP.Outside.L_meta_145251_aux.fan, by decide, by decide +kernel⟩
