import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145222_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145222_aux

theorem PEqualNP.Outside.L_meta_145222 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14915938461998386944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_145222_aux.C0, PEqualNP.Outside.L_meta_145222_aux.fan, by decide, by decide +kernel⟩
