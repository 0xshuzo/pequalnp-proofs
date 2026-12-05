import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161248_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161248_aux

theorem PEqualNP.Outside.L_meta_161248 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483949854880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_161248_aux.C0, PEqualNP.Outside.L_meta_161248_aux.fan, by decide, by decide +kernel⟩
