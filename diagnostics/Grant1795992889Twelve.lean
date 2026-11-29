import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_86115.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
theorem checked : Monotone2 witness ∧ witness.size=12 ∧ ∀ x, witness.eval (List.ofFn x) = (fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 3974162560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) x := by decide +kernel
end PEqualNP.Outside.L_meta_86115.Control
