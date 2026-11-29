import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19060
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def encoder : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [25, 26]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [28, 29]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [31, 32]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [34, 35]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [37, 38]⟩,
    ⟨.or, [21, 27]⟩,
    ⟨.or, [18, 24]⟩,
    ⟨.or, [24, 27]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [33, 39]⟩,
    ⟨.or, [30, 36]⟩,
    ⟨.or, [36, 39]⟩,
    ⟨.or, [30, 33]⟩], 0⟩

theorem encoderFit : Monotone2 encoder := by
  intro g hg
  have h : encoder.gates.all (fun z => (match z.op with | .or => true | _ => false) && decide (z.inputs.length ≤ 2)) = true := by decide +kernel
  have he := List.all_eq_true.mp h g hg
  rcases g with ⟨op, ins⟩
  cases op <;> simp_all [Set.mem_insert_iff, Set.mem_singleton_iff]

def obs (v : Fin 4) (z : Bool) : ℕ := (if z then [40, 42, 44, 46] else [41, 43, 45, 47] : List ℕ).getD v.val 0

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 32 ∧ ∀ v : Fin 4, (∃ w : ℕ, ∀ p : Fin 16, (C.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD w false = Nat.testBit p.val v.val) ∧ (∃ w : ℕ, ∀ p : Fin 16, (C.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD w false = !(Nat.testBit p.val v.val)) := by
  refine ⟨encoder, encoderFit, by decide, fun v => ?_⟩
  have e0 : ∀ v : Fin 4, ∀ p : Fin 16, (encoder.wires (List.ofFn (fun q : Fin 16 => decide (q=p)))).getD (obs v true) false = Nat.testBit p.val v.val := by decide +kernel
  have e1 : ∀ v : Fin 4, ∀ p : Fin 16, (encoder.wires (List.ofFn (fun q : Fin 16 => decide (q=p)))).getD (obs v false) false = !(Nat.testBit p.val v.val) := by decide +kernel
  exact ⟨⟨obs v true,e0 v⟩,⟨obs v false,e1 v⟩⟩
end PEqualNP.Outside.L_meta_19060
