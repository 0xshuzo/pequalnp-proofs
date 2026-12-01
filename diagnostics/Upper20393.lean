import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20393_partial

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [5, 14]⟩,
  ⟨.or, [1, 14]⟩,
  ⟨.or, [4, 10]⟩,
  ⟨.or, [9, 4]⟩,
  ⟨.or, [6, 15]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [3, 13]⟩,
  ⟨.or, [0, 11]⟩,
  ⟨.or, [2, 12]⟩,
  ⟨.or, [10, 20]⟩,
  ⟨.and, [20, 22]⟩,
  ⟨.or, [17, 23]⟩,
  ⟨.or, [25, 1]⟩,
  ⟨.or, [23, 18]⟩,
  ⟨.or, [19, 22]⟩,
  ⟨.and, [27, 30]⟩,
  ⟨.or, [21, 29]⟩,
  ⟨.or, [25, 19]⟩,
  ⟨.and, [33, 16]⟩,
  ⟨.and, [21, 28]⟩,
  ⟨.and, [32, 24]⟩,
  ⟨.or, [35, 36]⟩,
  ⟨.or, [34, 37]⟩,
  ⟨.or, [26, 38]⟩,
  ⟨.or, [39, 31]⟩], 40⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_20393_partial

theorem PEqualNP.Outside.L_meta_20393_partial.verifiedUpper : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (10691974706225816370 : ℕ).testBit (8 * u.val + v.val)) 25 :=
  ⟨PEqualNP.Outside.L_meta_20393_partial.witness, PEqualNP.Outside.L_meta_20393_partial.monoTwoB_sound _ (by decide +kernel), by decide, by decide +kernel⟩
