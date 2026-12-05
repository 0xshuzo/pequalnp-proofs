import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24855_aux

open PEqualNP.UniformTemplate

lemma main_proof :
∀ (r n m : ℕ) (prv : List ℕ), 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.prev 8, PEqualNP.UniformTemplate.Rule.prev 7, PEqualNP.UniformTemplate.Rule.and 3 2, PEqualNP.UniformTemplate.Rule.and 4 1, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.not 7]
  let c : List ℕ := PEqualNP.UniformTemplate.round n r m T prv
  (∀ t : ℕ, t < n ^ r → Nat.testBit (PEqualNP.UniformTemplate.getRel prv 1) t = true) →
  ∀ t : ℕ, t < n ^ r →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel c 7) t = true ↔ Nat.testBit (PEqualNP.UniformTemplate.getRel prv 7) t = true) := by
  intro r n m prv hn T c hprv1 t ht
  simp only [c, T, UniformTemplate.round, List.foldl_cons, List.foldl_nil, List.nil_append,
    List.cons_append, evalRule, getRel, List.getD_eq_getElem?_getD, Nat.sub_self,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    ht, decide_true, Bool.true_xor]
  have h1 : Nat.testBit (getRel prv 1) t = true := hprv1 t ht
  unfold getRel at h1
  rw [List.getD_eq_getElem?_getD, Nat.sub_self] at h1
  simp [h1]


end PEqualNP.Outside.L_lib_24855_aux

theorem PEqualNP.Outside.L_lib_24855 :
∀ (r n m : ℕ) (prv : List ℕ), 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.prev 8, PEqualNP.UniformTemplate.Rule.prev 7, PEqualNP.UniformTemplate.Rule.and 3 2, PEqualNP.UniformTemplate.Rule.and 4 1, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.not 7]
  let c : List ℕ := PEqualNP.UniformTemplate.round n r m T prv
  (∀ t : ℕ, t < n ^ r → Nat.testBit (PEqualNP.UniformTemplate.getRel prv 1) t = true) →
  ∀ t : ℕ, t < n ^ r →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel c 7) t = true ↔ Nat.testBit (PEqualNP.UniformTemplate.getRel prv 7) t = true) :=
  PEqualNP.Outside.L_lib_24855_aux.main_proof
