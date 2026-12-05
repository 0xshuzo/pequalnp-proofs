import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24697_aux

open PEqualNP.UniformTemplate

private lemma foldl_step_append (n r m : ℕ) (prv : List ℕ) :
    ∀ (B : List Rule) (cur : List ℕ),
      ∃ tail : List ℕ,
        B.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur = cur ++ tail ∧
        tail.length = B.length
  | [], cur => ⟨[], by simp, rfl⟩
  | rl :: B, cur => by
    simp only [List.foldl_cons]
    obtain ⟨tail, hfold, hlen⟩ := foldl_step_append n r m prv B (cur ++ [evalRule n r m prv cur rl])
    refine ⟨evalRule n r m prv cur rl :: tail, ?_, by simp [hlen]⟩
    simpa [List.append_assoc] using hfold

private lemma round_length (n r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    (UniformTemplate.round n r m rules prv).length = rules.length := by
  unfold UniformTemplate.round
  obtain ⟨tail, hfold, hlen⟩ := foldl_step_append n r m prv rules []
  rw [hfold]; simpa using hlen

private lemma round_append_cons (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) :
    ∃ tail : List ℕ,
      UniformTemplate.round n r m (A ++ rl :: B) prv =
        UniformTemplate.round n r m A prv ++ [evalRule n r m prv (UniformTemplate.round n r m A prv) rl] ++ tail := by
  unfold UniformTemplate.round
  rw [List.foldl_append, List.foldl_cons]
  obtain ⟨tail, hfold, _⟩ :=
    foldl_step_append n r m prv B
      (A.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) [] ++
        [evalRule n r m prv (A.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) []) rl])
  exact ⟨tail, hfold⟩

private lemma getRel_append_left (l1 l2 : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ l1.length) :
    getRel (l1 ++ l2) i = getRel l1 i := by
  unfold getRel
  have hlt : i - 1 < l1.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private lemma getRel_append_cons_self (l1 l2 : List ℕ) (v : ℕ) :
    getRel (l1 ++ v :: l2) (l1.length + 1) = v := by
  unfold getRel
  simp [List.getD_eq_getElem?_getD]

lemma main_proof :
∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (i : ℕ),
  1 ≤ i → i ≤ A.length →
  let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.not i :: B)) prv;
  ∀ t : ℕ, t < n ^ r →
    Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 1)) t = !(Nat.testBit (PEqualNP.UniformTemplate.getRel s i) t) := by
  intro n r m A B prv i hi1 hi2 s t ht
  change Nat.testBit (getRel (UniformTemplate.round n r m (A ++ Rule.not i :: B) prv) (A.length + 1)) t =
    !(Nat.testBit (getRel (UniformTemplate.round n r m (A ++ Rule.not i :: B) prv) i) t)
  obtain ⟨tail, hEq⟩ := round_append_cons n r m A B (Rule.not i) prv
  have hlen : (UniformTemplate.round n r m A prv).length = A.length := round_length n r m A prv
  rw [hEq, List.append_assoc]
  rw [getRel_append_left (UniformTemplate.round n r m A prv) _ i hi1 (by omega)]
  rw [List.singleton_append, ← hlen, getRel_append_cons_self]
  simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_xor]

end PEqualNP.Outside.L_lib_24697_aux

theorem PEqualNP.Outside.L_lib_24697 :
∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (i : ℕ),
  1 ≤ i → i ≤ A.length →
  let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.not i :: B)) prv;
  ∀ t : ℕ, t < n ^ r →
    Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 1)) t = !(Nat.testBit (PEqualNP.UniformTemplate.getRel s i) t) :=
  PEqualNP.Outside.L_lib_24697_aux.main_proof
