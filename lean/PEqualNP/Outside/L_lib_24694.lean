import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24694_aux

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

private lemma testBit_maskOf_aux (p : ℕ → Bool) :
    ∀ (N t : ℕ),
      Nat.testBit ((List.range N).foldl (fun acc k => if p k then acc ||| (1 <<< k) else acc) 0) t =
        (decide (t < N) && p t)
  | 0, t => by simp
  | N + 1, t => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := testBit_maskOf_aux p N t
    by_cases hp : p N = true
    · simp only [hp, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases ht : t < N
      · have hlt2 : t < N + 1 := by omega
        have hge : ¬ (N ≤ t) := by omega
        simp [ht, hlt2, hge]
      · by_cases heq : t = N
        · subst heq
          simp [hp]
        · have hlt2 : ¬ (t < N + 1) := by omega
          have hsub : t - N ≠ 0 := by omega
          have htb : Nat.testBit 1 (t - N) = false := by
            exact Bool.eq_false_iff.mpr (fun h => hsub (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
          simp [ht, hlt2, htb]
    · have hpf : p N = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases ht : t < N
      · have hlt2 : t < N + 1 := by omega
        simp [ht, hlt2]
      · by_cases heq : t = N
        · subst heq; simp [hpf]
        · have hlt2 : ¬ (t < N + 1) := by omega
          simp [ht, hlt2]

private lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) :=
  testBit_maskOf_aux p N t

lemma main_proof :
∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (a b : ℕ),
  let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.lt a b :: B)) prv;
  ∀ t : ℕ, Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 1)) t =
    (decide (t < n ^ r) && decide (PEqualNP.UniformTemplate.dig n t a < PEqualNP.UniformTemplate.dig n t b)) := by
  intro n r m A B prv a b s t
  change Nat.testBit (getRel (UniformTemplate.round n r m (A ++ Rule.lt a b :: B) prv) (A.length + 1)) t = _
  obtain ⟨tail, hEq⟩ := round_append_cons n r m A B (Rule.lt a b) prv
  have hlen : (UniformTemplate.round n r m A prv).length = A.length := round_length n r m A prv
  rw [hEq, List.append_assoc, List.singleton_append, ← hlen, getRel_append_cons_self]
  exact testBit_maskOf (n ^ r) (fun t => decide (dig n t a < dig n t b)) t

end PEqualNP.Outside.L_lib_24694_aux

theorem PEqualNP.Outside.L_lib_24694 :
∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (a b : ℕ),
  let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.lt a b :: B)) prv;
  ∀ t : ℕ, Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 1)) t =
    (decide (t < n ^ r) && decide (PEqualNP.UniformTemplate.dig n t a < PEqualNP.UniformTemplate.dig n t b)) :=
  PEqualNP.Outside.L_lib_24694_aux.main_proof
