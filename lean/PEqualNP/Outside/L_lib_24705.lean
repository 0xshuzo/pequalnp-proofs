import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24705_aux

open PEqualNP.UniformTemplate

private lemma maskOf_aux_lt (p : ℕ → Bool) :
    ∀ N : ℕ, (List.range N).foldl (fun acc k => if p k then acc ||| (1 <<< k) else acc) 0 < 2 ^ N
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := maskOf_aux_lt p N
    have hpow : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : 1 <<< N < 2 ^ (N + 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact hpow
    split_ifs
    · exact Nat.or_lt_two_pow (Nat.lt_trans ih hpow) h1
    · exact Nat.lt_trans ih hpow

private lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N :=
  maskOf_aux_lt p N

private lemma getRel_lt_of_forall {l : List ℕ} {B : ℕ} (hB : 0 < B) (hl : ∀ x ∈ l, x < B) (i : ℕ) :
    getRel l i < B := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i - 1]? with
  | none => simpa using hB
  | some v => exact hl v (List.mem_of_getElem? h)

private lemma evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) (hcur : ∀ x ∈ cur, x < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hpos : 0 < 2 ^ (n ^ r) := Nat.two_pow_pos _
  cases rl with
  | E a b => exact maskOf_lt (n ^ r) _
  | eq a b => exact maskOf_lt (n ^ r) _
  | lt a b => exact maskOf_lt (n ^ r) _
  | and i k =>
    exact Nat.and_lt_two_pow _ (getRel_lt_of_forall hpos hcur k)
  | or i k =>
    exact Nat.or_lt_two_pow (getRel_lt_of_forall hpos hcur i) (getRel_lt_of_forall hpos hcur k)
  | not i =>
    exact Nat.xor_lt_two_pow (by omega) (getRel_lt_of_forall hpos hcur i)
  | ex a i => exact maskOf_lt (n ^ r) _
  | prev i => exact getRel_lt_of_forall hpos hprv i

private lemma foldl_round_lt (n r m : ℕ) (prv : List ℕ) (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (rules : List Rule) (cur : List ℕ),
      (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur, x < 2 ^ (n ^ r)
  | [], cur, hcur => hcur
  | rl :: rs, cur, hcur => by
    simp only [List.foldl_cons]
    apply foldl_round_lt n r m prv hprv rs (cur ++ [evalRule n r m prv cur rl])
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hcur x hx
    · exact evalRule_lt n r m prv cur rl hprv hcur

private lemma round_lt (n r m : ℕ) (rules : List Rule) (prv : List ℕ)
    (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ x ∈ UniformTemplate.round n r m rules prv, x < 2 ^ (n ^ r) :=
  foldl_round_lt n r m prv hprv rules [] (by simp)

private lemma iter_lt (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ),
      (∀ x ∈ s, x < 2 ^ (n ^ r)) →
      ∀ x ∈ iter n r m rules k s, x < 2 ^ (n ^ r)
  | 0, s, hs => hs
  | k + 1, s, hs => iter_lt n r m rules k (UniformTemplate.round n r m rules s) (round_lt n r m rules s hs)

private lemma init_lt (n r : ℕ) (rules : List Rule) :
    ∀ x ∈ (rules.map fun _ => 0), x < 2 ^ (n ^ r) := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨_, _, rfl⟩
  exact Nat.two_pow_pos _

private lemma eq_two_pow_sub_one_iff {x N : ℕ} (hx : x < 2 ^ N) :
    x = 2 ^ N - 1 ↔ ∀ t : ℕ, t < N → Nat.testBit x t = true := by
  constructor
  · intro heq t ht
    rw [heq, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, hall t ht]
    · have hle : 2 ^ N ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      have hfalse : Nat.testBit x t = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx hle)
      simp [ht, hfalse]

lemma main_proof :
∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  (PEqualNP.UniformTemplate.answer n r m rules = true ↔
    ∀ t : ℕ, t < n ^ r →
      Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)) rules.length) t = true) := by
  intro n r m rules
  have hlt : getRel (iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)) rules.length < 2 ^ (n ^ r) :=
    getRel_lt_of_forall (Nat.two_pow_pos _) (iter_lt n r m rules (rules.length * n ^ r) _ (init_lt n r rules)) rules.length
  unfold answer
  simp only [beq_iff_eq]
  exact eq_two_pow_sub_one_iff hlt

end PEqualNP.Outside.L_lib_24705_aux

theorem PEqualNP.Outside.L_lib_24705 :
∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  (PEqualNP.UniformTemplate.answer n r m rules = true ↔
    ∀ t : ℕ, t < n ^ r →
      Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)) rules.length) t = true) :=
  PEqualNP.Outside.L_lib_24705_aux.main_proof
