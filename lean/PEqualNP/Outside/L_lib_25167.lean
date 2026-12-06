import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25167

open PEqualNP.UniformTemplate


lemma maskOf_testBit (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : N = i
      · subst h; simp [hp]
      · have : (i < N + 1) ↔ (i < N) := by omega
        simp [h, this]
    · rw [if_neg hp, ih]
      by_cases h : N = i
      · subst h; simp [hp]
      · have : (i < N + 1) ↔ (i < N) := by omega
        simp [this]

def T (h : ℕ) : ℕ := h * (h - 1) / 2

lemma T_succ (h : ℕ) : T (h + 1) = T h + h := by
  unfold T
  have : (h + 1) * (h + 1 - 1) = h * (h - 1) + h * 2 := by
    cases h with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

lemma T_mono : Monotone T :=
  monotone_nat_of_le_succ (fun n => by rw [T_succ]; omega)

lemma T_inj (h l h' l' : ℕ) (a : l < h) (b : l' < h') (e : T h + l = T h' + l') :
    h = h' ∧ l = l' := by
  rcases lt_trichotomy h h' with c | c | c
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega
  · subst c; omega
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega


def tup (n r t : ℕ) (h : t < n ^ r) : Fin r → Fin n := finFunctionFinEquiv.symm ⟨t, h⟩

lemma dig_tup (n r t : ℕ) (h : t < n ^ r) (a : ℕ) (ha : a - 1 < r) :
    dig n t a = (tup n r t h ⟨a - 1, ha⟩).val := rfl

lemma setDig_tup (n r t : ℕ) (h : t < n ^ r) (a : ℕ) (ha : a - 1 < r) (v : Fin n) :
    setDig n t a v.val =
      (finFunctionFinEquiv (Function.update (tup n r t h) ⟨a - 1, ha⟩ v)).val := by
  have ht : (finFunctionFinEquiv (tup n r t h)).val = t := by
    unfold tup; rw [Equiv.apply_symm_apply]
  have key : ∀ f : Fin r → Fin n, (finFunctionFinEquiv f).val =
      (∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r), (f i).val * n ^ i.val)
        + (f ⟨a - 1, ha⟩).val * n ^ (a - 1) := by
    intro f
    rw [finFunctionFinEquiv_apply]
    exact (Finset.sum_erase_add Finset.univ (fun i : Fin r => (f i).val * n ^ i.val)
      (Finset.mem_univ (⟨a - 1, ha⟩ : Fin r))).symm
  have hrest : (∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r),
        (Function.update (tup n r t h) ⟨a - 1, ha⟩ v i).val * n ^ i.val)
      = ∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r), (tup n r t h i).val * n ^ i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [key, hrest, Function.update_self]
  unfold setDig
  rw [dig_tup n r t h a ha]
  have := key (tup n r t h)
  rw [ht] at this
  omega

section
variable (n r m m' : ℕ) (R : (Fin r → Fin n) → (Fin r → Fin n) → Prop)

def Sim (x y : ℕ) : Prop :=
  (∀ t, n ^ r ≤ t → x.testBit t = false) ∧ (∀ t, n ^ r ≤ t → y.testBit t = false) ∧
  ∀ (t t' : ℕ) (h : t < n ^ r) (h' : t' < n ^ r), R (tup n r t h) (tup n r t' h') →
    x.testBit t = y.testBit t'

lemma Sim_zero : Sim n r R 0 0 :=
  ⟨fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _, fun _ _ _ _ _ => by simp⟩

lemma Sim_mask (p q : ℕ → Bool)
    (h : ∀ (t t' : ℕ) (h : t < n ^ r) (h' : t' < n ^ r), R (tup n r t h) (tup n r t' h') → p t = q t') :
    Sim n r R (maskOf (n ^ r) p) (maskOf (n ^ r) q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have : ¬ t < n ^ r := by omega
    rw [maskOf_testBit]; simp [this]
  · intro t ht
    have : ¬ t < n ^ r := by omega
    rw [maskOf_testBit]; simp [this]
  · intro t t' h1 h2 hR
    rw [maskOf_testBit, maskOf_testBit, h t t' h1 h2 hR]
    simp [h1, h2]

lemma Sim_getRel (s s' : List ℕ) (h : List.Forall₂ (Sim n r R) s s') (i : ℕ) :
    Sim n r R (getRel s i) (getRel s' i) := by
  unfold getRel
  generalize i - 1 = j
  induction h generalizing j with
  | nil => simpa using Sim_zero n r R
  | cons hx _ ih =>
    cases j with
    | zero => simpa using hx
    | succ j => simpa using ih j

def good : Rule → Prop
  | .E a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .eq a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .lt _ _ => False
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | _ => True

lemma wf_good (d : ℕ) (j : ℕ) (rules : List Rule) (h : wfAux r d false j rules = true) :
    ∀ rl ∈ rules, good r rl := by
  induction rules generalizing j with
  | nil => simp
  | cons a l ih =>
    unfold wfAux at h
    simp only [Bool.and_eq_true] at h
    intro rl hrl
    rcases List.mem_cons.1 hrl with rfl | hrl
    · have h1 := h.1
      cases rl <;> simp [good] at h1 ⊢ <;> omega
    · exact ih _ h.2 rl hrl

variable (hE : ∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j))
variable (hQ : ∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j))
variable (hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z'))
variable (hback : ∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z'))
include hE hQ hforth hback

lemma Sim_eval (prv prv' cur cur' : List ℕ) (hp : List.Forall₂ (Sim n r R) prv prv')
    (hc : List.Forall₂ (Sim n r R) cur cur') (rl : Rule) (hg : good r rl) :
    Sim n r R (evalRule n r m prv cur rl) (evalRule n r m' prv' cur' rl) := by
  cases rl with
  | E a b =>
    obtain ⟨ha, hb⟩ := hg
    apply Sim_mask
    intro t t' h h' hR
    have a1 : a - 1 < r := by omega
    have b1 : b - 1 < r := by omega
    rw [dig_tup n r t h a a1, dig_tup n r t h b b1, dig_tup n r t' h' a a1,
      dig_tup n r t' h' b b1]
    exact hE _ _ hR _ _
  | eq a b =>
    obtain ⟨ha, hb⟩ := hg
    apply Sim_mask
    intro t t' h h' hR
    have a1 : a - 1 < r := by omega
    have b1 : b - 1 < r := by omega
    rw [dig_tup n r t h a a1, dig_tup n r t h b b1, dig_tup n r t' h' a a1,
      dig_tup n r t' h' b b1]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Fin.val_inj]
    exact hQ _ _ hR _ _
  | lt a b => exact absurd hg (by simp [good])
  | and i k =>
    have x := Sim_getRel n r R _ _ hc i
    have y := Sim_getRel n r R _ _ hc k
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp [evalRule, Nat.testBit_and, x.1 t ht]
    · intro t ht
      simp [evalRule, Nat.testBit_and, x.2.1 t ht]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_and, x.2.2 t t' h h' hR, y.2.2 t t' h h' hR]
  | or i k =>
    have x := Sim_getRel n r R _ _ hc i
    have y := Sim_getRel n r R _ _ hc k
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp [evalRule, Nat.testBit_or, x.1 t ht, y.1 t ht]
    · intro t ht
      simp [evalRule, Nat.testBit_or, x.2.1 t ht, y.2.1 t ht]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_or, x.2.2 t t' h h' hR, y.2.2 t t' h h' hR]
  | not i =>
    have x := Sim_getRel n r R _ _ hc i
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have : ¬ t < n ^ r := by omega
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.1 t ht]
      simp [this]
    · intro t ht
      have : ¬ t < n ^ r := by omega
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.2.1 t ht]
      simp [this]
    · intro t t' h h' hR
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.2.2 t t' h h' hR]
      simp [h, h']
  | ex a i =>
    have ha : 1 ≤ a ∧ a ≤ r := hg
    have a1 : a - 1 < r := by omega
    have x := Sim_getRel n r R _ _ hc i
    apply Sim_mask
    intro t t' h h' hR
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    have tr : ∀ z z' : Fin n,
        R (Function.update (tup n r t h) ⟨a - 1, a1⟩ z)
          (Function.update (tup n r t' h') ⟨a - 1, a1⟩ z') →
        (getRel cur i).testBit (setDig n t a z.val)
          = (getRel cur' i).testBit (setDig n t' a z'.val) := by
      intro z z' hz
      rw [setDig_tup n r t h a a1 z, setDig_tup n r t' h' a a1 z']
      apply x.2.2 _ _ (Fin.isLt _) (Fin.isLt _)
      unfold tup at hz ⊢
      simpa only [Fin.eta, Equiv.symm_apply_apply] using hz
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨z', hz⟩ := hforth _ _ hR ⟨a - 1, a1⟩ ⟨v, hv⟩
      refine ⟨z'.val, z'.isLt, ?_⟩
      rw [← tr ⟨v, hv⟩ z' hz]
      exact hb
    · rintro ⟨v, hv, hb⟩
      obtain ⟨z, hz⟩ := hback _ _ hR ⟨a - 1, a1⟩ ⟨v, hv⟩
      refine ⟨z.val, z.isLt, ?_⟩
      rw [tr z ⟨v, hv⟩ hz]
      exact hb
  | prev i => exact Sim_getRel n r R _ _ hp i

lemma Sim_round (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) (prv prv' : List ℕ)
    (hp : List.Forall₂ (Sim n r R) prv prv') :
    List.Forall₂ (Sim n r R) (PEqualNP.UniformTemplate.round n r m rules prv)
      (PEqualNP.UniformTemplate.round n r m' rules prv') := by
  unfold PEqualNP.UniformTemplate.round
  have main : ∀ (l : List Rule), (∀ rl ∈ l, good r rl) → ∀ cur cur',
      List.Forall₂ (Sim n r R) cur cur' →
      List.Forall₂ (Sim n r R) (l.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
        (l.foldl (fun cur rl => cur ++ [evalRule n r m' prv' cur rl]) cur') := by
    intro l
    induction l with
    | nil => intro _ cur cur' h; simpa using h
    | cons a l ih =>
      intro hl cur cur' h
      simp only [List.foldl_cons]
      apply ih (fun rl hrl => hl rl (List.mem_cons_of_mem _ hrl))
      apply List.rel_append h
      exact List.Forall₂.cons
        (Sim_eval n r m m' R hE hQ hforth hback _ _ _ _ hp h a (hl a List.mem_cons_self))
        List.Forall₂.nil
  exact main rules hg [] [] List.Forall₂.nil

lemma Sim_iter (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) (k : ℕ) (s s' : List ℕ)
    (hs : List.Forall₂ (Sim n r R) s s') :
    List.Forall₂ (Sim n r R) (iter n r m rules k s) (iter n r m' rules k s') := by
  induction k generalizing s s' with
  | zero => simpa [iter] using hs
  | succ k ih =>
    simp only [iter]
    exact ih _ _ (Sim_round n r m m' R hE hQ hforth hback rules hg _ _ hs)

lemma answer_eq (htot : ∀ f, ∃ g, R f g) (htot' : ∀ g, ∃ f, R f g)
    (rules : List Rule) (hg : ∀ rl ∈ rules, good r rl) :
    answer n r m rules = answer n r m' rules := by
  have h0 : List.Forall₂ (Sim n r R) (rules.map fun _ => 0) (rules.map fun _ => 0) := by
    clear hg
    induction rules with
    | nil => exact List.Forall₂.nil
    | cons a l ih => exact List.Forall₂.cons (Sim_zero n r R) ih
  have h := Sim_getRel n r R _ _
    (Sim_iter n r m m' R hE hQ hforth hback rules hg (rules.length * n ^ r) _ _ h0) rules.length
  unfold answer
  simp only []
  revert h
  generalize getRel (iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0))
    rules.length = x
  generalize getRel (iter n r m' rules (rules.length * n ^ r) (rules.map fun _ => 0))
    rules.length = y
  intro h
  have full : ∀ z : ℕ, (∀ t, n ^ r ≤ t → z.testBit t = false) →
      (z = 2 ^ (n ^ r) - 1 ↔ ∀ t, t < n ^ r → z.testBit t = true) := by
    intro z hz
    constructor
    · intro e t ht
      rw [e, Nat.testBit_two_pow_sub_one]
      simpa using ht
    · intro hh
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_two_pow_sub_one]
      by_cases ht : t < n ^ r
      · rw [hh t ht]; simp [ht]
      · rw [hz t (by omega)]; simp [ht]
  have hxy : x = 2 ^ (n ^ r) - 1 ↔ y = 2 ^ (n ^ r) - 1 := by
    rw [full x h.1, full y h.2.1]
    have back : ∀ f : Fin r → Fin n, ∃ (t : ℕ) (ht : t < n ^ r), tup n r t ht = f := by
      intro f
      refine ⟨(finFunctionFinEquiv f).val, Fin.isLt _, ?_⟩
      unfold tup
      simp only [Fin.eta, Equiv.symm_apply_apply]
    constructor
    · intro hh t' ht'
      obtain ⟨f, hf⟩ := htot' (tup n r t' ht')
      obtain ⟨t, ht, e⟩ := back f
      rw [← e] at hf
      rw [← h.2.2 t t' ht ht' hf]
      exact hh t ht
    · intro hh t ht
      obtain ⟨g, hg'⟩ := htot (tup n r t ht)
      obtain ⟨t', ht', e⟩ := back g
      rw [← e] at hg'
      rw [h.2.2 t t' ht ht' hg']
      exact hh t' ht'
  rw [Bool.eq_iff_iff]
  simpa only [beq_iff_eq] using hxy

end


lemma tup_code (n r : ℕ) (f : Fin r → Fin n) :
    tup n r (finFunctionFinEquiv f).val (finFunctionFinEquiv f).isLt = f := by
  unfold tup
  simp only [Fin.eta, Equiv.symm_apply_apply]

lemma code_tup (n r t : ℕ) (h : t < n ^ r) : (finFunctionFinEquiv (tup n r t h)).val = t := by
  unfold tup
  rw [Equiv.apply_symm_apply]

lemma total {n n' r : ℕ} (R' : (Fin r → Fin n) → (Fin r → Fin n') → Prop)
    (hforth : ∀ f g, R' f g → ∀ k z, ∃ z', R' (Function.update f k z) (Function.update g k z'))
    (f0 : Fin r → Fin n) (g0 : Fin r → Fin n') (h0 : R' f0 g0) (f : Fin r → Fin n) :
    ∃ g, R' f g := by
  classical
  have key : ∀ S : Finset (Fin r), ∃ g, R' (fun i => if i ∈ S then f i else f0 i) g := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨g0, by simpa using h0⟩
    | insert k S hk ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨z', hz⟩ := hforth _ _ hg k (f k)
      refine ⟨Function.update g k z', ?_⟩
      have e : (fun i => if i ∈ insert k S then f i else f0 i) =
          Function.update (fun i => if i ∈ S then f i else f0 i) k (f k) := by
        funext i
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Finset.mem_insert, hik]
      rw [e]
      exact hz
  obtain ⟨g, hg⟩ := key Finset.univ
  exact ⟨g, by simpa using hg⟩

lemma adj_clique (p u v : ℕ) :
    adj (2 ^ (p * (p - 1) / 2) - 1) u v = true ↔ u ≠ v ∧ u < p ∧ v < p := by
  unfold adj
  rw [Bool.and_eq_true, Nat.testBit_two_pow_sub_one]
  change (u != v) = true ∧ decide (T (max u v) + min u v < T p) = true ↔ _
  rw [bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨h, ?_⟩
    by_contra hc
    have h3 : p ≤ max u v := by omega
    have h4 := T_mono h3
    omega
  · rintro ⟨h, hu, hv⟩
    refine ⟨h, ?_⟩
    have h1 : max u v < p := by omega
    have h2 : min u v < max u v := by omega
    have h3 := T_mono (Nat.succ_le_of_lt h1)
    rw [Nat.succ_eq_add_one, T_succ] at h3
    omega

def R (n r p q : ℕ) (f g : Fin r → Fin n) : Prop :=
  (∀ i j, f i = f j ↔ g i = g j) ∧ ∀ i, ((f i).val < p ↔ (g i).val < q)

lemma R_symm (n r p q : ℕ) (f g : Fin r → Fin n) (h : R n r p q f g) : R n r q p g f :=
  ⟨fun i j => (h.1 i j).symm, fun i => (h.2 i).symm⟩

lemma R_adj (n r p q : ℕ) (f g : Fin r → Fin n) (h : R n r p q f g) (i j : Fin r) :
    adj (2 ^ (p * (p - 1) / 2) - 1) (f i) (f j) = adj (2 ^ (q * (q - 1) / 2) - 1) (g i) (g j) := by
  rw [Bool.eq_iff_iff, adj_clique, adj_clique, h.2 i, h.2 j]
  have h3 := h.1 i j
  rw [Fin.ext_iff, Fin.ext_iff] at h3
  exact and_congr_left' (not_congr h3)

lemma fresh (n r : ℕ) (g : Fin r → Fin n) (k : Fin r) (e : Fin r → Fin n)
    (einj : Function.Injective e) : ∃ i, ∀ j, j ≠ k → g j ≠ e i := by
  classical
  by_contra hc
  push_neg at hc
  have hsub : Finset.univ.image e ⊆ (Finset.univ.erase k).image g := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨j, hj, hgj⟩ := hc i
    exact Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, hgj⟩
  have c1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ einj, Finset.card_univ, Fintype.card_fin] at c1
  have c2 := Finset.card_image_le (s := Finset.univ.erase k) (f := g)
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at c2
  have := k.isLt
  omega

lemma R_forth (n r p q : ℕ) (hq : r ≤ q) (hb : q + r ≤ n) (f g : Fin r → Fin n)
    (h : R n r p q f g) (k : Fin r) (z : Fin n) :
    ∃ z', R n r p q (Function.update f k z) (Function.update g k z') := by
  classical
  by_cases hz : ∃ j, j ≠ k ∧ f j = z
  · obtain ⟨j, hjk, rfl⟩ := hz
    refine ⟨g j, ?_⟩
    have e1 : Function.update f k (f j) = fun i => f (if i = k then j else i) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp
      · simp [Function.update_of_ne hik, hik]
    have e2 : Function.update g k (g j) = fun i => g (if i = k then j else i) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp
      · simp [Function.update_of_ne hik, hik]
    rw [e1, e2]
    exact ⟨fun i1 i2 => h.1 _ _, fun i => h.2 _⟩
  · have hz' : ∀ j, j ≠ k → f j ≠ z := fun j hj e => hz ⟨j, hj, e⟩
    have hex : ∃ z' : Fin n, (z'.val < q ↔ z.val < p) ∧ ∀ j, j ≠ k → g j ≠ z' := by
      by_cases hzp : z.val < p
      · obtain ⟨i, hi⟩ := fresh n r g k (fun i => ⟨i.val, by have := i.isLt; omega⟩)
          (fun x y hxy => by
            have h3 := congrArg Fin.val hxy
            exact Fin.ext h3)
        refine ⟨_, ?_, hi⟩
        have := i.isLt
        simp only [hzp, iff_true]
        omega
      · obtain ⟨i, hi⟩ := fresh n r g k (fun i => ⟨q + i.val, by have := i.isLt; omega⟩)
          (fun x y hxy => by
            have h3 := congrArg Fin.val hxy
            have h4 : q + x.val = q + y.val := h3
            exact Fin.ext (by omega))
        refine ⟨_, ?_, hi⟩
        simp only [hzp, iff_false]
        omega
    obtain ⟨z', hside, hfresh⟩ := hex
    refine ⟨z', ?_, ?_⟩
    · intro i j
      by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hik; subst hjk; simp
      · subst hik
        rw [Function.update_self, Function.update_of_ne hjk, Function.update_self,
          Function.update_of_ne hjk]
        exact ⟨fun e => absurd e.symm (hz' j hjk), fun e => absurd e.symm (hfresh j hjk)⟩
      · subst hjk
        rw [Function.update_self, Function.update_of_ne hik, Function.update_self,
          Function.update_of_ne hik]
        exact ⟨fun e => absurd e (hz' i hik), fun e => absurd e (hfresh i hik)⟩
      · rw [Function.update_of_ne hik, Function.update_of_ne hjk, Function.update_of_ne hik,
          Function.update_of_ne hjk]
        exact h.1 i j
    · intro i
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self, Function.update_self]
        exact hside.symm
      · rw [Function.update_of_ne hik, Function.update_of_ne hik]
        exact h.2 i

lemma R_back (n r p q : ℕ) (hp : r ≤ p) (ha : p + r ≤ n) (f g : Fin r → Fin n)
    (h : R n r p q f g) (k : Fin r) (z' : Fin n) :
    ∃ z, R n r p q (Function.update f k z) (Function.update g k z') := by
  obtain ⟨z, hz⟩ := R_forth n r q p hp ha g f (R_symm _ _ _ _ _ _ h) k z'
  exact ⟨z, R_symm _ _ _ _ _ _ hz⟩

lemma R_zero (n r p q : ℕ) (h1 : 1 ≤ n) (hp : r ≤ p) (hq : r ≤ q) :
    R n r p q (fun _ => ⟨0, h1⟩) (fun _ => ⟨0, h1⟩) := by
  refine ⟨fun i j => Iff.rfl, fun i => ?_⟩
  have := i.isLt
  constructor <;> intro _ <;> show 0 < _ <;> omega

theorem clique_answer (r p q a b : ℕ) (rules : List Rule)
    (hwf : WellFormed r false rules = true) (hp : r ≤ p) (hq : r ≤ q) (ha : r ≤ a) (hb : r ≤ b)
    (hn : p + a = q + b) (h1 : 1 ≤ p + a) :
    answer (p + a) r (2 ^ (p * (p - 1) / 2) - 1) rules =
      answer (p + a) r (2 ^ (q * (q - 1) / 2) - 1) rules := by
  have hgood : ∀ rl ∈ rules, good r rl := by
    unfold WellFormed at hwf
    simp only [Bool.and_eq_true] at hwf
    exact wf_good r _ _ rules hwf.2
  have hf := R_forth (p + a) r p q hq (by omega)
  have hbk := R_back (p + a) r p q hp (by omega)
  have h0 := R_zero (p + a) r p q h1 hp hq
  have htot := total (R (p + a) r p q) hf _ _ h0
  have htot' := total (fun g f => R (p + a) r p q f g) (fun g f h k z' => hbk f g h k z') _ _ h0
  exact answer_eq (p + a) r _ _ (R (p + a) r p q) (fun f g h i j => R_adj _ _ _ _ f g h i j)
    (fun f g h => h.1) hf hbk htot htot' rules hgood


end PEqualNP.Outside.L_lib_25167

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25167 in
theorem PEqualNP.Outside.L_lib_25167 : ∀ (r p q a b : ℕ), r ≤ p → r ≤ q → r ≤ a → r ≤ b → p + a = q + b → 1 ≤ p + a →
  ∃ Z : ℕ → ℕ → Prop,
    (∀ s t : ℕ, Z s t → s < (p + a) ^ r ∧ t < (p + a) ^ r) ∧
    (∀ s t : ℕ, Z s t → ∀ x y : ℕ, 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r →
      ((PEqualNP.UniformTemplate.dig (p + a) s x = PEqualNP.UniformTemplate.dig (p + a) s y ↔ PEqualNP.UniformTemplate.dig (p + a) t x = PEqualNP.UniformTemplate.dig (p + a) t y) ∧
       PEqualNP.UniformTemplate.adj (2 ^ (p * (p - 1) / 2) - 1) (PEqualNP.UniformTemplate.dig (p + a) s x) (PEqualNP.UniformTemplate.dig (p + a) s y) = PEqualNP.UniformTemplate.adj (2 ^ (q * (q - 1) / 2) - 1) (PEqualNP.UniformTemplate.dig (p + a) t x) (PEqualNP.UniformTemplate.dig (p + a) t y))) ∧
    (∀ s t : ℕ, Z s t → ∀ x v : ℕ, 1 ≤ x → x ≤ r → v < p + a → ∃ w : ℕ, w < p + a ∧ Z (PEqualNP.UniformTemplate.setDig (p + a) s x v) (PEqualNP.UniformTemplate.setDig (p + a) t x w)) ∧
    (∀ s t : ℕ, Z s t → ∀ x w : ℕ, 1 ≤ x → x ≤ r → w < p + a → ∃ v : ℕ, v < p + a ∧ Z (PEqualNP.UniformTemplate.setDig (p + a) s x v) (PEqualNP.UniformTemplate.setDig (p + a) t x w)) ∧
    (∃ s t : ℕ, Z s t) := by
  intro r p q a b hp hq ha hb hn h1
  have hf := R_forth (p + a) r p q hq (by omega)
  have hbk := R_back (p + a) r p q hp (by omega)
  have h0 := R_zero (p + a) r p q h1 hp hq
  refine ⟨fun s t => ∃ (hs : s < (p + a) ^ r) (ht : t < (p + a) ^ r),
    R (p + a) r p q (tup (p + a) r s hs) (tup (p + a) r t ht), ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t ⟨hs, ht, -⟩
    exact ⟨hs, ht⟩
  · rintro s t ⟨hs, ht, h⟩ x y hx1 hx2 hy1 hy2
    have hx : x - 1 < r := by omega
    have hy : y - 1 < r := by omega
    rw [dig_tup (p + a) r s hs x hx, dig_tup (p + a) r s hs y hy, dig_tup (p + a) r t ht x hx,
      dig_tup (p + a) r t ht y hy]
    refine ⟨?_, R_adj _ _ _ _ _ _ h _ _⟩
    have h3 := h.1 ⟨x - 1, hx⟩ ⟨y - 1, hy⟩
    rw [Fin.ext_iff, Fin.ext_iff] at h3
    exact h3
  · rintro s t ⟨hs, ht, h⟩ x v hx1 hx2 hv
    have hx : x - 1 < r := by omega
    obtain ⟨z', hz⟩ := hf _ _ h ⟨x - 1, hx⟩ ⟨v, hv⟩
    refine ⟨z'.val, z'.isLt, ?_⟩
    rw [show setDig (p + a) s x v = _ from setDig_tup (p + a) r s hs x hx ⟨v, hv⟩,
      setDig_tup (p + a) r t ht x hx z']
    exact ⟨Fin.isLt _, Fin.isLt _, by rw [tup_code, tup_code]; exact hz⟩
  · rintro s t ⟨hs, ht, h⟩ x w hx1 hx2 hw
    have hx : x - 1 < r := by omega
    obtain ⟨z, hz⟩ := hbk _ _ h ⟨x - 1, hx⟩ ⟨w, hw⟩
    refine ⟨z.val, z.isLt, ?_⟩
    rw [show setDig (p + a) t x w = _ from setDig_tup (p + a) r t ht x hx ⟨w, hw⟩,
      setDig_tup (p + a) r s hs x hx z]
    exact ⟨Fin.isLt _, Fin.isLt _, by rw [tup_code, tup_code]; exact hz⟩
  · refine ⟨(finFunctionFinEquiv (fun _ : Fin r => (⟨0, h1⟩ : Fin (p + a)))).val,
      (finFunctionFinEquiv (fun _ : Fin r => (⟨0, h1⟩ : Fin (p + a)))).val, Fin.isLt _, Fin.isLt _, ?_⟩
    rw [tup_code]
    exact h0
