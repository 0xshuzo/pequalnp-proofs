import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_25394

namespace PEqualNP.Outside.L_lib_25394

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

lemma exists_mask (n : ℕ) (A : ℕ → ℕ → Bool) (hs : ∀ u v, A u v = A v u)
    (hl : ∀ u, A u u = false) :
    ∃ m, m < 2 ^ (n * (n - 1) / 2) ∧ ∀ u v, u < n → v < n → adj m u v = A u v := by
  classical
  let p : ℕ → Bool := fun i => decide (∃ lo hi, lo < hi ∧ hi < n ∧ T hi + lo = i ∧ A lo hi = true)
  refine ⟨maskOf (T n) p, ?_, ?_⟩
  · change _ < 2 ^ (T n)
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [maskOf_testBit]
    have : ¬ i < T n := by omega
    simp [this]
  · intro u v hu hv
    unfold adj
    by_cases huv : u = v
    · subst huv; simp [hl]
    have key : ∀ lo hi, lo < hi → hi < n → (maskOf (T n) p).testBit (T hi + lo) = A lo hi := by
      intro lo hi h1 h2
      rw [maskOf_testBit]
      have h3 : T hi + lo < T n := by
        have := T_mono (Nat.succ_le_of_lt h2)
        rw [Nat.succ_eq_add_one, T_succ] at this
        omega
      rw [decide_eq_true h3, Bool.true_and, Bool.eq_iff_iff]
      simp only [p, decide_eq_true_eq]
      constructor
      · rintro ⟨lo', hi', a, _, e, hA⟩
        obtain ⟨rfl, rfl⟩ := T_inj _ _ _ _ a h1 e
        exact hA
      · intro hA
        exact ⟨lo, hi, h1, h2, rfl, hA⟩
    have hne : (u != v) = true := by simpa using huv
    rw [hne, Bool.true_and]
    change (maskOf (T n) p).testBit (T (max u v) + min u v) = A u v
    rcases Nat.lt_or_ge u v with h | h
    · rw [max_eq_right h.le, min_eq_left h.le]
      exact key u v h hv
    · have h' : v < u := by omega
      rw [max_eq_left h'.le, min_eq_right h'.le, hs]
      exact key v u h' hu

lemma threeCol_iff (n m : ℕ) :
    threeCol n m = true ↔ ∃ χ : Fin n → Fin 3, ∀ u v : Fin n, adj m u v = true → χ u ≠ χ v := by
  unfold threeCol
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [List.mem_range] at hc
    refine ⟨finFunctionFinEquiv.symm ⟨c, hc⟩, ?_⟩
    intro u v huv e
    rw [List.all_eq_true] at h
    have h1 := h u.val (List.mem_range.2 u.isLt)
    rw [List.all_eq_true] at h1
    have h2 := h1 v.val (List.mem_range.2 v.isLt)
    have e' : dig 3 c (u.val + 1) = dig 3 c (v.val + 1) := congrArg Fin.val e
    simp [huv, e'] at h2
  · rintro ⟨χ, h⟩
    refine ⟨(finFunctionFinEquiv χ).val, List.mem_range.2 (finFunctionFinEquiv χ).isLt, ?_⟩
    have hd : ∀ u : Fin n, dig 3 (finFunctionFinEquiv χ).val (u.val + 1) = (χ u).val := by
      intro u
      have := congrFun (finFunctionFinEquiv.symm_apply_apply χ) u
      exact congrArg Fin.val this
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hu hv
    have h1 := hd ⟨u, hu⟩
    have h2 := hd ⟨v, hv⟩
    simp only at h1 h2
    rw [h1, h2]
    cases ha : adj m u v with
    | false => simp
    | true =>
      have := h ⟨u, hu⟩ ⟨v, hv⟩ ha
      have hv' : (χ ⟨u, hu⟩).val ≠ (χ ⟨v, hv⟩).val := fun e => this (Fin.ext e)
      simp [hv']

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

abbrev V (ne nb : ℕ) := (Fin ne × Bool) ⊕ (Fin nb × Bool × Bool × Bool)

section
variable {ne nb : ℕ} (I : Fin nb → Fin 4 → Fin ne)

def sl0 (s : Bool) : Fin 4 := if s then 2 else 0
def sl1 (s : Bool) : Fin 4 := if s then 3 else 1

def A (c : Fin nb → Bool) : V ne nb → V ne nb → Prop
  | .inl (e, x), .inl (e', y) => e = e' ∧ x ≠ y
  | .inl (e, x), .inr (v, s, a, b) =>
      (e = I v (sl0 s) ∧ x = !a) ∨ (e = I v (sl1 s) ∧ x = !b)
  | .inr (v, s, a, b), .inl (e, x) =>
      (e = I v (sl0 s) ∧ x = !a) ∨ (e = I v (sl1 s) ∧ x = !b)
  | .inr (v, s, a, b), .inr (v', s', a', b') =>
      v = v' ∧ (a ^^ b ^^ (s && c v)) ≠ (a' ^^ b' ^^ (s' && c v'))

lemma A_symm (c : Fin nb → Bool) (p q : V ne nb) : A I c p q ↔ A I c q p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A]; exact and_congr eq_comm ne_comm
  · simp only [A]
  · simp only [A]
  · simp only [A]
    constructor
    · rintro ⟨h, k⟩; exact ⟨h.symm, k.symm⟩
    · rintro ⟨h, k⟩; exact ⟨h.symm, k.symm⟩

lemma A_irrefl (c : Fin nb → Bool) (p : V ne nb) : ¬ A I c p p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> simp [A]

def dF (F : Fin ne → Bool) (v : Fin nb) : Bool :=
  F (I v 0) ^^ F (I v 1) ^^ F (I v 2) ^^ F (I v 3)

def φ (F : Fin ne → Bool) : V ne nb → V ne nb
  | .inl (e, x) => .inl (e, x ^^ F e)
  | .inr (v, s, a, b) => .inr (v, s, a ^^ F (I v (sl0 s)), b ^^ F (I v (sl1 s)))

def base : V ne nb → Option (Fin nb)
  | .inl _ => none
  | .inr p => some p.1

lemma base_phi (F : Fin ne → Bool) (p : V ne nb) : base (φ I F p) = base p := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rfl

lemma phi_phi (F : Fin ne → Bool) (p : V ne nb) : φ I F (φ I F p) = p := by
  have h : ∀ x y : Bool, ((x ^^ y) ^^ y) = x := by decide
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> simp only [φ, h]

lemma A_phi (c : Fin nb → Bool) (F : Fin ne → Bool) (p q : V ne nb) :
    A I (fun v => c v ^^ dF I F v) (φ I F p) (φ I F q) ↔ A I c p q := by
  have h1 : ∀ x a f : Bool, ((x ^^ f) = !(a ^^ f)) ↔ (x = !a) := by decide
  have h2 : ∀ (e e' : Fin ne) (x a : Bool),
      (e = e' ∧ (x ^^ F e) = !(a ^^ F e')) ↔ (e = e' ∧ x = !a) := by
    intro e e' x a
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, (h1 _ _ _).1 h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, (h1 _ _ _).2 h⟩
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A, φ]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, fun k => h (by rw [k])⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, fun k => h (by
        have := congrArg (fun z => z ^^ F e) k
        simpa using this)⟩
  · simp only [A, φ, h2]
  · simp only [A, φ, h2]
  · simp only [A, φ]
    apply and_congr_right
    rintro rfl
    have key : ∀ (s a b : Bool),
        ((a ^^ F (I v (sl0 s))) ^^ (b ^^ F (I v (sl1 s))) ^^ (s && (c v ^^ dF I F v)))
        = ((a ^^ b ^^ (s && c v)) ^^ (F (I v 0) ^^ F (I v 1))) := by
      intro s a b
      unfold dF
      cases s <;> simp only [sl0, sl1, Bool.false_eq_true, if_false, if_true] <;>
        generalize F (I v 0) = f0 <;> generalize F (I v 1) = f1 <;>
        generalize F (I v 2) = f2 <;> generalize F (I v 3) = f3 <;>
        generalize c v = d <;> revert a b d f0 f1 f2 f3 <;> decide
    rw [key, key]
    have h3 : ∀ x y z : Bool, ((x ^^ z) ≠ (y ^^ z)) ↔ x ≠ y := by decide
    exact h3 _ _ _

lemma A_charge (c c' : Fin nb → Bool) (w : Fin nb) (h : ∀ v, v ≠ w → c v = c' v)
    (p q : V ne nb) (hp : base p ≠ some w) : A I c p q ↔ A I c' p q := by
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A]
  · simp only [A]
  · simp only [A]
  · simp only [A]
    apply and_congr_right
    rintro rfl
    have : v ≠ w := fun e => hp (by simp [base, e])
    rw [h v this]

def col0 : V ne nb → Fin 3
  | .inl (_, x) => if x then 1 else 0
  | .inr (_, _, a, b) => if a = b then (if a then 1 else 0) else 2

lemma col0_proper (p q : V ne nb) (h : A I (fun _ => false) p q) : col0 p ≠ col0 q := by
  have h1 : ∀ x a b : Bool, x = !a →
      (if x then (1 : Fin 3) else 0) ≠ (if a = b then (if a then 1 else 0) else 2) := by decide
  have h1' : ∀ x a b : Bool, x = !b →
      (if x then (1 : Fin 3) else 0) ≠ (if a = b then (if a then 1 else 0) else 2) := by decide
  rcases p with ⟨e, x⟩ | ⟨v, s, a, b⟩ <;> rcases q with ⟨e', y⟩ | ⟨v', s', a', b'⟩
  · simp only [A] at h
    have h2 : ∀ x y : Bool, x ≠ y → (if x then (1 : Fin 3) else 0) ≠ (if y then 1 else 0) := by decide
    exact h2 _ _ h.2
  · simp only [A] at h
    rcases h with h | h
    · exact h1 _ _ _ h.2
    · exact h1' _ _ _ h.2
  · simp only [A] at h
    rcases h with h | h
    · exact (h1 _ _ _ h.2).symm
    · exact (h1' _ _ _ h.2).symm
  · simp only [A, Bool.and_false, Bool.xor_false] at h
    have h2 : ∀ a b a' b' : Bool, (a ^^ b) ≠ (a' ^^ b') →
        (if a = b then (if a then (1 : Fin 3) else 0) else 2)
          ≠ (if a' = b' then (if a' then 1 else 0) else 2) := by decide
    exact h2 _ _ _ _ h.2

def ori (x y : Fin 3) : Bool := decide (y = x + 2)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma side0 :∀ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 → q0 ≠ q1 → (ori p0 p1 ^^ ori q0 q1) = false →
    ∀ k00 : Fin 3, k00 ≠ p1 → k00 ≠ q1 → ∀ k11 : Fin 3, k11 ≠ p0 → k11 ≠ q0 →
    ∀ k01 : Fin 3, k01 ≠ p1 → k01 ≠ q0 → k01 ≠ k00 → k01 ≠ k11 →
    ∀ k10 : Fin 3, k10 ≠ p0 → k10 ≠ q1 → k10 ≠ k00 → k10 ≠ k11 → k00 ≠ k11 := by
  unfold ori; decide

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma side1 :∀ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 → q0 ≠ q1 → (ori p0 p1 ^^ ori q0 q1) = true →
    ∀ k00 : Fin 3, k00 ≠ p1 → k00 ≠ q1 → ∀ k11 : Fin 3, k11 ≠ p0 → k11 ≠ q0 →
    ∀ k01 : Fin 3, k01 ≠ p1 → k01 ≠ q0 → k01 ≠ k00 → k01 ≠ k11 →
    ∀ k10 : Fin 3, k10 ≠ p0 → k10 ≠ q1 → k10 ≠ k00 → k10 ≠ k11 → k01 ≠ k10 := by
  unfold ori; decide

set_option synthInstance.maxSize 4000 in
lemma four3 : ∀ p q u s : Fin 3, p ≠ q → u ≠ s → p ≠ u → p ≠ s → q ≠ u → q ≠ s → False := by
  decide

lemma gadget (c : Fin nb → Bool) (χ : V ne nb → Fin 3) (hχ : ∀ p q, A I c p q → χ p ≠ χ q)
    (v : Fin nb) :
    dF I (fun e => ori (χ (.inl (e, false))) (χ (.inl (e, true)))) v = c v := by
  have hpair : ∀ e : Fin ne, χ (.inl (e, false)) ≠ χ (.inl (e, true)) := by
    intro e
    apply hχ
    simp [A]
  have side : ∀ s : Bool, ∃ a b a' b' : Bool,
      (a ^^ b) = (ori (χ (.inl (I v (sl0 s), false))) (χ (.inl (I v (sl0 s), true)))
        ^^ ori (χ (.inl (I v (sl1 s), false))) (χ (.inl (I v (sl1 s), true))))
      ∧ (a' ^^ b') = (a ^^ b)
      ∧ χ (.inr (v, s, a, b)) ≠ χ (.inr (v, s, a', b')) := by
    intro s
    have l0 : ∀ a b : Bool, χ (.inr (v, s, a, b)) ≠ χ (.inl (I v (sl0 s), !a)) := by
      intro a b
      apply hχ
      simp [A]
    have l1 : ∀ a b : Bool, χ (.inr (v, s, a, b)) ≠ χ (.inl (I v (sl1 s), !b)) := by
      intro a b
      apply hχ
      simp [A]
    have cyc : ∀ a b a' b' : Bool, (a ^^ b) ≠ (a' ^^ b') →
        χ (.inr (v, s, a, b)) ≠ χ (.inr (v, s, a', b')) := by
      intro a b a' b' h
      apply hχ
      refine ⟨rfl, fun k => h ?_⟩
      have := congrArg (fun z => z ^^ (s && c v)) k
      simpa using this
    cases hσ : (ori (χ (.inl (I v (sl0 s), false))) (χ (.inl (I v (sl0 s), true)))
        ^^ ori (χ (.inl (I v (sl1 s), false))) (χ (.inl (I v (sl1 s), true))))
    · refine ⟨false, false, true, true, rfl, rfl, ?_⟩
      exact side0 _ _ _ _ (hpair _) (hpair _) hσ
        _ (l0 false false) (l1 false false) _ (l0 true true) (l1 true true)
        _ (l0 false true) (l1 false true) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
        _ (l0 true false) (l1 true false) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
    · refine ⟨false, true, true, false, rfl, rfl, ?_⟩
      exact side1 _ _ _ _ (hpair _) (hpair _) hσ
        _ (l0 false false) (l1 false false) _ (l0 true true) (l1 true true)
        _ (l0 false true) (l1 false true) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
        _ (l0 true false) (l1 true false) (cyc _ _ _ _ (by decide)) (cyc _ _ _ _ (by decide))
  obtain ⟨a, b, a', b', e1, e1', n1⟩ := side false
  obtain ⟨x, y, x', y', e2, e2', n2⟩ := side true
  simp only [sl0, sl1, Bool.false_eq_true, if_false, if_true] at e1 e2
  unfold dF
  simp only []
  rw [Bool.xor_assoc (_ ^^ _), ← e1, ← e2]
  by_contra hne
  have hk : ∀ k l d : Bool, (k ^^ l) ≠ d → k ≠ (l ^^ d) := by decide
  have h12 := hk _ _ _ hne
  have cross : ∀ p q p' q' : Bool, (p ^^ q) = (a ^^ b) → (p' ^^ q') = (x ^^ y) →
      χ (.inr (v, false, p, q)) ≠ χ (.inr (v, true, p', q')) := by
    intro p q p' q' h h'
    apply hχ
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_and, Bool.true_and, Bool.xor_false]
    rw [h, h']
    exact h12
  have c1 := cross a b x y rfl rfl
  have c2 := cross a b x' y' rfl e2'
  have c3 := cross a' b' x y e1' rfl
  have c4 := cross a' b' x' y' e1' e2'
  exact four3 _ _ _ _ n1 n2 c1 c2 c3 c4

end

end PEqualNP.Outside.L_lib_25394
end PEqualNP.Outside.L_lib_25394

open PEqualNP.Outside.L_lib_25394 in

open PEqualNP.Outside.L_lib_25394 in
open PEqualNP.UniformTemplate in
set_option maxHeartbeats 1000000 in

theorem PEqualNP.Outside.L_lib_25394 : (∀ (r nb ne N : ℕ) (inc : ℕ → ℕ → ℕ), 1 ≤ r → 1 ≤ nb →
  (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
  (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2) →
  (∀ v : ℕ, v < nb → r ≤ ((Finset.range nb).filter (fun u => u ≠ v ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc v i = inc u i')).card) →
  2 * ne + 8 * nb ≤ N →
  ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ PEqualNP.UniformTemplate.rightTo N r rules = true) := by
  intro r nb ne N inc hr hnb hinc hdeg hnbr hN
  rintro ⟨rules, hwf, hright⟩
  classical
  let I : Fin nb → Fin 4 → Fin ne := fun v i => ⟨inc v.val i.val, hinc _ _ v.isLt i.isLt⟩
  let v0 : Fin nb := ⟨0, hnb⟩
  let n := 2 * ne + 8 * nb
  have hcard : Fintype.card (V ne nb) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, n]
    ring
  let eqv : V ne nb ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hne : 0 < ne := Nat.lt_of_le_of_lt (Nat.zero_le _) (hinc 0 0 hnb (by norm_num))
  have hn : 1 ≤ n := by simp only [n]; omega

  have mk : ∀ c : Fin nb → Bool, ∃ m, m < 2 ^ (n * (n - 1) / 2) ∧
      ∀ x y : Fin n, (adj m x.val y.val = true ↔ A I c (eqv.symm x) (eqv.symm y)) := by
    intro c
    let B : ℕ → ℕ → Bool := fun u v =>
      if h : u < n ∧ v < n then decide (A I c (eqv.symm ⟨u, h.1⟩) (eqv.symm ⟨v, h.2⟩)) else false
    have Bs : ∀ u v, B u v = B v u := by
      intro u v
      by_cases h : u < n ∧ v < n
      · have h' : v < n ∧ u < n := ⟨h.2, h.1⟩
        simp only [B, dif_pos h, dif_pos h']
        exact decide_eq_decide.2 (A_symm I c _ _)
      · have h' : ¬ (v < n ∧ u < n) := fun k => h ⟨k.2, k.1⟩
        simp only [B, dif_neg h, dif_neg h']
    have Bl : ∀ u, B u u = false := by
      intro u
      by_cases h : u < n ∧ u < n
      · simp only [B, dif_pos h]
        exact decide_eq_false (A_irrefl I c _)
      · simp only [B, dif_neg h]
    obtain ⟨m, hm, hadj⟩ := exists_mask n B Bs Bl
    refine ⟨m, hm, fun x y => ?_⟩
    rw [hadj _ _ x.isLt y.isLt]
    have h : x.val < n ∧ y.val < n := ⟨x.isLt, y.isLt⟩
    simp only [B, dif_pos h, Fin.eta, decide_eq_true_eq]
  obtain ⟨m, hm, hA⟩ := mk (fun _ => false)
  obtain ⟨m', hm', hA'⟩ := mk (fun v => decide (v = v0))

  have col : threeCol n m = true := by
    rw [threeCol_iff]
    refine ⟨fun x => col0 (eqv.symm x), fun x y h => ?_⟩
    exact col0_proper I _ _ ((hA x y).1 h)
  have nocol : threeCol n m' = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [threeCol_iff] at h
    obtain ⟨χ, hχ⟩ := h
    have hχ' : ∀ p q, A I (fun v => decide (v = v0)) p q → χ (eqv p) ≠ χ (eqv q) := by
      intro p q h
      apply hχ
      rw [hA', eqv.symm_apply_apply, eqv.symm_apply_apply]
      exact h
    have g := gadget I _ (fun p => χ (eqv p)) hχ'
    let β : ℕ → ZMod 2 := fun j =>
      if h : j < ne then
        (if ori (χ (eqv (.inl (⟨j, h⟩, false)))) (χ (eqv (.inl (⟨j, h⟩, true)))) then 1 else 0)
      else 0
    have hrow : ∀ v ∈ Finset.range nb, (∑ i ∈ Finset.range 4, β (inc v i))
        = if v = 0 then 1 else 0 := by
      intro v hv
      rw [Finset.mem_range] at hv
      have gv := g ⟨v, hv⟩
      have hb : ∀ i : Fin 4, β (inc v i.val) =
          (if ori (χ (eqv (.inl (I ⟨v, hv⟩ i, false)))) (χ (eqv (.inl (I ⟨v, hv⟩ i, true))))
            then 1 else 0) := by
        intro i
        have h : inc v i.val < ne := hinc _ _ hv i.isLt
        simp only [β, dif_pos h, I]
      have conv : ∀ a b c d e : Bool, (a ^^ b ^^ c ^^ d) = e →
          (0 : ZMod 2) + (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)
            + (if d then 1 else 0) = (if e then 1 else 0) := by decide
      have := conv _ _ _ _ _ gv
      have e0 := hb 0
      have e1 := hb 1
      have e2 := hb 2
      have e3 := hb 3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4).val) = 3 from rfl]
        at e0 e1 e2 e3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [e0, e1, e2, e3, this]
      simp [v0, Fin.ext_iff]
    have total1 : (∑ p ∈ Finset.range nb ×ˢ Finset.range 4, β (inc p.1 p.2)) = 1 := by
      rw [Finset.sum_product]
      rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq']
      have : 0 ∈ Finset.range nb := Finset.mem_range.2 hnb
      rw [if_pos this]
    have total0 : (∑ p ∈ Finset.range nb ×ˢ Finset.range 4, β (inc p.1 p.2)) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => inc p.1 p.2)
        (t := Finset.range ne)]
      · apply Finset.sum_eq_zero
        intro j hj
        have : ∀ p ∈ (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j),
            β (inc p.1 p.2) = β j := by
          intro p hp
          rw [(Finset.mem_filter.1 hp).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, hdeg j (Finset.mem_range.1 hj)]
        have two : ∀ z : ZMod 2, 2 • z = 0 := by decide
        exact two _
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact Finset.mem_range.2 (hinc _ _ hp.1 hp.2)
    rw [total0] at total1
    exact absurd total1 (by decide)

  let R : (Fin r → Fin n) → (Fin r → Fin n) → Prop := fun f g =>
    ∃ (w : Fin nb) (F : Fin ne → Bool),
      (∀ v, dF I F v = (decide (v = v0) ^^ decide (v = w))) ∧
      (∀ i, g i = eqv (φ I F (eqv.symm (f i)))) ∧
      (∀ i, base (eqv.symm (f i)) ≠ some w)
  have hE : ∀ f g, R f g → ∀ i j, adj m (f i) (f j) = adj m' (g i) (g j) := by
    rintro f g ⟨w, F, hF, hg, hb⟩ i j
    rw [Bool.eq_iff_iff, hA, hA', hg i, hg j, eqv.symm_apply_apply, eqv.symm_apply_apply]
    rw [← A_phi I (fun _ => false) F]
    apply A_charge I _ _ w
    · intro v hv
      simp [hF, hv]
    · rw [base_phi]; exact hb i
  have hQ : ∀ f g, R f g → ∀ i j, (f i = f j ↔ g i = g j) := by
    rintro f g ⟨w, F, _, hg, _⟩ i j
    rw [hg i, hg j]
    constructor
    · intro h; rw [h]
    · intro h
      have h1 := congrArg (φ I F) (eqv.injective h)
      rw [phi_phi, phi_phi] at h1
      exact eqv.symm.injective h1
  have move : ∀ (w : Fin nb) (F : Fin ne → Bool),
      (∀ v, dF I F v = (decide (v = v0) ^^ decide (v = w))) →
      ∀ (f : Fin r → Fin n) (k : Fin r), (∀ i, base (eqv.symm (f i)) ≠ some w) →
      ∀ z : V ne nb, ∃ (w' : Fin nb) (F' : Fin ne → Bool),
        (∀ v, dF I F' v = (decide (v = v0) ^^ decide (v = w'))) ∧
        (∀ i, i ≠ k → φ I F' (eqv.symm (f i)) = φ I F (eqv.symm (f i))) ∧
        (∀ i, i ≠ k → base (eqv.symm (f i)) ≠ some w') ∧
        base z ≠ some w' := by
    intro w F hF f k hb z
    by_cases hz : base z ≠ some w
    · exact ⟨w, F, hF, fun _ _ => rfl, fun i _ => hb i, hz⟩
    have hz' : base z = some w := not_not.1 hz
    let S := (Finset.range nb).filter (fun u => u ≠ w.val ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧
      inc w.val i = inc u i')
    have hS : r ≤ S.card := hnbr w.val w.isLt
    have hmem : ∀ u : S, ∃ (hu : u.val < nb) (j j' : Fin 4), (⟨u.val, hu⟩ : Fin nb) ≠ w ∧
        I w j = I ⟨u.val, hu⟩ j' := by
      intro u
      have h := Finset.mem_filter.1 u.property
      obtain ⟨h1, h2, i, hi, i', hi', e⟩ := h
      rw [Finset.mem_range] at h1
      refine ⟨h1, ⟨i, hi⟩, ⟨i', hi'⟩, ?_, Fin.ext e⟩
      intro k'
      exact h2 (congrArg Fin.val k')
    choose hu j j' hneq hedge using hmem

    have slots : ∀ u : S, ∀ (v : Fin nb) (i : Fin 4), I v i = I w (j u) ↔
        (v = w ∧ i = j u) ∨ (v = ⟨u.val, hu u⟩ ∧ i = j' u) := by
      intro u v i
      constructor
      · intro h
        let P := (Finset.range nb ×ˢ Finset.range 4).filter
          (fun p => inc p.1 p.2 = (I w (j u)).val)
        have hP : P.card = 2 := hdeg _ (I w (j u)).isLt
        have memP : ∀ (a : Fin nb) (b : Fin 4), I a b = I w (j u) → (a.val, b.val) ∈ P := by
          intro a b hab
          refine Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨Finset.mem_range.2 a.isLt, Finset.mem_range.2 b.isLt⟩, ?_⟩
          exact congrArg Fin.val hab
        have h1 := memP w (j u) rfl
        have h2 := memP _ (j' u) (hedge u).symm
        have h3 := memP v i h
        have d12 : (w.val, (j u).val) ≠ (u.val, (j' u).val) := by
          intro k'
          apply hneq u
          exact Fin.ext (congrArg Prod.fst k').symm
        have sub : ({(w.val, (j u).val), (u.val, (j' u).val)} : Finset (ℕ × ℕ)) = P := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact h1
            · rw [Finset.mem_singleton.1 hx]; exact h2
          · rw [hP, Finset.card_pair d12]
        rw [← sub, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h3
        rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
        · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact (hedge u).symm
    let blocks : S → V ne nb → Prop := fun u x =>
      base x = some ⟨u.val, hu u⟩ ∨ ∃ y : Bool, x = .inl (I w (j u), y)
    have uniq : ∀ (u1 u2 : S) (x : V ne nb), blocks u1 x → blocks u2 x → u1 = u2 := by
      intro u1 u2 x h1 h2
      rcases h1 with h1 | ⟨y1, h1⟩
      · rcases h2 with h2 | ⟨y2, h2⟩
        · rw [h1] at h2
          exact Subtype.ext (congrArg Fin.val (Option.some.inj h2))
        · rw [h2] at h1; simp [base] at h1
      · rcases h2 with h2 | ⟨y2, h2⟩
        · rw [h1] at h2; simp [base] at h2
        · rw [h1] at h2
          have e : I w (j u1) = I w (j u2) := (Prod.mk.inj (Sum.inl.inj h2)).1
          have := (slots u2 _ _).1 ((hedge u1).symm.trans e)
          rcases this with ⟨a, _⟩ | ⟨a, _⟩
          · exact absurd a (hneq u1)
          · exact Subtype.ext (congrArg Fin.val a)
    have free : ∃ u : S, ∀ i, i ≠ k → ¬ blocks u (eqv.symm (f i)) := by
      by_contra hcon
      have hcon' : ∀ u : S, ∃ i, i ≠ k ∧ blocks u (eqv.symm (f i)) := by
        intro u
        by_contra h
        exact hcon ⟨u, fun i hi hbl => h ⟨i, hi, hbl⟩⟩
      choose p hp hbl using hcon'
      let p' : S → {i : Fin r // i ≠ k} := fun u => ⟨p u, hp u⟩
      have inj : Function.Injective p' := by
        intro u1 u2 e
        have e' : p u1 = p u2 := congrArg Subtype.val e
        exact uniq u1 u2 _ (hbl u1) (e' ▸ hbl u2)
      have := Fintype.card_le_of_injective p' inj
      rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_subtype_eq] at this
      omega
    obtain ⟨u, hfree⟩ := free
    let e := I w (j u)
    let u' : Fin nb := ⟨u.val, hu u⟩
    let F' : Fin ne → Bool := fun x => F x ^^ decide (x = e)
    have hdelta : ∀ v, dF I (fun x => decide (x = e)) v = (decide (v = w) ^^ decide (v = u')) := by
      intro v
      have d : ∀ i, decide (I v i = e) = decide ((v = w ∧ i = j u) ∨ (v = u' ∧ i = j' u)) :=
        fun i => decide_eq_decide.2 (slots u v i)
      unfold dF
      simp only [d]
      have one : ∀ t : Fin 4, (decide ((0 : Fin 4) = t) ^^ decide ((1 : Fin 4) = t)
          ^^ decide ((2 : Fin 4) = t) ^^ decide ((3 : Fin 4) = t)) = true := by decide
      have hwu : w ≠ u' := fun k' => hneq u k'.symm
      by_cases h1 : v = w
      · subst h1
        simp only [true_and, hwu, false_and, or_false, decide_true, decide_false, Bool.xor_false]
        exact one _
      · by_cases h2 : v = u'
        · subst h2
          simp only [h1, false_and, true_and, false_or, decide_true, decide_false, Bool.false_xor]
          exact one _
        · simp [h1, h2]
    have hF' : ∀ v, dF I F' v = (decide (v = v0) ^^ decide (v = u')) := by
      intro v
      have lin : dF I F' v = (dF I F v ^^ dF I (fun x => decide (x = e)) v) := by
        unfold dF
        simp only [F']
        have l : ∀ a b c d a' b' c' d' : Bool,
            ((a ^^ a') ^^ (b ^^ b') ^^ (c ^^ c') ^^ (d ^^ d'))
              = ((a ^^ b ^^ c ^^ d) ^^ (a' ^^ b' ^^ c' ^^ d')) := by decide
        exact l _ _ _ _ _ _ _ _
      rw [lin, hF, hdelta]
      have l : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide
      exact l _ _ _
    have notu : ∀ i, i ≠ k → base (eqv.symm (f i)) ≠ some u' :=
      fun i hi h => hfree i hi (Or.inl h)
    refine ⟨u', F', hF', ?_, notu, ?_⟩
    · intro i hi
      have h1 := hb i
      have h2 := notu i hi
      have h3 : ∀ y, eqv.symm (f i) ≠ .inl (e, y) :=
        fun y h => hfree i hi (Or.inr ⟨y, h⟩)
      revert h1 h2 h3
      generalize eqv.symm (f i) = x
      intro h1 h2 h3
      have keep : ∀ b : Fin ne, b ≠ e → F' b = F b := by
        intro b hb'
        simp [F', hb']
      rcases x with ⟨a, y⟩ | ⟨v, s, a, b⟩
      · have : a ≠ e := fun h => h3 y (by rw [h])
        simp only [φ, keep a this]
      · have : ∀ t, I v t ≠ e := by
          intro t h
          rcases (slots u v t).1 h with ⟨h4, _⟩ | ⟨h4, _⟩
          · exact h1 (by simp [base, h4])
          · exact h2 (by simp [base, h4, u'])
        simp only [φ, keep _ (this _)]
    · rw [hz']
      intro h
      exact hneq u (Option.some.inj h).symm
  have step : ∀ f g, R f g → ∀ (k : Fin r) (z : V ne nb), ∃ (w' : Fin nb) (F' : Fin ne → Bool),
      base z ≠ some w' ∧ ∀ a b : Fin n, eqv.symm a = z ∨ base (eqv.symm a) = base z →
        base (eqv.symm a) = base z → b = eqv (φ I F' (eqv.symm a)) →
        R (Function.update f k a) (Function.update g k b) := by
    rintro f g ⟨w, F, hF, hg, hb⟩ k z
    obtain ⟨w', F', h1, h2, h3, h4⟩ := move w F hF f k hb z
    refine ⟨w', F', h4, fun a b _ ha hbb => ⟨w', F', h1, ?_, ?_⟩⟩
    · intro i
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact hbb
      · simp only [Function.update_of_ne hi]
        rw [h2 i hi]; exact hg i
    · intro i
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; rw [ha]; exact h4
      · simp only [Function.update_of_ne hi]
        exact h3 i hi
  have hforth : ∀ f g, R f g → ∀ k z, ∃ z', R (Function.update f k z) (Function.update g k z') := by
    intro f g h k z
    obtain ⟨w', F', _, hs⟩ := step f g h k (eqv.symm z)
    exact ⟨_, hs z _ (Or.inl rfl) rfl rfl⟩
  have hback : ∀ f g, R f g → ∀ k z', ∃ z, R (Function.update f k z) (Function.update g k z') := by
    intro f g h k z'
    obtain ⟨w', F', _, hs⟩ := step f g h k (eqv.symm z')
    have hbase : base (eqv.symm (eqv (φ I F' (eqv.symm z')))) = base (eqv.symm z') := by
      rw [eqv.symm_apply_apply, base_phi]
    refine ⟨eqv (φ I F' (eqv.symm z')), hs _ _ (Or.inr hbase) hbase ?_⟩
    rw [eqv.symm_apply_apply, phi_phi, eqv.apply_symm_apply]

  let p0 : V ne nb := .inl (⟨0, hne⟩, false)
  have start : R (fun _ => eqv p0) (fun _ => eqv p0) := by
    refine ⟨v0, fun _ => false, ?_, ?_, ?_⟩
    · intro v; simp [dF]
    · intro i
      simp [p0, φ]
    · intro i
      simp [p0, base]
  have upd : ∀ (S : Finset (Fin r)) (k : Fin r) (f : Fin r → Fin n),
      (fun i => if i ∈ insert k S then f i else eqv p0)
        = Function.update (fun i => if i ∈ S then f i else eqv p0) k (f k) := by
    intro S k f
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi, hi]
  have htot : ∀ f, ∃ g, R f g := by
    intro f
    have : ∀ S : Finset (Fin r), ∃ g, R (fun i => if i ∈ S then f i else eqv p0) g := by
      intro S
      induction S using Finset.induction with
      | empty => exact ⟨_, by simpa using start⟩
      | insert k S _ ih =>
        obtain ⟨g, hg⟩ := ih
        obtain ⟨z', hz⟩ := hforth _ _ hg k (f k)
        rw [← upd] at hz
        exact ⟨_, hz⟩
    simpa using this Finset.univ
  have htot' : ∀ g, ∃ f, R f g := by
    intro g
    have : ∀ S : Finset (Fin r), ∃ f, R f (fun i => if i ∈ S then g i else eqv p0) := by
      intro S
      induction S using Finset.induction with
      | empty => exact ⟨_, by simpa using start⟩
      | insert k S _ ih =>
        obtain ⟨f, hf⟩ := ih
        obtain ⟨z, hz⟩ := hback _ _ hf k (g k)
        rw [← upd] at hz
        exact ⟨_, hz⟩
    simpa using this Finset.univ

  have hgood : ∀ rl ∈ rules, good r rl := by
    unfold WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact wf_good r _ _ rules hwf.2
  have same := answer_eq n r m m' R hE hQ hforth hback htot htot' rules hgood
  have right : ∀ x, x < 2 ^ (n * (n - 1) / 2) → answer n r x rules = threeCol n x := by
    intro x hx
    unfold rightTo at hright
    rw [List.all_eq_true] at hright
    have h1 := hright (n - 1) (List.mem_range.2 (by omega))
    have e : n - 1 + 1 = n := by omega
    simp only [e] at h1
    rw [List.all_eq_true] at h1
    exact beq_iff_eq.1 (h1 x (List.mem_range.2 hx))
  rw [right m hm, right m' hm', col, nocol] at same
  exact Bool.noConfusion same
