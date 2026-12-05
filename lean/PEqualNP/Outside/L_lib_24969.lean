import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24969

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem getD_snoc (l : List Nat) (x : Nat) (i : Nat) :
    (l ++ [x]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then x else 0 := by
  by_cases h1 : i < l.length
  · simp only [h1, ↓reduceIte]
    rw [List.getD_append _ _ _ _ h1]
  · simp only [h1, ↓reduceIte]
    have h2 : l.length ≤ i := by omega
    rw [List.getD_append_right _ _ _ _ h2]
    by_cases h3 : i = l.length
    · simp [h3]
    · simp only [h3, ↓reduceIte]
      have h4 : [x].length ≤ i - l.length := by
        simp
        omega
      exact List.getD_eq_default _ _ h4

theorem getD_zeros (l : List Rule) (i : Nat) : ((l.map fun _ => 0).getD i 0) = 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp

theorem setDig_mod (n u k v : Nat) (hn : 1 ≤ n) (hv : v < n) :
    setDig n u (k + 1) v % n ^ (k + 1) = u % n ^ k + n ^ k * v := by
  have hP : 0 < n ^ k := Nat.pow_pos hn
  have e1 : u = n ^ k * (u / n ^ k) + u % n ^ k := (Nat.div_add_mod u (n ^ k)).symm
  have e2 : u / n ^ k = n * (u / n ^ k / n) + u / n ^ k % n := (Nat.div_add_mod (u / n ^ k) n).symm
  have hr : u % n ^ k < n ^ k := Nat.mod_lt _ hP
  have key : setDig n u (k + 1) v = n ^ k * (n * (u / n ^ k / n) + v) + u % n ^ k := by
    unfold setDig dig
    simp only [Nat.add_sub_cancel]
    generalize u / n ^ k / n = q' at *
    generalize u / n ^ k % n = d at *
    generalize u / n ^ k = q at *
    generalize u % n ^ k = ρ at *
    subst e2
    have e3 : u - d * n ^ k = n ^ k * (n * q') + ρ := by
      rw [e1, Nat.mul_add, Nat.mul_comm (n ^ k) d]
      omega
    rw [e3, Nat.mul_add, Nat.mul_comm (n ^ k) v]
    omega
  rw [key, Nat.mod_pow_succ, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    Nat.mul_add_div hP, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem tot (n r : Nat) (hn : 1 ≤ n) (W : Nat → Nat → Prop)
    (hf : ∀ s t : Nat, W s t → ∀ a v : Nat, 1 ≤ a → a ≤ r → v < n →
      ∃ w : Nat, w < n ∧ W (setDig n s a v) (setDig n t a w))
    (s0 t0 : Nat) (h0 : W s0 t0) (s : Nat) :
    ∀ k, k ≤ r → ∃ u t, W u t ∧ u % n ^ k = s % n ^ k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨s0, t0, h0, by simp [Nat.mod_one]⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, t, hW, hu⟩ := ih (by omega)
    have hv : s / n ^ k % n < n := Nat.mod_lt _ hn
    obtain ⟨w, _, hW'⟩ := hf u t hW (k + 1) (s / n ^ k % n) (by omega) hk hv
    refine ⟨_, _, hW', ?_⟩
    rw [setDig_mod n u k _ hn hv, hu, Nat.mod_pow_succ]

def Sim (N : Nat) (Z : Nat → Nat → Prop) (x y : Nat) : Prop :=
  (∀ t t', Z t t' → x.testBit t = y.testBit t') ∧
  (∀ t, N ≤ t → x.testBit t = false) ∧ (∀ t, N ≤ t → y.testBit t = false)

def Inv (N : Nat) (Z : Nat → Nat → Prop) (s1 s2 : List Nat) : Prop :=
  s1.length = s2.length ∧ ∀ i, Sim N Z (s1.getD i 0) (s2.getD i 0)

theorem sim_zero (N : Nat) (Z : Nat → Nat → Prop) : Sim N Z 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

def okRule (r : Nat) : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .eq a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .lt _ _ => false
  | .ex a _ => decide (1 ≤ a ∧ a ≤ r)
  | _ => true

theorem ok_of_wf (r d : Nat) : ∀ (rules : List Rule) (j : Nat), wfAux r d false j rules = true →
    ∀ rl ∈ rules, okRule r rl = true := by
  intro rules
  induction rules with
  | nil => intro j _ rl hrl; simp at hrl
  | cons r0 rest ih =>
    intro j h rl hrl
    unfold wfAux at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hrl with rfl | hin
    · have h1 := h.1
      cases rl <;> simp_all [okRule]
    · exact ih (j + 1) h.2 rl hin

theorem sim_mask (N : Nat) (Z : Nat → Nat → Prop) (hlt : ∀ s t : Nat, Z s t → s < N ∧ t < N)
    (p q : Nat → Bool) (h : ∀ t t', Z t t' → p t = q t') :
    Sim N Z (maskOf N p) (maskOf N q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t t' hr
    have hl := hlt t t' hr
    rw [testBit_maskOf, testBit_maskOf, h t t' hr]
    simp [hl.1, hl.2]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < N := by omega
    simp [h1]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < N := by omega
    simp [h1]

theorem sim_step (r n m m' : Nat) (Z : Nat → Nat → Prop)
    (hlt : ∀ s t : Nat, Z s t → s < n ^ r ∧ t < n ^ r)
    (hat : ∀ s t : Nat, Z s t → ∀ a b : Nat, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
       adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b)))
    (hforth : ∀ s t : Nat, Z s t → ∀ a v : Nat, 1 ≤ a → a ≤ r → v < n →
      ∃ w : Nat, w < n ∧ Z (setDig n s a v) (setDig n t a w))
    (hback : ∀ s t : Nat, Z s t → ∀ a w : Nat, 1 ≤ a → a ≤ r → w < n →
      ∃ v : Nat, v < n ∧ Z (setDig n s a v) (setDig n t a w))
    (p1 p2 c1 c2 : List Nat) (hp : Inv (n ^ r) Z p1 p2) (hc : Inv (n ^ r) Z c1 c2) (rl : Rule)
    (hok : okRule r rl = true) :
    Sim (n ^ r) Z (evalRule n r m p1 c1 rl) (evalRule n r m' p2 c2 rl) := by
  cases rl with
  | E a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask _ _ hlt
    intro t t' hr
    exact (hat t t' hr a b hok.1.1 hok.1.2 hok.2.1 hok.2.2).2
  | eq a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask _ _ hlt
    intro t t' hr
    have h := (hat t t' hr a b hok.1.1 hok.1.2 hok.2.1 hok.2.2).1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact h
  | lt a b => simp [okRule] at hok
  | and i k =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hk := hc.2 (k - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_and, Nat.testBit_and, hi.1 t t' hr, hk.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_and, hi.2.1 t ht, hk.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_and, hi.2.2 t ht, hk.2.2 t ht]
      rfl
  | or i k =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hk := hc.2 (k - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_or, Nat.testBit_or, hi.1 t t' hr, hk.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_or, hi.2.1 t ht, hk.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_or, hi.2.2 t ht, hk.2.2 t ht]
      rfl
  | not i =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      have hl := hlt t t' hr
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
        hi.1 t t' hr]
      simp [hl.1, hl.2]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.1 t ht]
      have h1 : ¬ t < n ^ r := by omega
      simp [h1]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.2 t ht]
      have h1 : ¬ t < n ^ r := by omega
      simp [h1]
  | ex a i =>
    simp only [okRule, decide_eq_true_eq] at hok
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    apply sim_mask _ _ hlt
    intro t t' hr
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨v', hv', hr'⟩ := hforth t t' hr a v hok.1 hok.2 (List.mem_range.mp hv)
      exact ⟨v', List.mem_range.mpr hv', by rw [← hi.1 _ _ hr']; exact hb⟩
    · rintro ⟨v', hv', hb⟩
      obtain ⟨v, hv, hr'⟩ := hback t t' hr a v' hok.1 hok.2 (List.mem_range.mp hv')
      exact ⟨v, List.mem_range.mpr hv, by rw [hi.1 _ _ hr']; exact hb⟩
  | prev i =>
    unfold evalRule getRel
    exact hp.2 (i - 1)

theorem inv_snoc (N : Nat) (Z : Nat → Nat → Prop) (c1 c2 : List Nat) (x y : Nat)
    (hc : Inv N Z c1 c2) (hxy : Sim N Z x y) :
    Inv N Z (c1 ++ [x]) (c2 ++ [y]) := by
  refine ⟨by simp [hc.1], ?_⟩
  intro i
  rw [getD_snoc, getD_snoc, ← hc.1]
  by_cases h1 : i < c1.length
  · simp only [h1, ↓reduceIte]
    exact hc.2 i
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = c1.length
    · simp only [h2, ↓reduceIte]
      exact hxy
    · simp only [h2, ↓reduceIte]
      exact sim_zero N Z

theorem inv_nil (N : Nat) (Z : Nat → Nat → Prop) : Inv N Z [] [] :=
  ⟨rfl, fun i => by simpa using sim_zero N Z⟩

theorem full_iff (N x : Nat) (hx : ∀ t, N ≤ t → x.testBit t = false) :
    (x == 2 ^ N - 1) = true ↔ ∀ t, t < N → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h1 : t < N
    · rw [h t h1]
      simp [h1]
    · rw [hx t (by omega)]
      simp [h1]

theorem main (r n m m' : Nat) (rules : List Rule) (Z : Nat → Nat → Prop)
    (hwf : WellFormed r false rules = true) (hn : 1 ≤ n)
    (hlt : ∀ s t : Nat, Z s t → s < n ^ r ∧ t < n ^ r)
    (hat : ∀ s t : Nat, Z s t → ∀ a b : Nat, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
       adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b)))
    (hforth : ∀ s t : Nat, Z s t → ∀ a v : Nat, 1 ≤ a → a ≤ r → v < n →
      ∃ w : Nat, w < n ∧ Z (setDig n s a v) (setDig n t a w))
    (hback : ∀ s t : Nat, Z s t → ∀ a w : Nat, 1 ≤ a → a ≤ r → w < n →
      ∃ v : Nat, v < n ∧ Z (setDig n s a v) (setDig n t a w))
    (hne : ∃ s t : Nat, Z s t) :
    answer n r m' rules = answer n r m rules := by
  have hok : ∀ rl ∈ rules, okRule r rl = true := by
    unfold WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact ok_of_wf r rules.length rules 0 hwf.2
  have hfold : ∀ (p1 p2 : List Nat), Inv (n ^ r) Z p1 p2 → ∀ (rs : List Rule),
      (∀ rl ∈ rs, okRule r rl = true) → ∀ c1 c2 : List Nat, Inv (n ^ r) Z c1 c2 →
      Inv (n ^ r) Z (rs.foldl (fun cur rl => cur ++ [evalRule n r m p1 cur rl]) c1)
        (rs.foldl (fun cur rl => cur ++ [evalRule n r m' p2 cur rl]) c2) := by
    intro p1 p2 hp rs
    induction rs with
    | nil => intro _ c1 c2 hc; exact hc
    | cons r0 rest ih =>
      intro hok' c1 c2 hc
      rw [List.foldl_cons, List.foldl_cons]
      apply ih (fun rl hrl => hok' rl (List.mem_cons_of_mem _ hrl))
      exact inv_snoc _ _ c1 c2 _ _ hc
        (sim_step r n m m' Z hlt hat hforth hback p1 p2 c1 c2 hp hc r0 (hok' r0 (List.mem_cons_self ..)))
  have hiter : ∀ (k : Nat) (s1 s2 : List Nat), Inv (n ^ r) Z s1 s2 →
      Inv (n ^ r) Z (iter n r m rules k s1) (iter n r m' rules k s2) := by
    intro k
    induction k with
    | zero => intro s1 s2 h; exact h
    | succ k ih =>
      intro s1 s2 h
      unfold iter
      apply ih
      unfold PEqualNP.UniformTemplate.round
      exact hfold s1 s2 h rules hok [] [] (inv_nil _ _)
  obtain ⟨s0, t0, h0⟩ := hne
  have tot1 : ∀ s, s < n ^ r → ∃ t, Z s t := by
    intro s hs
    obtain ⟨u, t, hW, hu⟩ := tot n r hn Z hforth s0 t0 h0 s r (Nat.le_refl r)
    rw [Nat.mod_eq_of_lt (hlt u t hW).1, Nat.mod_eq_of_lt hs] at hu
    exact ⟨t, hu ▸ hW⟩
  have tot2 : ∀ t, t < n ^ r → ∃ s, Z s t := by
    intro t ht
    obtain ⟨u, s, hW, hu⟩ := tot n r hn (fun a b => Z b a)
      (fun t s h a w h1 h2 h3 => hback s t h a w h1 h2 h3) t0 s0 h0 t r (Nat.le_refl r)
    rw [Nat.mod_eq_of_lt (hlt s u hW).2, Nat.mod_eq_of_lt ht] at hu
    exact ⟨s, hu ▸ hW⟩
  unfold answer
  have hz : Inv (n ^ r) Z (rules.map fun _ => 0) (rules.map fun _ => 0) :=
    ⟨rfl, fun i => by rw [getD_zeros]; exact sim_zero _ _⟩
  have hI := hiter (rules.length * n ^ r) _ _ hz
  have hs := hI.2 (rules.length - 1)
  simp only [getRel]
  rw [Bool.eq_iff_iff, full_iff _ _ hs.2.1, full_iff _ _ hs.2.2]
  constructor
  · intro h t ht
    obtain ⟨t', hr⟩ := tot1 t ht
    rw [hs.1 t t' hr]
    exact h t' (hlt t t' hr).2
  · intro h t' ht'
    obtain ⟨t, hr⟩ := tot2 t' ht'
    rw [← hs.1 t t' hr]
    exact h t (hlt t t' hr).1

end PEqualNP.Outside.L_lib_24969

theorem PEqualNP.Outside.L_lib_24969 : (
  ∀ (r n m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
    PEqualNP.UniformTemplate.WellFormed r false rules = true → 1 ≤ n →
    (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) →
    (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
       PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))) →
    (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) →
    (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) →
    (∃ s t : ℕ, Z s t) →
    PEqualNP.UniformTemplate.answer n r m' rules = PEqualNP.UniformTemplate.answer n r m rules
  ) := by
  intro r n m m' rules Z hwf hn hlt hat hforth hback hne
  exact PEqualNP.Outside.L_lib_24969.main r n m m' rules Z hwf hn hlt hat hforth hback hne
