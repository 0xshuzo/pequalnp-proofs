import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24604

  open PEqualNP.UniformTemplate (dig setDig adj maskOf getRel evalRule Rule wfAux)

  def pi (n : ℕ) (σ : ℕ → ℕ) : ℕ → ℕ → ℕ
    | 0, _ => 0
    | r + 1, t => σ (t % n) + n * pi n σ r (t / n)

  lemma dig_one (n t : ℕ) : dig n t 1 = t % n := by
    simp [dig]

  lemma dig_succ (n t a : ℕ) : dig n t (a + 2) = dig n (t / n) (a + 1) := by
    show (t / n ^ (a + 1)) % n = ((t / n) / n ^ a) % n
    rw [Nat.div_div_eq_div_mul, pow_succ']

  lemma dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ hn

  lemma setDig_one (n t v : ℕ) : setDig n t 1 v = n * (t / n) + v := by
    have h := Nat.mod_add_div t n
    simp only [setDig, dig, Nat.sub_self, pow_zero, mul_one, Nat.div_one]
    omega

  lemma setDig_succ (n t a v : ℕ) : setDig n t (a + 2) v = n * setDig n (t / n) (a + 1) v + t % n := by
    have hD : dig n (t / n) (a + 1) * n ^ a ≤ t / n := by
      show ((t / n) / n ^ a % n) * n ^ a ≤ t / n
      calc ((t / n) / n ^ a % n) * n ^ a ≤ ((t / n) / n ^ a) * n ^ a :=
            Nat.mul_le_mul_right _ (Nat.mod_le _ _)
        _ ≤ t / n := Nat.div_mul_le_self _ _
    have hd : dig n t (a + 2) = dig n (t / n) (a + 1) := dig_succ n t a
    have h := Nat.mod_add_div t n
    show t - dig n t (a + 2) * n ^ (a + 1) + v * n ^ (a + 1)
        = n * (t / n - dig n (t / n) (a + 1) * n ^ a + v * n ^ a) + t % n
    rw [hd, pow_succ]
    have e1 : dig n (t / n) (a + 1) * (n ^ a * n) = n * (dig n (t / n) (a + 1) * n ^ a) := by ring
    have e2 : v * (n ^ a * n) = n * (v * n ^ a) := by ring
    rw [e1, e2]
    have h3 : n * (dig n (t / n) (a + 1) * n ^ a) ≤ n * (t / n) := Nat.mul_le_mul_left _ hD
    have h4 : n * (t / n - dig n (t / n) (a + 1) * n ^ a + v * n ^ a)
        = n * (t / n) - n * (dig n (t / n) (a + 1) * n ^ a) + n * (v * n ^ a) := by
      rw [Nat.mul_add]
      congr 1
      first | exact Nat.mul_sub _ _ _ | exact Nat.mul_sub_le _ _ | exact Nat.mul_sub_left_distrib _ _ _
    rw [h4]
    omega

  lemma div_lt_pow (n r t : ℕ) (hn : 1 ≤ n) (ht : t < n ^ (r + 1)) : t / n < n ^ r := by
    rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
    exact ht

  lemma pi_mod_div (n : ℕ) (σ : ℕ → ℕ) (hn : 1 ≤ n) (hσ : ∀ u, u < n → σ u < n) (r t : ℕ) :
      pi n σ (r + 1) t % n = σ (t % n) ∧ pi n σ (r + 1) t / n = pi n σ r (t / n) := by
    have he : t % n < n := Nat.mod_lt _ (by omega)
    have hσe := hσ _ he
    have hpi : pi n σ (r + 1) t = σ (t % n) + n * pi n σ r (t / n) := rfl
    constructor
    · rw [hpi, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hσe
    · rw [hpi, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hσe]
      simp

  lemma pi_main (n : ℕ) (σ : ℕ → ℕ) (hn : 1 ≤ n) (hσ : ∀ u, u < n → σ u < n) (r : ℕ) :
      ∀ t, t < n ^ r → pi n σ r t < n ^ r ∧
        (∀ a, 1 ≤ a → a ≤ r → dig n (pi n σ r t) a = σ (dig n t a)) ∧
        (∀ a v, 1 ≤ a → a ≤ r → v < n →
          setDig n t a v < n ^ r ∧ pi n σ r (setDig n t a v) = setDig n (pi n σ r t) a (σ v)) := by
    induction r with
    | zero =>
      intro t ht
      refine ⟨by simp [pi], ?_, ?_⟩
      · intro a ha1 ha2
        exact absurd ha2 (by omega)
      · intro a v ha1 ha2
        exact absurd ha2 (by omega)
    | succ r ih =>
      intro t ht
      have hn0 : 0 < n := by omega
      have hu := div_lt_pow n r t hn ht
      have he : t % n < n := Nat.mod_lt _ hn0
      obtain ⟨ihb, ihd, ihs⟩ := ih (t / n) hu
      have hpi : pi n σ (r + 1) t = σ (t % n) + n * pi n σ r (t / n) := rfl
      have hσe := hσ _ he
      obtain ⟨hmod, hdiv⟩ := pi_mod_div n σ hn hσ r t
      have hbound : pi n σ (r + 1) t < n ^ (r + 1) := by
        rw [hpi, pow_succ]
        have h2 : n * (pi n σ r (t / n) + 1) ≤ n * n ^ r := Nat.mul_le_mul_left n ihb
        nlinarith [h2, hσe]
      refine ⟨hbound, ?_, ?_⟩
      · intro a ha1 ha2
        obtain rfl | ⟨a, rfl⟩ : a = 1 ∨ ∃ b, a = b + 2 := (by by_cases h : a = 1; exact Or.inl h; exact Or.inr ⟨a - 2, by omega⟩)
        · rw [dig_one, dig_one, hmod]
        · rw [dig_succ n _ a, dig_succ n t a, hdiv]
          exact ihd (a + 1) (by omega) (by omega)
      · intro a v ha1 ha2 hv
        obtain rfl | ⟨a, rfl⟩ : a = 1 ∨ ∃ b, a = b + 2 := (by by_cases h : a = 1; exact Or.inl h; exact Or.inr ⟨a - 2, by omega⟩)
        · rw [setDig_one, setDig_one]
          have e1 : (n * (t / n) + v) % n = v := by
            rw [add_comm, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hv
          have e2 : (n * (t / n) + v) / n = t / n := by
            rw [add_comm, Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt hv]; simp
          refine ⟨?_, ?_⟩
          · rw [pow_succ]
            have h2 : n * (t / n + 1) ≤ n * n ^ r := Nat.mul_le_mul_left n hu
            nlinarith [h2, hv]
          · show σ ((n * (t / n) + v) % n) + n * pi n σ r ((n * (t / n) + v) / n)
                = n * (pi n σ (r + 1) t / n) + σ v
            rw [e1, e2, hdiv]
            ring
        · rw [setDig_succ n t a v, setDig_succ n (pi n σ (r + 1) t) a (σ v)]
          obtain ⟨hs1, hs2⟩ := ihs (a + 1) v (by omega) (by omega) hv
          have e1 : (n * setDig n (t / n) (a + 1) v + t % n) % n = t % n := by
            rw [add_comm, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt he
          have e2 : (n * setDig n (t / n) (a + 1) v + t % n) / n = setDig n (t / n) (a + 1) v := by
            rw [add_comm, Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt he]; simp
          refine ⟨?_, ?_⟩
          · rw [pow_succ]
            have h2 : n * (setDig n (t / n) (a + 1) v + 1) ≤ n * n ^ r := Nat.mul_le_mul_left n hs1
            nlinarith [h2, he]
          · show σ ((n * setDig n (t / n) (a + 1) v + t % n) % n)
                + n * pi n σ r ((n * setDig n (t / n) (a + 1) v + t % n) / n)
                = n * setDig n (pi n σ (r + 1) t / n) (a + 1) (σ v) + pi n σ (r + 1) t % n
            rw [e1, e2, hdiv, hmod, hs2]
            ring

  lemma pi_inj (n : ℕ) (σ : ℕ → ℕ) (hn : 1 ≤ n) (hσ : ∀ u, u < n → σ u < n)
      (hinj : ∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v) (r : ℕ) :
      ∀ t t', t < n ^ r → t' < n ^ r → pi n σ r t = pi n σ r t' → t = t' := by
    induction r with
    | zero =>
      intro t t' h h' _
      rw [pow_zero] at h h'
      omega
    | succ r ih =>
      intro t t' ht ht' h
      have hu := div_lt_pow n r t hn ht
      have hu' := div_lt_pow n r t' hn ht'
      obtain ⟨m1, d1⟩ := pi_mod_div n σ hn hσ r t
      obtain ⟨m2, d2⟩ := pi_mod_div n σ hn hσ r t'
      have hm : t % n = t' % n := by
        apply hinj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        rw [← m1, ← m2, h]
      have hd : t / n = t' / n := by
        apply ih _ _ hu hu'
        rw [← d1, ← d2, h]
      have h1 := Nat.mod_add_div t n
      have h2 := Nat.mod_add_div t' n
      rw [hm, hd] at h1
      omega

  lemma surj_of_inj (f : ℕ → ℕ) (N : ℕ) (hf : ∀ t, t < N → f t < N)
      (hi : ∀ t t', t < N → t' < N → f t = f t' → t = t') : ∀ i, i < N → ∃ t, t < N ∧ f t = i := by
    have hinj : Set.InjOn f (Finset.range N : Set ℕ) := fun t ht t' ht' h =>
      hi t t' (by simpa using ht) (by simpa using ht') h
    have hsub : (Finset.range N).image f ⊆ Finset.range N := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨t, ht, rfl⟩ := hx
      exact hf t ht
    have hcard : (Finset.range N).image f = Finset.range N :=
      Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injOn hinj).ge
    intro i hi'
    have : i ∈ (Finset.range N).image f := by rw [hcard]; simpa using hi'
    simp only [Finset.mem_image, Finset.mem_range] at this
    obtain ⟨t, ht, h⟩ := this
    exact ⟨t, ht, h⟩

  lemma maskOf_succ (N : ℕ) (p : ℕ → Bool) :
      maskOf (N + 1) p = if p N = true then maskOf N p ||| (1 <<< N) else maskOf N p := by
    unfold maskOf
    rw [List.range_succ, List.foldl_append]
    by_cases h : p N = true <;> simp [h]

  lemma maskOf_testBit (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
      (maskOf N p).testBit i = (decide (i < N) && p i) := by
    induction N with
    | zero => simp [maskOf]
    | succ N ih =>
      rw [maskOf_succ]
      by_cases h : p N = true
      · rw [if_pos h, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
        rcases lt_trichotomy i N with h1 | h1 | h1
        · simp [h1, show i < N + 1 by omega, show N ≠ i by omega]
        · subst h1; simp [h]
        · simp [show ¬ i < N by omega, show ¬ i < N + 1 by omega, show N ≠ i by omega]
      · rw [if_neg h, ih]
        have hf : p N = false := by simpa using h
        by_cases hi : i = N
        · subst hi; simp [hf]
        · have : i < N + 1 ↔ i < N := by omega
          simp [this]

  lemma maskOf_good (N : ℕ) (p : ℕ → Bool) : ∀ i, N ≤ i → (maskOf N p).testBit i = false := by
    intro i hi
    rw [maskOf_testBit]
    simp [show ¬ i < N by omega]

  def Rel (n r : ℕ) (σ : ℕ → ℕ) (w w' : ℕ) : Prop :=
    (∀ i, n ^ r ≤ i → w.testBit i = false) ∧ (∀ i, n ^ r ≤ i → w'.testBit i = false) ∧
      ∀ t, t < n ^ r → w'.testBit (pi n σ r t) = w.testBit t

  def LRel (n r : ℕ) (σ : ℕ → ℕ) (l l' : List ℕ) : Prop :=
    l.length = l'.length ∧ ∀ k, Rel n r σ (l.getD k 0) (l'.getD k 0)

  lemma rel_zero (n r : ℕ) (σ : ℕ → ℕ) : Rel n r σ 0 0 :=
    ⟨fun i _ => by simp, fun i _ => by simp, fun t _ => by simp⟩

  lemma getD_app (l : List ℕ) (x k : ℕ) :
      (l ++ [x]).getD k 0 = if k < l.length then l.getD k 0 else if k = l.length then x else 0 := by
    induction l generalizing k with
    | nil => cases k <;> simp
    | cons y ys ih =>
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, ih]

  lemma step (n r m m' : ℕ) (σ : ℕ → ℕ) (hn : 1 ≤ n) (hσ : ∀ u, u < n → σ u < n)
      (hinj : ∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v)
      (hadj : ∀ u v : ℕ, u < n → v < n → adj m' (σ u) (σ v) = adj m u v)
      (rl : Rule) (d j : ℕ) (hv : wfAux r d false j [rl] = true) (prv prv' cur cur' : List ℕ)
      (hp : LRel n r σ prv prv') (hc : LRel n r σ cur cur') :
      Rel n r σ (evalRule n r m prv cur rl) (evalRule n r m' prv' cur' rl) := by
    have hP := pi_main n σ hn hσ r
    have hlt : ∀ t, t < n ^ r → pi n σ r t < n ^ r := fun t ht => (hP t ht).1
    have hdg : ∀ t a, t < n ^ r → 1 ≤ a → a ≤ r → dig n (pi n σ r t) a = σ (dig n t a) :=
      fun t a ht h1 h2 => (hP t ht).2.1 a h1 h2
    cases rl with
    | E a b =>
      have hab : 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r := by
        simp [wfAux] at hv; omega
      show Rel n r σ (maskOf (n ^ r) fun t => adj m (dig n t a) (dig n t b))
        (maskOf (n ^ r) fun t => adj m' (dig n t a) (dig n t b))
      refine ⟨maskOf_good _ _, maskOf_good _ _, ?_⟩
      intro t ht
      rw [maskOf_testBit, maskOf_testBit, decide_eq_true ht, decide_eq_true (hlt t ht),
        Bool.true_and, Bool.true_and]
      show adj m' (dig n (pi n σ r t) a) (dig n (pi n σ r t) b) = adj m (dig n t a) (dig n t b)
      rw [hdg t a ht hab.1 hab.2.1, hdg t b ht hab.2.2.1 hab.2.2.2]
      exact hadj _ _ (dig_lt n t a hn) (dig_lt n t b hn)
    | eq a b =>
      have hab : 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r := by
        simp [wfAux] at hv; omega
      show Rel n r σ (maskOf (n ^ r) fun t => dig n t a == dig n t b)
        (maskOf (n ^ r) fun t => dig n t a == dig n t b)
      refine ⟨maskOf_good _ _, maskOf_good _ _, ?_⟩
      intro t ht
      rw [maskOf_testBit, maskOf_testBit, decide_eq_true ht, decide_eq_true (hlt t ht),
        Bool.true_and, Bool.true_and]
      show (dig n (pi n σ r t) a == dig n (pi n σ r t) b) = (dig n t a == dig n t b)
      rw [hdg t a ht hab.1 hab.2.1, hdg t b ht hab.2.2.1 hab.2.2.2]
      have hx := dig_lt n t a hn
      have hy := dig_lt n t b hn
      by_cases h : dig n t a = dig n t b
      · rw [h]; simp
      · have h' : σ (dig n t a) ≠ σ (dig n t b) := fun e => h (hinj _ _ hx hy e)
        simp [h, h']
    | lt a b =>
      simp [wfAux] at hv
    | and i k =>
      obtain ⟨g1, g1', e1⟩ := hc.2 (i - 1)
      obtain ⟨g2, g2', e2⟩ := hc.2 (k - 1)
      show Rel n r σ (cur.getD (i - 1) 0 &&& cur.getD (k - 1) 0)
        (cur'.getD (i - 1) 0 &&& cur'.getD (k - 1) 0)
      refine ⟨?_, ?_, ?_⟩
      · intro i' hi'; rw [Nat.testBit_and, g1 i' hi']; rfl
      · intro i' hi'; rw [Nat.testBit_and, g1' i' hi']; rfl
      · intro t ht
        rw [Nat.testBit_and, Nat.testBit_and, e1 t ht, e2 t ht]
    | or i k =>
      obtain ⟨g1, g1', e1⟩ := hc.2 (i - 1)
      obtain ⟨g2, g2', e2⟩ := hc.2 (k - 1)
      show Rel n r σ (cur.getD (i - 1) 0 ||| cur.getD (k - 1) 0)
        (cur'.getD (i - 1) 0 ||| cur'.getD (k - 1) 0)
      refine ⟨?_, ?_, ?_⟩
      · intro i' hi'; rw [Nat.testBit_or, g1 i' hi', g2 i' hi']; rfl
      · intro i' hi'; rw [Nat.testBit_or, g1' i' hi', g2' i' hi']; rfl
      · intro t ht
        rw [Nat.testBit_or, Nat.testBit_or, e1 t ht, e2 t ht]
    | not i =>
      obtain ⟨g1, g1', e1⟩ := hc.2 (i - 1)
      show Rel n r σ ((2 ^ (n ^ r) - 1) ^^^ cur.getD (i - 1) 0)
        ((2 ^ (n ^ r) - 1) ^^^ cur'.getD (i - 1) 0)
      refine ⟨?_, ?_, ?_⟩
      · intro i' hi'
        rw [Nat.testBit_xor, g1 i' hi', Nat.testBit_two_pow_sub_one,
          decide_eq_false (by omega : ¬ i' < n ^ r)]
        rfl
      · intro i' hi'
        rw [Nat.testBit_xor, g1' i' hi', Nat.testBit_two_pow_sub_one,
          decide_eq_false (by omega : ¬ i' < n ^ r)]
        rfl
      · intro t ht
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
          Nat.testBit_two_pow_sub_one, e1 t ht, decide_eq_true ht, decide_eq_true (hlt t ht)]
    | ex a i =>
      have ha : 1 ≤ a ∧ a ≤ r := by
        simp [wfAux] at hv; omega
      obtain ⟨g1, g1', e1⟩ := hc.2 (i - 1)
      have hsurj := surj_of_inj σ n hσ hinj
      show Rel n r σ
        (maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit (cur.getD (i - 1) 0) (setDig n t a v))
        (maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit (cur'.getD (i - 1) 0) (setDig n t a v))
      refine ⟨maskOf_good _ _, maskOf_good _ _, ?_⟩
      intro t ht
      rw [maskOf_testBit, maskOf_testBit, decide_eq_true ht, decide_eq_true (hlt t ht),
        Bool.true_and, Bool.true_and]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨v, hv', hb⟩
        obtain ⟨u, hu, rfl⟩ := hsurj v hv'
        refine ⟨u, hu, ?_⟩
        obtain ⟨hb1, hb2⟩ := (hP t ht).2.2 a u ha.1 ha.2 hu
        have := e1 (setDig n t a u) hb1
        rw [← hb2] at hb
        rw [← this]
        exact hb
      · rintro ⟨u, hu, hb⟩
        refine ⟨σ u, hσ u hu, ?_⟩
        obtain ⟨hb1, hb2⟩ := (hP t ht).2.2 a u ha.1 ha.2 hu
        rw [← hb2, e1 _ hb1]
        exact hb
    | prev i =>
      exact hp.2 _

  lemma fold_rel (n r m m' : ℕ) (σ : ℕ → ℕ) (hn : 1 ≤ n) (hσ : ∀ u, u < n → σ u < n)
      (hinj : ∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v)
      (hadj : ∀ u v : ℕ, u < n → v < n → adj m' (σ u) (σ v) = adj m u v) (d : ℕ)
      (L : List Rule) : ∀ (j : ℕ) (prv prv' cur cur' : List ℕ), wfAux r d false j L = true →
        LRel n r σ prv prv' → LRel n r σ cur cur' →
        LRel n r σ (L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
          (L.foldl (fun cur rl => cur ++ [evalRule n r m' prv' cur rl]) cur') := by
    induction L with
    | nil => intro j prv prv' cur cur' _ _ hc; exact hc
    | cons x xs ih =>
      intro j prv prv' cur cur' h hp hc
      have hx : wfAux r d false j [x] = true := by
        have h0 := h
        simp only [wfAux, Bool.and_eq_true, Bool.and_true] at h0 ⊢
        first | exact h0.1 | simp_all
      have hxs : wfAux r d false (j + 1) xs = true := by
        simp only [wfAux, Bool.and_eq_true] at h
        exact h.2
      rw [List.foldl_cons, List.foldl_cons]
      apply ih (j + 1) prv prv' _ _ hxs hp
      have hr := step n r m m' σ hn hσ hinj hadj x d j hx prv prv' cur cur' hp hc
      refine ⟨by simp [hc.1], ?_⟩
      intro k
      rw [getD_app, getD_app, ← hc.1]
      split_ifs
      · exact hc.2 k
      · exact hr
      · exact rel_zero n r σ

  lemma iter_rel (n r m m' : ℕ) (σ : ℕ → ℕ) (hn : 1 ≤ n) (hσ : ∀ u, u < n → σ u < n)
      (hinj : ∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v)
      (hadj : ∀ u v : ℕ, u < n → v < n → adj m' (σ u) (σ v) = adj m u v)
      (rules : List Rule) (hw : wfAux r rules.length false 0 rules = true) (k : ℕ) :
      ∀ prv prv' : List ℕ, LRel n r σ prv prv' →
        LRel n r σ (PEqualNP.UniformTemplate.iter n r m rules k prv)
          (PEqualNP.UniformTemplate.iter n r m' rules k prv') := by
    induction k with
    | zero => intro prv prv' h; exact h
    | succ k ih =>
      intro prv prv' h
      show LRel n r σ (PEqualNP.UniformTemplate.iter n r m rules k (PEqualNP.UniformTemplate.round n r m rules prv))
          (PEqualNP.UniformTemplate.iter n r m' rules k (PEqualNP.UniformTemplate.round n r m' rules prv'))
      apply ih
      exact fold_rel n r m m' σ hn hσ hinj hadj rules.length rules 0 prv prv' [] [] hw h
        ⟨rfl, fun k => by simpa using rel_zero n r σ⟩

  lemma final_eq (n r : ℕ) (σ : ℕ → ℕ) (hn : 1 ≤ n) (hσ : ∀ u, u < n → σ u < n)
      (hinj : ∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v) (w w' : ℕ) (hr : Rel n r σ w w') :
      (w == 2 ^ (n ^ r) - 1) = (w' == 2 ^ (n ^ r) - 1) := by
    obtain ⟨g, g', e⟩ := hr
    have hP := pi_main n σ hn hσ r
    have hlt : ∀ t, t < n ^ r → pi n σ r t < n ^ r := fun t ht => (hP t ht).1
    have hsurj := surj_of_inj (pi n σ r) (n ^ r) hlt (pi_inj n σ hn hσ hinj r)
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n ^ r
      · obtain ⟨t, ht, rfl⟩ := hsurj i hi
        rw [e t ht, h, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
          decide_eq_true ht, decide_eq_true hi]
      · rw [g' i (by omega), Nat.testBit_two_pow_sub_one, decide_eq_false hi]
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n ^ r
      · rw [← e i hi, h, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
          decide_eq_true hi, decide_eq_true (hlt i hi)]
      · rw [g i (by omega), Nat.testBit_two_pow_sub_one, decide_eq_false hi]

  lemma zero_map (L : List Rule) : ∀ k : ℕ, (L.map fun _ => (0 : ℕ)).getD k 0 = 0 := by
    induction L with
    | nil => intro k; simp
    | cons x xs ih => intro k; cases k <;> simp [ih]

  lemma key : (
    ∀ (n r m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (σ : ℕ → ℕ), 1 ≤ n →
      PEqualNP.UniformTemplate.WellFormed r false rules = true →
      (∀ u : ℕ, u < n → σ u < n) →
      (∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v) →
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m' (σ u) (σ v) = PEqualNP.UniformTemplate.adj m u v) →
      PEqualNP.UniformTemplate.answer n r m' rules = PEqualNP.UniformTemplate.answer n r m rules
    ) := by
    intro n r m m' rules σ hn hwf hσ hinj hadj
    have hw : wfAux r rules.length false 0 rules = true := by
      simp only [PEqualNP.UniformTemplate.WellFormed, Bool.and_eq_true] at hwf
      first | exact hwf.2 | simp_all
    have hi := iter_rel n r m m' σ hn hσ hinj hadj rules hw (rules.length * n ^ r)
      (rules.map fun _ => 0) (rules.map fun _ => 0)
      ⟨rfl, fun k => by rw [zero_map]; exact rel_zero n r σ⟩
    have h2 := hi.2 (rules.length - 1)
    simp only [PEqualNP.UniformTemplate.answer]
    exact (final_eq n r σ hn hσ hinj _ _ h2).symm

end PEqualNP.Outside.L_lib_24604

theorem PEqualNP.Outside.L_lib_24604 : (
  ∀ (n r m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (σ : ℕ → ℕ), 1 ≤ n →
    PEqualNP.UniformTemplate.WellFormed r false rules = true →
    (∀ u : ℕ, u < n → σ u < n) →
    (∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v) →
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m' (σ u) (σ v) = PEqualNP.UniformTemplate.adj m u v) →
    PEqualNP.UniformTemplate.answer n r m' rules = PEqualNP.UniformTemplate.answer n r m rules
  ) := by
  exact PEqualNP.Outside.L_lib_24604.key
