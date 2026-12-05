import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24640
open PEqualNP.UniformTemplate

theorem tbMask (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem setDig_eq (n t a v : Nat) :
    setDig n t a v = (t / n ^ (a - 1) / n * n + v) * n ^ (a - 1) + t % n ^ (a - 1) := by
  unfold setDig dig
  have h1 := Nat.div_add_mod t (n ^ (a - 1))
  have h2 := Nat.div_add_mod (t / n ^ (a - 1)) n
  generalize t / n ^ (a - 1) = Q at h1 h2 ⊢
  generalize n ^ (a - 1) = p at h1 h2 ⊢
  generalize Q / n = q at h1 h2 ⊢
  generalize Q % n = d at h1 h2 ⊢
  subst h2
  have e1 : p * (n * q + d) = q * n * p + d * p := by ring
  have e2 : (q * n + v) * p = q * n * p + v * p := by ring
  rw [e1] at h1; rw [e2]; omega

theorem dig_setDig {n t a b v : Nat} (hn : 0 < n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hv : v < n) :
    dig n (setDig n t a v) b = if b = a then v else dig n t b := by
  rw [setDig_eq]
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hy : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  have hdiv : ((t / n ^ (a - 1) / n * n + v) * n ^ (a - 1) + t % n ^ (a - 1)) / n ^ (a - 1)
      = t / n ^ (a - 1) / n * n + v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy, Nat.zero_add]
  unfold dig
  rcases lt_trichotomy b a with hba | hba | hba
  · simp only [show ¬ b = a by omega, ↓reduceIte]

    have hpow : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - 1 - b)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hc : 0 < n ^ (b - 1) := pow_pos hn _
    rw [hpow]
    rw [show (t / (n ^ (b - 1) * (n * n ^ (a - 1 - b))) / n * n + v) * (n ^ (b - 1) * (n * n ^ (a - 1 - b)))
        = ((t / (n ^ (b - 1) * (n * n ^ (a - 1 - b))) / n * n + v) * (n * n ^ (a - 1 - b))) * n ^ (b - 1) by ring]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.mod_mul_right_div_self]
    rw [show (t / (n ^ (b - 1) * (n * n ^ (a - 1 - b))) / n * n + v) * (n * n ^ (a - 1 - b))
        = n * ((t / (n ^ (b - 1) * (n * n ^ (a - 1 - b))) / n * n + v) * n ^ (a - 1 - b)) by ring]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]
  · subst hba; simp only [↓reduceIte]; rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  · simp only [show ¬ b = a by omega, ↓reduceIte]
    have hpow : n ^ (b - 1) = n ^ (a - 1) * (n * n ^ (b - 1 - a)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    congr 2
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]

theorem setDig_lt {n r t a v : Nat} (hn : 0 < n) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n)
    (ht : t < n ^ r) : setDig n t a v < n ^ r := by
  rw [setDig_eq]
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hy : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  have hpow : n ^ r = n ^ (r - a) * (n * n ^ (a - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hq : t / n ^ (a - 1) / n < n ^ (r - a) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hn)]
    rw [hpow] at ht; linarith [ht, show n ^ (r - a) * (n * n ^ (a - 1)) = n ^ (r - a) * (n ^ (a - 1) * n) by ring]
  rw [hpow]
  generalize t / n ^ (a - 1) / n = q at hq
  generalize t % n ^ (a - 1) = y at hy
  generalize n ^ (a - 1) = p at hy hp
  generalize n ^ (r - a) = K at hq
  have h1 : (q * n + v) * p + y < (q + 1) * (n * p) := by nlinarith
  have h2 : (q + 1) * (n * p) ≤ K * (n * p) := Nat.mul_le_mul_right _ hq
  omega

def SP (r n n' t t' : Nat) : Prop :=
  ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r → (dig n t a = dig n t b ↔ dig n' t' a = dig n' t' b)

theorem SP_symm {r n n' t t' : Nat} (h : SP r n n' t t') : SP r n' n t' t :=
  fun a b h1 h2 h3 h4 => (h a b h1 h2 h3 h4).symm

def Corr (r n n' w w' : Nat) : Prop :=
  ∀ t t', t < n ^ r → t' < n' ^ r → SP r n n' t t' → w.testBit t = w'.testBit t'

theorem Corr_symm {r n n' w w' : Nat} (h : Corr r n n' w w') : Corr r n' n w' w :=
  fun t t' h1 h2 h3 => (h t' t h2 h1 (SP_symm h3)).symm

def Good (r n w : Nat) : Prop := ∀ t, n ^ r ≤ t → w.testBit t = false

def Rel (r n n' : Nat) (l l' : List Nat) : Prop :=
  ∀ i, Corr r n n' (getRel l i) (getRel l' i) ∧ Good r n (getRel l i) ∧ Good r n' (getRel l' i)

theorem fresh (n' r a t' : Nat) (h : r ≤ n') (ha1 : 1 ≤ a) (har : a ≤ r) :
    ∃ v', v' < n' ∧ ∀ c, 1 ≤ c → c ≤ r → c ≠ a → dig n' t' c ≠ v' := by
  have hcard : (((Finset.Icc 1 r).erase a).image (fun c => dig n' t' c)).card
      < (Finset.range n').card := by
    calc _ ≤ ((Finset.Icc 1 r).erase a).card := Finset.card_image_le
    _ = r - 1 := by rw [Finset.card_erase_of_mem (by simp; omega)]; simp
    _ < n' := by omega
    _ = _ := by simp
  obtain ⟨v', hv', hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨v', by simpa using hv', ?_⟩
  intro c hc1 hcr hca heq
  apply hvS
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_Icc]
  exact ⟨c, ⟨hca, hc1, hcr⟩, heq⟩

theorem SP_set {r n n' t t' a v v' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha1 : 1 ≤ a)
    (hv : v < n) (hv' : v' < n') (hs : SP r n n' t t')
    (hvv : ∀ c, 1 ≤ c → c ≤ r → c ≠ a → (dig n t c = v ↔ dig n' t' c = v')) :
    SP r n n' (setDig n t a v) (setDig n' t' a v') := by
  intro b c hb1 hbr hc1 hcr
  rw [dig_setDig hn ha1 hb1 hv, dig_setDig hn ha1 hc1 hv, dig_setDig hn' ha1 hb1 hv',
    dig_setDig hn' ha1 hc1 hv']
  by_cases hb : b = a <;> by_cases hc : c = a
  · simp [hb, hc]
  · simp only [hb, hc, ↓reduceIte]
    rw [eq_comm, eq_comm (a := v')]; exact hvv c hc1 hcr hc
  · simp only [hb, hc, ↓reduceIte]; exact hvv b hb1 hbr hb
  · simp only [hb, hc, ↓reduceIte]; exact hs b c hb1 hbr hc1 hcr

theorem ex_fwd {r n n' w w' a t t' : Nat} (hn : 0 < n) (hrn : r ≤ n') (ha1 : 1 ≤ a) (har : a ≤ r)
    (hC : Corr r n n' w w') (ht : t < n ^ r) (ht' : t' < n' ^ r) (hs : SP r n n' t t')
    (h : ∃ v, v < n ∧ w.testBit (setDig n t a v) = true) :
    ∃ v', v' < n' ∧ w'.testBit (setDig n' t' a v') = true := by
  obtain ⟨v, hv, hw⟩ := h
  have hn' : 0 < n' := by omega
  by_cases hex : ∃ c, 1 ≤ c ∧ c ≤ r ∧ c ≠ a ∧ dig n t c = v
  · obtain ⟨c0, h1, h2, h3, h4⟩ := hex
    have hv' : dig n' t' c0 < n' := Nat.mod_lt _ hn'
    refine ⟨dig n' t' c0, hv', ?_⟩
    rw [← hC _ _ (setDig_lt hn ha1 har hv ht) (setDig_lt hn' ha1 har hv' ht')
      (SP_set hn hn' ha1 hv hv' hs ?_)]
    · exact hw
    intro c hc1 hcr hca
    rw [← h4]; exact hs c c0 hc1 hcr h1 h2
  · obtain ⟨v', hv', hfr⟩ := fresh n' r a t' hrn ha1 har
    refine ⟨v', hv', ?_⟩
    rw [← hC _ _ (setDig_lt hn ha1 har hv ht) (setDig_lt hn' ha1 har hv' ht')
      (SP_set hn hn' ha1 hv hv' hs ?_)]
    · exact hw
    intro c hc1 hcr hca
    constructor
    · intro he; exact absurd ⟨c, hc1, hcr, hca, he⟩ hex
    · intro he; exact absurd he (hfr c hc1 hcr hca)

def Ok (r : Nat) : Rule → Prop
  | .E _ _ => True
  | .eq a b => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
  | .lt _ _ => False
  | .and _ _ => True
  | .or _ _ => True
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | .not _ => True
  | .prev _ => True

theorem step {r n n' : Nat} (hn : 1 ≤ n) (hn' : 1 ≤ n') (hr : r ≤ n) (hr' : r ≤ n')
    {prv prv' cur cur' : List Nat} (hp : Rel r n n' prv prv') (hc : Rel r n n' cur cur')
    (rl : Rule) (hok : Ok r rl) :
    Corr r n n' (evalRule n r 0 prv cur rl) (evalRule n' r 0 prv' cur' rl) ∧
      Good r n (evalRule n r 0 prv cur rl) ∧ Good r n' (evalRule n' r 0 prv' cur' rl) := by
  cases rl with
  | E a b =>
    refine ⟨fun t t' _ _ _ => ?_, fun t _ => ?_, fun t _ => ?_⟩ <;> simp [evalRule, tbMask, adj]
  | eq a b =>
    obtain ⟨h1, h2, h3, h4⟩ := hok
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht ht' hs
      simp only [evalRule, tbMask, ht, ht', decide_true, Bool.true_and]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact hs a b h1 h2 h3 h4
    · intro t ht; simp [evalRule, tbMask]; omega
    · intro t ht; simp [evalRule, tbMask]; omega
  | lt a b => exact hok.elim
  | and i k =>
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht ht' hs
      simp only [evalRule, Nat.testBit_and]
      rw [(hc i).1 t t' ht ht' hs, (hc k).1 t t' ht ht' hs]
    · intro t ht; simp only [evalRule, Nat.testBit_and]; rw [(hc i).2.1 t ht]; rfl
    · intro t ht; simp only [evalRule, Nat.testBit_and]; rw [(hc i).2.2 t ht]; rfl
  | or i k =>
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht ht' hs
      simp only [evalRule, Nat.testBit_or]
      rw [(hc i).1 t t' ht ht' hs, (hc k).1 t t' ht ht' hs]
    · intro t ht; simp only [evalRule, Nat.testBit_or]; rw [(hc i).2.1 t ht, (hc k).2.1 t ht]; rfl
    · intro t ht; simp only [evalRule, Nat.testBit_or]; rw [(hc i).2.2 t ht, (hc k).2.2 t ht]; rfl
  | not i =>
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht ht' hs
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht, ht', decide_true]
      rw [(hc i).1 t t' ht ht' hs]
    · intro t ht
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      rw [(hc i).2.1 t ht]; simp; omega
    · intro t ht
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      rw [(hc i).2.2 t ht]; simp; omega
  | ex a i =>
    obtain ⟨h1, h2⟩ := hok
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht ht' hs
      simp only [evalRule, tbMask, ht, ht', decide_true, Bool.true_and]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · intro h
        exact ex_fwd (by omega) hr' h1 h2 (hc i).1 ht ht' hs h
      · intro h
        exact ex_fwd (by omega) hr h1 h2 (Corr_symm (hc i).1) ht' ht (SP_symm hs) h
    · intro t ht; simp [evalRule, tbMask]; omega
    · intro t ht; simp [evalRule, tbMask]; omega
  | prev i => exact hp i

theorem zero3 (r n n' : Nat) : Corr r n n' 0 0 ∧ Good r n 0 ∧ Good r n' 0 :=
  ⟨fun _ _ _ _ _ => by simp, fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _⟩

theorem getRel_snoc (l : List Nat) (x i : Nat) :
    getRel (l ++ [x]) i = if i - 1 < l.length then getRel l i
      else if i - 1 = l.length then x else 0 := by
  unfold getRel
  split
  · rw [List.getD_append _ _ _ _ (by assumption)]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    split
    · rw [show i - 1 - l.length = 0 by omega]; rfl
    · rw [show i - 1 - l.length = (i - 1 - l.length - 1) + 1 by omega]; simp

theorem Rel_snoc {r n n' : Nat} {l l' : List Nat} {x x' : Nat} (hl : l.length = l'.length)
    (h : Rel r n n' l l') (hx : Corr r n n' x x' ∧ Good r n x ∧ Good r n' x') :
    Rel r n n' (l ++ [x]) (l' ++ [x']) := by
  intro i
  rw [getRel_snoc, getRel_snoc, ← hl]
  split
  · exact h i
  · split
    · exact hx
    · exact zero3 r n n'

theorem round_rel {r n n' : Nat} (hn : 1 ≤ n) (hn' : 1 ≤ n') (hr : r ≤ n) (hr' : r ≤ n')
    {prv prv' : List Nat} (hp : Rel r n n' prv prv') :
    ∀ (L : List Rule) (cur cur' : List Nat), (∀ rl ∈ L, Ok r rl) → cur.length = cur'.length →
      Rel r n n' cur cur' →
      Rel r n n' (L.foldl (fun cur rl => cur ++ [evalRule n r 0 prv cur rl]) cur)
        (L.foldl (fun cur rl => cur ++ [evalRule n' r 0 prv' cur rl]) cur') := by
  intro L
  induction L with
  | nil => intro cur cur' _ _ h; exact h
  | cons rl L ih =>
    intro cur cur' hok hl h
    simp only [List.foldl_cons]
    apply ih
    · intro x hx; exact hok x (List.mem_cons_of_mem _ hx)
    · simp [hl]
    · exact Rel_snoc hl h (step hn hn' hr hr' hp h rl (hok rl List.mem_cons_self))

theorem Rel_nil (r n n' : Nat) : Rel r n n' [] [] := by
  intro i; unfold getRel; simp only [List.getD_nil]; exact zero3 r n n'

theorem iter_rel {r n n' : Nat} (hn : 1 ≤ n) (hn' : 1 ≤ n') (hr : r ≤ n) (hr' : r ≤ n')
    (T : List Rule) (hok : ∀ rl ∈ T, Ok r rl) :
    ∀ k (s s' : List Nat), Rel r n n' s s' → Rel r n n' (iter n r 0 T k s) (iter n' r 0 T k s') := by
  intro k
  induction k with
  | zero => intro s s' h; exact h
  | succ k ih =>
    intro s s' h
    simp only [iter]
    apply ih
    exact round_rel hn hn' hr hr' h T [] [] hok rfl (Rel_nil r n n')

theorem wf_ok (r d : Nat) : ∀ (T : List Rule) (j : Nat), wfAux r d false j T = true →
    ∀ rl ∈ T, Ok r rl := by
  intro T
  induction T with
  | nil => intro j _ rl h; simp at h
  | cons x T ih =>
    intro j h rl hm
    unfold wfAux at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | he
    · subst he
      have h1 := h.1
      cases rl <;> simp_all [Ok]
    · exact ih _ h.2 rl he

theorem map_zero_rel (r n n' : Nat) (T : List Rule) :
    Rel r n n' (T.map fun _ => 0) (T.map fun _ => 0) := by
  have hz : ∀ i, getRel (T.map fun _ => (0 : Nat)) i = 0 := by
    intro i; unfold getRel
    rw [List.getD_eq_getElem?_getD]; simp
  intro i; rw [hz]; exact zero3 r n n'

theorem hexd (n t c : Nat) : ∃ c0, dig n t (c0 + 1) = dig n t c :=
  ⟨c - 1, by unfold dig; congr 3⟩

def firstIdx (n t c : Nat) : Nat := Nat.find (hexd n t c)

theorem firstIdx_le (n t c : Nat) : firstIdx n t c ≤ c - 1 :=
  Nat.find_min' (hexd n t c) (by unfold dig; congr 3)

theorem firstIdx_iff (n t b c : Nat) : firstIdx n t b = firstIdx n t c ↔ dig n t b = dig n t c := by
  have sb := Nat.find_spec (hexd n t b)
  have sc := Nat.find_spec (hexd n t c)
  constructor
  · intro h
    unfold firstIdx at h
    rw [← sb, ← sc, h]
  · intro h
    apply le_antisymm
    · exact Nat.find_min' (hexd n t b) (by unfold firstIdx; rw [sc, h])
    · exact Nat.find_min' (hexd n t c) (by unfold firstIdx; rw [sb, h])

def bld (n' : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => setDig n' (bld n' g j) (j + 1) (g (j + 1))

theorem bld_spec {n' r : Nat} (hn' : 0 < n') (g : Nat → Nat) (hg : ∀ c, 1 ≤ c → c ≤ r → g c < n') :
    ∀ j, j ≤ r → bld n' g j < n' ^ r ∧ ∀ c, 1 ≤ c → c ≤ j → dig n' (bld n' g j) c = g c := by
  intro j
  induction j with
  | zero => intro _; exact ⟨pow_pos hn' _, fun c h1 h2 => by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hgj := hg (j + 1) (by omega) hj
    refine ⟨setDig_lt hn' (by omega) hj hgj h1, ?_⟩
    intro c hc1 hc2
    simp only [bld]
    rw [dig_setDig hn' (by omega) hc1 hgj]
    split
    · subst_vars; rfl
    · exact h2 c hc1 (by omega)

theorem realize {r n n' t : Nat} (hn' : 0 < n') (hr' : r ≤ n') :
    ∃ t', t' < n' ^ r ∧ SP r n n' t t' := by
  obtain ⟨h1, h2⟩ := bld_spec hn' (firstIdx n t)
    (fun c hc1 hcr => by have := firstIdx_le n t c; omega) r le_rfl
  refine ⟨_, h1, ?_⟩
  intro a b ha1 har hb1 hbr
  rw [h2 a ha1 har, h2 b hb1 hbr, firstIdx_iff]

theorem full_iff {r n w : Nat} (hG : Good r n w) :
    w = 2 ^ (n ^ r) - 1 ↔ ∀ t, t < n ^ r → w.testBit t = true := by
  constructor
  · intro h t ht; subst h; simp [Nat.testBit_two_pow_sub_one, ht]
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ r
    · simp [ht, h t ht]
    · simp only [ht, decide_false]; exact hG t (by omega)

end PEqualNP.Outside.L_lib_24640

open PEqualNP.Outside.L_lib_24640 in
theorem PEqualNP.Outside.L_lib_24640 : ∀ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r false T = true →
  ∀ n n' k : ℕ, 1 ≤ n → 1 ≤ n' → r ≤ n → r ≤ n' →
    (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r 0 T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) =
    (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n' r 0 T k (T.map fun _ => 0)) T.length == 2 ^ (n' ^ r) - 1) := by
  intro r T hwf n n' k hn hn' hr hr'
  have hok : ∀ rl ∈ T, Ok r rl := by
    unfold PEqualNP.UniformTemplate.WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact wf_ok r T.length T 0 hwf.2
  obtain ⟨hC, hG, hG'⟩ := iter_rel hn hn' hr hr' T hok k _ _ (map_zero_rel r n n' T) T.length
  revert hC hG hG'
  generalize PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r 0 T k (T.map fun _ => 0)) T.length = w
  generalize PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n' r 0 T k (T.map fun _ => 0)) T.length = w'
  intro hC hG hG'
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  rw [full_iff hG, full_iff hG']
  constructor
  · intro hall t' ht'
    obtain ⟨t, ht, hs⟩ := realize (r := r) (n := n') (t := t') (by omega) hr
    rw [← hC t t' ht ht' (SP_symm hs)]; exact hall t ht
  · intro hall t ht
    obtain ⟨t', ht', hs⟩ := realize (r := r) (n := n) (t := t) (by omega) hr'
    rw [hC t t' ht ht' hs]; exact hall t' ht'
