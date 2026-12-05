import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25102_aux

open PEqualNP.UniformTemplate

def T : List Rule := [
  .prev 13, .eq 2 3, .and 1 2, .ex 2 3,
  .eq 1 2, .eq 3 2, .not 6, .E 3 2, .not 8, .and 7 9,
  .and 4 10, .ex 3 11, .or 5 12,
  .not 13, .ex 2 14, .ex 1 15
]

lemma T_wf : WellFormed 3 false T = true := by decide
lemma T_len : T.length ≤ 20 := by decide

private lemma testBit_maskOf_step (acc : ℕ) (p : ℕ → Bool) (k t : ℕ) :
    (if p k then acc ||| (1 <<< k) else acc).testBit t =
      (acc.testBit t || (decide (t = k) && p k)) := by
  by_cases hpk : p k = true
  · simp only [hpk, ↓reduceIte, Bool.and_true, Nat.testBit_lor, Nat.testBit_shiftLeft]
    by_cases htk : t = k
    · subst htk; simp
    · by_cases hlt : t < k
      · simp [htk, Nat.not_le_of_lt hlt]
      · have hgt : t - k ≠ 0 := by omega
        simp [htk, Nat.le_of_not_lt hlt, Nat.testBit_one_eq_true_iff_self_eq_zero, hgt]
  · have hpf : p k = false := Bool.eq_false_iff.mpr hpk
    simp [hpf]

private lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, testBit_maskOf_step, ih]
    by_cases hlt : t < k
    · have hne : t ≠ k := by omega
      have hlt' : t < k + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : t = k
      · subst heq; simp
      · have hge : ¬ t < k + 1 := by omega
        simp [hlt, heq, hge]

private lemma eq_mask_iff (N x : ℕ) (hhi : ∀ t, N ≤ t → x.testBit t = false) :
    (x == 2 ^ N - 1) = true ↔ ∀ t, t < N → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht; rw [h, Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
  · intro hall
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, hall t ht]
    · simp [ht, hhi t (Nat.le_of_not_lt ht)]

private lemma testBit_not_mask (N x t : ℕ) :
    ((2 ^ N - 1) ^^^ x).testBit t = (decide (t < N) != x.testBit t) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

private lemma setDig_decomp (n t a v : ℕ) (hn : 0 < n) :
    setDig n t a v =
      (t / (n ^ (a - 1) * n)) * (n ^ (a - 1) * n) + v * n ^ (a - 1) + t % n ^ (a - 1) := by
  unfold setDig dig
  set P := n ^ (a - 1)
  have h1 : t = (t / P) * P + t % P := by have := Nat.div_add_mod t P; rw [Nat.mul_comm] at this; omega
  have h2 : t / P = ((t / P) / n) * n + (t / P) % n := by have := Nat.div_add_mod (t / P) n; rw [Nat.mul_comm] at this; omega
  have h3 : (t / P) / n = t / (P * n) := Nat.div_div_eq_div_mul t P n
  rw [h3] at h2
  have h4 : t = (t / (P * n)) * (P * n) + ((t / P) % n) * P + t % P := by nlinarith
  omega

private lemma setDig_lt {n r t a v : ℕ} (ha1 : 1 ≤ a) (har : a ≤ r) (ht : t < n ^ r) (hv : v < n) :
    setDig n t a v < n ^ r := by
  have hn : 0 < n := by omega
  rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1); have hP : 0 < P := Nat.pow_pos hn
  have hnr : n ^ r = (P * n) * n ^ (r - a) := by
    have : n ^ r = n ^ (a - 1) * n * n ^ (r - a) := by rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    exact this
  have hq : t / (P * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hn)]; rw [Nat.mul_comm] at hnr; omega
  have hmod : t % P < P := Nat.mod_lt t hP
  have hvP : v * P + t % P < P * n := by have := Nat.mul_le_mul_right P hv; nlinarith
  have htot : (t / (P * n) + 1) * (P * n) ≤ n ^ r := by rw [hnr, Nat.mul_comm (P * n)]; exact Nat.mul_le_mul_right (P * n) hq
  nlinarith

private lemma dig_setDig_self {n t a v : ℕ} (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  have hn : 0 < n := by omega
  unfold dig; rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1); have hP : 0 < P := Nat.pow_pos hn
  have hdiv : ((t / (P * n)) * (P * n) + v * P + t % P) / P = (t / (P * n)) * n + v := by
    have hrew : (t / (P * n)) * (P * n) + v * P + t % P = t % P + ((t / (P * n)) * n + v) * P := by ring
    rw [hrew, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (Nat.mod_lt t hP), Nat.zero_add]
  rw [hdiv, Nat.mul_add_mod_of_lt hv]

private lemma dig_setDig_lt {n t a b v : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  have hn : 0 < n := by omega
  unfold dig; rw [setDig_decomp n t a v hn]
  set Pa := n ^ (a - 1); set Pb := n ^ (b - 1); have hPa : 0 < Pa := Nat.pow_pos hn
  have hfac : Pb = (Pa * n) * n ^ (b - a - 1) := by
    have : n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - a - 1) := by rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    exact this
  have hrem_lt : v * Pa + t % Pa < Pa * n := by have := Nat.mod_lt t hPa; have := Nat.mul_le_mul_right Pa hv; nlinarith
  have hdiv1 : ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / (Pa * n) = t / (Pa * n) := by
    have hrew : (t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa = (v * Pa + t % Pa) + (t / (Pa * n)) * (Pa * n) := by ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.mul_pos hPa hn), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  rw [show ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / Pb = t / Pb by
    rw [hfac, ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul]]

private lemma dig_setDig_gt {n t a b v : ℕ} (ha1 : 1 ≤ a) (hba : b < a) (hb1 : 1 ≤ b) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  have hn : 0 < n := by omega
  unfold dig; rw [setDig_decomp n t a v hn]
  set Pa := n ^ (a - 1); set Pb := n ^ (b - 1); have hPb : 0 < Pb := Nat.pow_pos hn
  have hPa_eq : Pa = Pb * (n * n ^ (a - b - 1)) := by
    have : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - b - 1)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    exact this
  set Q := n ^ (a - b - 1)
  have hrew : (t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa =
      t % Pa + ((t / (Pa * n)) * (n * Q * n) + v * (n * Q)) * Pb := by rw [hPa_eq]; ring
  have hdiv_s : ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / Pb =
      (t % Pa) / Pb + ((t / (Pa * n)) * (Q * n) + v * Q) * n := by
    rw [hrew, Nat.add_mul_div_right _ _ hPb]; ring
  have ht_rew : t = t % Pa + ((t / Pa) * (n * Q)) * Pb := by
    have h1 := Nat.div_add_mod t Pa; rw [hPa_eq] at h1 ⊢; nlinarith
  have hdiv_t : t / Pb = (t % Pa) / Pb + ((t / Pa) * Q) * n := by
    conv_lhs => rw [ht_rew]
    rw [Nat.add_mul_div_right _ _ hPb]; ring
  rw [hdiv_s, hdiv_t, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]

private def reach (n m : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | k + 1, u, v => u = v ∨ ∃ w < n, reach n m k u w ∧ w ≠ v ∧ adj m w v = false

private lemma reach_mono {n m k u v : ℕ} (h : reach n m k u v) : reach n m (k + 1) u v := by
  induction k generalizing v with
  | zero => exact h.elim
  | succ k ih =>
    rcases h with rfl | ⟨w, hw, hr, hne, hadj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨w, hw, ih hr, hne, hadj⟩

private lemma reach_mono_le {n m k1 k2 u v : ℕ} (hle : k1 ≤ k2) (h : reach n m k1 u v) :
    reach n m k2 u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact reach_mono ih

private def isWalk (n m : ℕ) : List ℕ → Prop
  | [] => False
  | [x] => x < n
  | x :: y :: rest => x < n ∧ x ≠ y ∧ adj m x y = false ∧ isWalk n m (y :: rest)

private lemma walk_of_reach {n m k u v : ℕ} (hu : u < n) (hv : v < n) (h : reach n m k u v) :
    ∃ p : List ℕ, p.head? = some u ∧ p.getLast? = some v ∧ isWalk n m p := by
  induction k generalizing v with
  | zero => exact h.elim
  | succ k ih =>
    rcases h with rfl | ⟨w, hw, hr, hne, hadj⟩
    · exact ⟨[u], rfl, rfl, hu⟩
    · obtain ⟨p, hhd, hlt, hwlk⟩ := ih hw hr
      refine ⟨p ++ [v], ?_, by simp, ?_⟩
      · cases p with
        | nil => simp at hhd
        | cons a l => simpa using hhd
      · clear ih hr hhd
        induction p with
        | nil => simp at hlt
        | cons a l ihl =>
          cases l with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlt
            subst hlt; exact ⟨hwlk, hne, hadj, hv⟩
          | cons b rest =>
            simp only [List.getLast?_cons_cons] at hlt
            exact ⟨hwlk.1, hwlk.2.1, hwlk.2.2.1, ihl hlt hwlk.2.2.2⟩

private lemma reach_of_walk {n m : ℕ} (p : List ℕ) (u v : ℕ)
    (hhd : p.head? = some u) (hlt : p.getLast? = some v) (hw : isWalk n m p) :
    reach n m p.length u v := by
  induction p generalizing u with
  | nil => simp at hhd
  | cons a l ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt; exact Or.inl rfl
    | cons b rest =>
      simp only [List.getLast?_cons_cons] at hlt
      have hsub := ih b rfl hlt hw.2.2.2
      have hstep : ∀ k x y, reach n m k b y → x < n → x ≠ b → adj m x b = false → reach n m (k + 1) x y := by
        intro k
        induction k with
        | zero => intro _ _ hr; exact hr.elim
        | succ k ihk =>
          intro x y hr hx hxb hadj
          rcases hr with rfl | ⟨w, hwn, hrw, hwy, hadjw⟩
          · exact Or.inr ⟨x, hx, Or.inl rfl, hxb, hadj⟩
          · exact Or.inr ⟨w, hwn, ihk x w hrw hx hxb hadj, hwy, hadjw⟩
      exact hstep (b :: rest).length a v hsub hw.1 hw.2.1 hw.2.2.1

private lemma walk_nodup_of_walk {n m : ℕ} (p : List ℕ) (u v : ℕ)
    (hhd : p.head? = some u) (hlt : p.getLast? = some v) (hw : isWalk n m p) :
    ∃ q : List ℕ, q.Nodup ∧ q.length ≤ p.length ∧ q.head? = some u ∧ q.getLast? = some v ∧ isWalk n m q := by
  induction hlen : p.length using Nat.strong_induction_on generalizing p u with
  | _ L ih =>
    by_cases hnd : p.Nodup
    · exact ⟨p, hnd, le_of_eq hlen, hhd, hlt, hw⟩
    · cases p with
      | nil => exact absurd List.nodup_nil hnd
      | cons a l =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rw [List.nodup_cons] at hnd
        push Not at hnd
        by_cases hal : a ∈ l
        · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hal
          have hwalk_tail : ∀ pre post, isWalk n m (pre ++ a :: post) → isWalk n m (a :: post) := by
            intro pre
            induction pre with
            | nil => intro _ h; exact h
            | cons x xs ihp =>
              intro post h
              cases xs with
              | nil => exact h.2.2.2
              | cons y ys => exact ihp post h.2.2.2
          have hw2 : isWalk n m (a :: l2) := hwalk_tail (a :: l1) l2 (by simpa using hw)
          have hlt2 : (a :: l2).getLast? = some v := by
            have : (a :: (l1 ++ a :: l2)).getLast? = (a :: l2).getLast? := by
              rw [show a :: (l1 ++ a :: l2) = (a :: l1) ++ (a :: l2) from rfl,
                  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a l2)]
            rwa [← this]
          have hsh : (a :: l2).length < L := by simp [← hlen]
          obtain ⟨q, qnd, qlen, qhd, qlt, qw⟩ := ih (a :: l2).length hsh (a :: l2) a rfl hlt2 hw2 rfl
          exact ⟨q, qnd, by omega, qhd, qlt, qw⟩
        · have hl_nnd : ¬ l.Nodup := hnd hal
          cases l with
          | nil => exact absurd List.nodup_nil hl_nnd
          | cons b rest =>
            simp only [List.getLast?_cons_cons] at hlt
            have hsh : (b :: rest).length < L := by simp [← hlen]
            obtain ⟨q, qnd, qlen, qhd, qlt, qw⟩ := ih (b :: rest).length hsh (b :: rest) b rfl hlt hw.2.2.2 rfl
            by_cases haq : a ∈ q
            · obtain ⟨q1, q2, rfl⟩ := List.append_of_mem haq
              have hwalk_tail : ∀ pre post, isWalk n m (pre ++ a :: post) → isWalk n m (a :: post) := by
                intro pre
                induction pre with
                | nil => intro _ h; exact h
                | cons x xs ihp =>
                  intro post h
                  cases xs with
                  | nil => exact h.2.2.2
                  | cons y ys => exact ihp post h.2.2.2
              have hnd2 : (a :: q2).Nodup := (List.nodup_append.mp qnd).2.1
              have hlt2 : (a :: q2).getLast? = some v := by
                have := List.getLast?_append_of_ne_nil q1 (List.cons_ne_nil a q2)
                rwa [← this]
              exact ⟨a :: q2, hnd2, by simp [← hlen] at qlen ⊢; omega, rfl, hlt2, hwalk_tail q1 q2 qw⟩
            · cases q with
              | nil => simp at qhd
              | cons b' qrest =>
                simp only [List.head?_cons, Option.some.injEq] at qhd
                subst qhd
                refine ⟨a :: b' :: qrest, List.nodup_cons.mpr ⟨haq, qnd⟩, by simp [← hlen] at qlen ⊢; omega, rfl, by simpa using qlt,
                  ⟨hw.1, hw.2.1, hw.2.2.1, qw⟩⟩

private lemma walk_mem_lt {n m : ℕ} : ∀ p : List ℕ, isWalk n m p → ∀ x ∈ p, x < n := by
  intro p
  induction p with
  | nil => intro h; exact h.elim
  | cons a l ih =>
    cases l with
    | nil =>
      intro h x hx; simp only [List.mem_singleton] at hx; subst hx; exact h
    | cons b rest =>
      intro h x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact ih h.2.2.2 x hx'

private lemma reach_le_n {n m k u v : ℕ} (hu : u < n) (hv : v < n) (h : reach n m k u v) :
    reach n m n u v := by
  obtain ⟨p, hhd, hlt, hw⟩ := walk_of_reach hu hv h
  obtain ⟨q, qnd, _, qhd, qlt, qw⟩ := walk_nodup_of_walk p u v hhd hlt hw
  have hsub : q.toFinset ⊆ Finset.range n := by
    intro x hx; rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (walk_mem_lt q qw x hx)
  have hqlen : q.length ≤ n := by
    have h1 := List.toFinset_card_of_nodup qnd
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_range] at h2; omega
  exact reach_mono_le hqlen (reach_of_walk q u v qhd qlt qw)

-- Fast non-expanding round step definitions for T!
private def stepR13 (n m prev13 : ℕ) : ℕ :=
  let r2 := maskOf (n ^ 3) fun t => dig n t 2 == dig n t 3
  let r3 := prev13 &&& r2
  let r4 := maskOf (n ^ 3) fun t => (List.range n).any fun v => r3.testBit (setDig n t 2 v)
  let r5 := maskOf (n ^ 3) fun t => dig n t 1 == dig n t 2
  let r6 := maskOf (n ^ 3) fun t => dig n t 3 == dig n t 2
  let r7 := (2 ^ (n ^ 3) - 1) ^^^ r6
  let r8 := maskOf (n ^ 3) fun t => adj m (dig n t 3) (dig n t 2)
  let r9 := (2 ^ (n ^ 3) - 1) ^^^ r8
  let r10 := r7 &&& r9
  let r11 := r4 &&& r10
  let r12 := maskOf (n ^ 3) fun t => (List.range n).any fun v => r11.testBit (setDig n t 3 v)
  r5 ||| r12

private def stepR16 (n r13 : ℕ) : ℕ :=
  let r14 := (2 ^ (n ^ 3) - 1) ^^^ r13
  let r15 := maskOf (n ^ 3) fun t => (List.range n).any fun v => r14.testBit (setDig n t 2 v)
  maskOf (n ^ 3) fun t => (List.range n).any fun v => r15.testBit (setDig n t 1 v)

private lemma round_T_rels (n m : ℕ) (prv : List ℕ) :
    getRel (round n 3 m T prv) 13 = stepR13 n m (getRel prv 13) ∧
    getRel (round n 3 m T prv) 16 = stepR16 n (stepR13 n m (getRel prv 13)) := by
  unfold T PEqualNP.UniformTemplate.round stepR13 stepR16
  simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel,
    List.nil_append, List.cons_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact ⟨rfl, rfl⟩

private lemma round_r13 (n m : ℕ) (prv : List ℕ) (R : ℕ → ℕ → Prop)
    (hprv : ∀ t, t < n ^ 3 → ((getRel prv 13).testBit t = true ↔ R (dig n t 1) (dig n t 2)))
    (t : ℕ) (ht : t < n ^ 3) :
    (getRel (round n 3 m T prv) 13).testBit t = true ↔
      (dig n t 1 = dig n t 2 ∨ ∃ w < n, R (dig n t 1) w ∧ w ≠ dig n t 2 ∧ adj m w (dig n t 2) = false) := by
  rw [(round_T_rels n m prv).1]
  unfold stepR13
  dsimp only
  simp only [Nat.testBit_lor, Nat.testBit_land, testBit_maskOf, testBit_not_mask,
    ht, decide_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (heq | ⟨w, hw, ⟨hlt_s, y, hy, hprv_y, hlt_s', hyw⟩, hne_w, hadj_w⟩)
    · exact Or.inl heq
    · right
      have hs := setDig_lt (r := 3) (a := 3) (by omega) (by omega) ht hw
      have hs' := setDig_lt (r := 3) (a := 2) (by omega) (by omega) hs hy
      simp only [hs, decide_true, Bool.true_and, Bool.true_bne, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hne_w hadj_w
      rw [dig_setDig_self hw, dig_setDig_gt (a := 3) (b := 2) (by omega) (by omega) (by omega) hw] at hne_w hadj_w
      rw [dig_setDig_self hy, dig_setDig_lt (a := 2) (b := 3) (by omega) (by omega) hy, dig_setDig_self hw] at hyw
      rw [hprv _ hs', dig_setDig_self hy,
          dig_setDig_gt (a := 2) (b := 1) (by omega) (by omega) (by omega) hy,
          dig_setDig_gt (a := 3) (b := 1) (by omega) (by omega) (by omega) hw] at hprv_y
      subst hyw
      exact ⟨y, hw, hprv_y, hne_w, hadj_w⟩
  · rintro (heq | ⟨w, hw, hrw, hne_w, hadj_w⟩)
    · exact Or.inl heq
    · right
      have hs := setDig_lt (r := 3) (a := 3) (by omega) (by omega) ht hw
      have hs' := setDig_lt (r := 3) (a := 2) (by omega) (by omega) hs hw
      refine ⟨w, hw, ⟨hs, w, hw, ?_, hs', ?_⟩, ?_, ?_⟩
      · rw [hprv _ hs', dig_setDig_self hw,
            dig_setDig_gt (a := 2) (b := 1) (by omega) (by omega) (by omega) hw,
            dig_setDig_gt (a := 3) (b := 1) (by omega) (by omega) (by omega) hw]
        exact hrw
      · rw [dig_setDig_self hw, dig_setDig_lt (a := 2) (b := 3) (by omega) (by omega) hw, dig_setDig_self hw]
      · simp only [hs, decide_true, Bool.true_and, Bool.true_bne, Bool.not_eq_true', beq_eq_false_iff_ne]
        rw [dig_setDig_self hw, dig_setDig_gt (a := 3) (b := 2) (by omega) (by omega) (by omega) hw]
        exact hne_w
      · simp only [hs, decide_true, Bool.true_and, Bool.true_bne, Bool.not_eq_true']
        rw [dig_setDig_self hw, dig_setDig_gt (a := 3) (b := 2) (by omega) (by omega) (by omega) hw]
        exact hadj_w

private lemma iter_r13 (n m : ℕ) :
    ∀ k t, t < n ^ 3 →
      ((getRel (iter n 3 m T k (T.map fun _ => 0)) 13).testBit t = true ↔
        reach n m k (dig n t 1) (dig n t 2)) := by
  have hgen : ∀ k d s0, (∀ t < n ^ 3, ((getRel s0 13).testBit t = true ↔ reach n m d (dig n t 1) (dig n t 2))) →
      ∀ t < n ^ 3, ((getRel (iter n 3 m T k s0) 13).testBit t = true ↔ reach n m (k + d) (dig n t 1) (dig n t 2)) := by
    intro k
    induction k with
    | zero => intro d s0 hs0 t ht; simp only [iter, Nat.zero_add]; exact hs0 t ht
    | succ k ih =>
      intro d s0 hs0 t ht
      simp only [iter]
      have h1 : ∀ t < n ^ 3, ((getRel (round n 3 m T s0) 13).testBit t = true ↔
          reach n m (d + 1) (dig n t 1) (dig n t 2)) :=
        fun t ht => round_r13 n m s0 (reach n m d) hs0 t ht
      have h2 := ih (d + 1) (round n 3 m T s0) h1 t ht
      rwa [show k + (d + 1) = k + 1 + d by omega] at h2
  intro k t ht
  have h0 : ∀ t0 < n ^ 3, ((getRel (T.map fun _ => 0) 13).testBit t0 = true ↔ reach n m 0 (dig n t0 1) (dig n t0 2)) := by
    intro t0 _
    have hz : getRel (T.map fun _ => 0) 13 = 0 := by decide
    rw [hz]; simp [reach]
  simpa using hgen k 0 (T.map fun _ => 0) h0 t ht

private lemma round_r16_hi (n m : ℕ) (prv : List ℕ) (t : ℕ) (ht : n ^ 3 ≤ t) :
    (getRel (round n 3 m T prv) 16).testBit t = false := by
  rw [(round_T_rels n m prv).2]
  unfold stepR16; dsimp only
  rw [testBit_maskOf]; simp [Nat.not_lt_of_ge ht]

private lemma round_r16 (n m : ℕ) (prv : List ℕ) (R : ℕ → ℕ → Prop)
    (hcur : ∀ t < n ^ 3, ((getRel (round n 3 m T prv) 13).testBit t = true ↔ R (dig n t 1) (dig n t 2)))
    (t : ℕ) (ht : t < n ^ 3) :
    (getRel (round n 3 m T prv) 16).testBit t = true ↔ ∃ u < n, ∃ v < n, ¬ R u v := by
  rw [(round_T_rels n m prv).2]
  rw [(round_T_rels n m prv).1] at hcur
  unfold stepR16; dsimp only
  simp only [testBit_maskOf, testBit_not_mask, ht, decide_true, Bool.true_and,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, hlt1, v, hv, hb⟩
    have hlt2 := setDig_lt (r := 3) (a := 2) (by omega) (by omega) hlt1 hv
    simp only [hlt2, decide_true, Bool.true_bne, Bool.not_eq_true'] at hb
    refine ⟨u, hu, v, hv, fun hruv => ?_⟩
    have h13 : (stepR13 n m (getRel prv 13)).testBit (setDig n (setDig n t 1 u) 2 v) = true := by
      rw [hcur _ hlt2, dig_setDig_self hv,
          dig_setDig_gt (a := 2) (b := 1) (by omega) (by omega) (by omega) hv,
          dig_setDig_self hu]
      exact hruv
    rw [h13] at hb; exact Bool.noConfusion hb
  · rintro ⟨u, hu, v, hv, hnr⟩
    have hlt1 := setDig_lt (r := 3) (a := 1) (by omega) (by omega) ht hu
    have hlt2 := setDig_lt (r := 3) (a := 2) (by omega) (by omega) hlt1 hv
    refine ⟨u, hu, hlt1, v, hv, ?_⟩
    simp only [hlt2, decide_true, Bool.true_bne, Bool.not_eq_true']
    cases h13 : (stepR13 n m (getRel prv 13)).testBit (setDig n (setDig n t 1 u) 2 v)
    · rfl
    · exfalso
      rw [hcur _ hlt2, dig_setDig_self hv,
          dig_setDig_gt (a := 2) (b := 1) (by omega) (by omega) (by omega) hv,
          dig_setDig_self hu] at h13
      exact hnr h13

private lemma iter_succ_eq_round (n m : ℕ) (k : ℕ) (s : List ℕ) :
    iter n 3 m T (k + 1) s = round n 3 m T (iter n 3 m T k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [iter]; exact ih (round n 3 m T s)

private lemma iter_r16_iff (n m k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    (getRel (iter n 3 m T k (T.map fun _ => 0)) 16 == 2 ^ (n ^ 3) - 1) = true ↔
      ∃ u < n, ∃ v < n, ¬ reach n m n u v := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
  rw [Nat.add_comm 1 k', iter_succ_eq_round]
  have hcur : ∀ t < n ^ 3, (getRel (round n 3 m T (iter n 3 m T k' (T.map fun _ => 0))) 13).testBit t = true ↔
      reach n m (k' + 1) (dig n t 1) (dig n t 2) := by
    intro t ht
    rw [← iter_succ_eq_round]
    exact iter_r13 n m (k' + 1) t ht
  rw [eq_mask_iff (n ^ 3) _ (round_r16_hi n m _)]
  constructor
  · intro hall
    have h0 : 0 < n ^ 3 := Nat.pow_pos (by omega)
    obtain ⟨u, hu, v, hv, hnr⟩ := (round_r16 n m _ _ hcur 0 h0).mp (hall 0 h0)
    exact ⟨u, hu, v, hv, fun hr => hnr (reach_mono_le (by omega) hr)⟩
  · rintro ⟨u, hu, v, hv, hnr⟩ t ht
    apply (round_r16 n m _ _ hcur t ht).mpr
    exact ⟨u, hu, v, hv, fun hr => hnr (reach_le_n hu hv hr)⟩

private lemma disconn_iff (n m : ℕ) (hn : 1 ≤ n) :
    (∃ u < n, ∃ v < n, ¬ reach n m n u v) ↔
      ∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧
        ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true := by
  classical
  constructor
  · rintro ⟨u0, hu0, v0, hv0, hnr⟩
    let s : ℕ → Bool := fun x => decide (reach n m n u0 x)
    refine ⟨s, ⟨u0, hu0, ?_⟩, ⟨v0, hv0, ?_⟩, ?_⟩
    · simp only [s, decide_eq_true_eq]
      exact reach_mono_le hn (Or.inl rfl : reach n m 1 u0 u0)
    · simp only [s, decide_eq_false_iff_not]; exact hnr
    · intro u v hu hv hsu hsv
      simp only [s, decide_eq_true_eq] at hsu
      simp only [s, decide_eq_false_iff_not] at hsv
      have huv : u ≠ v := fun h => hsv (h ▸ hsu)
      cases hadj : adj m u v
      · exfalso
        have hr1 : reach n m (n + 1) u0 v := Or.inr ⟨u, hu, hsu, huv, hadj⟩
        exact hsv (reach_le_n hu0 hv hr1)
      · rfl
  · rintro ⟨s, ⟨u0, hu0, hsu0⟩, ⟨v0, hv0, hsv0⟩, hcut⟩
    refine ⟨u0, hu0, v0, hv0, fun hr => ?_⟩
    have hstay : ∀ k x, x < n → reach n m k u0 x → s x = true := by
      intro k
      induction k with
      | zero => intro _ _ h; exact h.elim
      | succ k ih =>
        intro x hx h
        rcases h with rfl | ⟨w, hw, hrw, _, hadj⟩
        · exact hsu0
        · have hsw := ih w hw hrw
          cases hsx : s x
          · have := hcut w x hw hx hsw hsx
            rw [this] at hadj; exact Bool.noConfusion hadj
          · rfl
    have := hstay n v0 hv0 hr
    rw [hsv0] at this; exact Bool.noConfusion this

end PEqualNP.Outside.L_lib_25102_aux

theorem PEqualNP.Outside.L_lib_25102 : ∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 13, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 2 3, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 3 11, PEqualNP.UniformTemplate.Rule.or 5 12, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.ex 1 15]
  PEqualNP.UniformTemplate.WellFormed 3 false T = true ∧
  (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
    (∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧
      ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → PEqualNP.UniformTemplate.adj m u v = true)) := by
  open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25102_aux in
  intro n m hn
  dsimp only
  change WellFormed 3 false T = true ∧ _
  refine ⟨T_wf, ?_⟩
  have hlen : T.length = 16 := rfl
  have hn_le : n ≤ 16 * n ^ 3 := by
    have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
    have h2 : n ^ 3 = n * n ^ 2 := by ring
    nlinarith
  change answer n 3 m T = true ↔ _
  unfold answer
  rw [hlen, iter_r16_iff n m (16 * n ^ 3) hn hn_le, disconn_iff n m hn]
