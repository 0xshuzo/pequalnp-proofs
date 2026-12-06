import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

namespace PEqualNP.Outside.L_lib_28936

def N0 : List (List ℕ) :=
  [[2, 3], [0, 9], [1, 6], [2, 4], [1, 5], [1, 2], [1, 7], [0, 8], [0, 1], [0, 2]]

def nAdj : ℕ → List ℕ
  | 0 => [2, 3]
  | 1 => [0, 9]
  | 2 => [1, 6]
  | 3 => [2, 4]
  | 4 => [1, 5]
  | 5 => [1, 2]
  | 6 => [1, 7]
  | 7 => [0, 8]
  | 8 => [0, 1]
  | 9 => [0, 2]
  | _ => []

def allowedExtra : ℕ → List ℕ
  | 0 => [1, 4, 5, 6, 7, 8, 9]
  | 1 => [2, 3, 4, 5, 6, 7, 8]
  | 2 => [0, 3, 4, 5, 7, 8, 9]
  | 3 => [0, 1, 5, 6, 7, 8, 9]
  | 4 => [0, 2, 3, 6, 7, 8, 9]
  | 5 => [0, 3, 4, 6, 7, 8, 9]
  | 6 => [0, 2, 3, 4, 5, 8, 9]
  | 7 => [1, 2, 3, 4, 5, 6, 9]
  | 8 => [2, 3, 4, 5, 6, 7, 9]
  | 9 => [1, 3, 4, 5, 6, 7, 8]
  | _ => []

lemma nAdj_eq (v : ℕ) : nAdj v = N0.getD v [] := by
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | k + 10 =>
    have hlen : N0.length ≤ k + 10 := by simp [N0]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    rfl

lemma mem_nAdj_lt {u w : ℕ} (h : w ∈ nAdj u) : u < 10 := by
  match u with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
  | k + 10 => simp [nAdj] at h

lemma mem_allowedExtra_all :
    ∀ v : Fin 10, ∀ w : Fin 10, w.val ≠ v.val → w.val ∉ nAdj v.val → w.val ∈ allowedExtra v.val := by
  decide

lemma nAdj_len_all : ∀ v : Fin 10, (nAdj v.val).length ≤ 2 := by
  decide

lemma exists_extra_mem {M : List (List ℕ)}
    (hM : ∀ v < 10, (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    {v : ℕ} (hv : v < 10) :
    ∃ w ∈ M.getD v [], w ∈ allowedExtra v := by
  have h2 := (hM v hv).2.1
  have h3 := (hM v hv).2.2
  have hcard_lt : (N0.getD v []).toFinset.card < (M.getD v []).toFinset.card := by
    have hle1 : (N0.getD v []).toFinset.card ≤ (N0.getD v []).length := List.toFinset_card_le _
    have hle2 : (N0.getD v []).length ≤ 2 := by rw [← nAdj_eq]; exact nAdj_len_all ⟨v, hv⟩
    omega
  have hex : ∃ w ∈ (M.getD v []).toFinset, w ∉ (N0.getD v []).toFinset := by
    by_contra hno
    have hsub : (M.getD v []).toFinset ⊆ (N0.getD v []).toFinset := by
      intro x hx
      by_contra hxN
      exact hno ⟨x, hx, hxN⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨w, hwM, hwN⟩ := hex
  rw [List.mem_toFinset] at hwM hwN
  have hwlt : w < 10 := (h2 w hwM).1
  have hwne : w ≠ v := (h2 w hwM).2
  rw [← nAdj_eq] at hwN
  exact ⟨w, hwM, mem_allowedExtra_all ⟨v, hv⟩ ⟨w, hwlt⟩ hwne hwN⟩

def hasEdge (extra : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  (nAdj u).contains w || extra.contains (u, w)

lemma hasEdge_sound {M : List (List ℕ)}
    (hN : ∀ v < 10, ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    {extra : List (ℕ × ℕ)} (hextra : ∀ e ∈ extra, e.2 ∈ M.getD e.1 [])
    {u w : ℕ} (h : hasEdge extra u w = true) :
    w ∈ M.getD u [] := by
  unfold hasEdge at h
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with h1 | h2
  · have hu : u < 10 := mem_nAdj_lt h1
    rw [nAdj_eq] at h1
    exact hN u hu w h1
  · exact hextra (u, w) h2

def adjPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)

lemma adjPairs_getElem {l : List ℕ} {i : ℕ} (hi : i + 1 < l.length) :
    (l[i]'(by omega), l[i + 1]'hi) ∈ adjPairs l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b tail =>
      cases i with
      | zero => simp [adjPairs]
      | succ k =>
        simp only [adjPairs, List.mem_cons]
        right
        exact ih (by simp only [List.length_cons] at hi ⊢; omega)

def walkEdges (pref cyc : List ℕ) : List (ℕ × ℕ) :=
  match cyc with
  | [] => []
  | c0 :: _ => adjPairs (pref ++ [c0]) ++ adjPairs (cyc ++ [c0])

def checkWalk (extra : List (ℕ × ℕ)) (start : ℕ) (pref cyc : List ℕ) : Bool :=
  !cyc.isEmpty &&
  ((pref ++ cyc).head? == some start) &&
  (walkEdges pref cyc).all (fun e => hasEdge extra e.1 e.2)

def lollipop (pref cyc : List ℕ) (i : ℕ) : ℕ :=
  if h : i < pref.length then pref[i]'h
  else if hc : 0 < cyc.length then cyc[(i - pref.length) % cyc.length]'(Nat.mod_lt _ hc)
  else 0

lemma lollipop_zero {start : ℕ} {pref cyc : List ℕ} (hc : 0 < cyc.length)
    (hhead : (pref ++ cyc).head? = some start) :
    lollipop pref cyc 0 = start := by
  cases pref with
  | nil =>
    cases cyc with
    | nil => simp at hc
    | cons c0 ct =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      simp only [lollipop, List.length_nil, lt_self_iff_false, ↓reduceDIte, List.length_cons,
        Nat.zero_lt_succ, Nat.sub_zero, Nat.zero_mod, List.getElem_cons_zero]
      exact hhead
  | cons p0 pt =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
    simp only [lollipop, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    exact hhead

lemma lollipop_mem {pref cyc : List ℕ} (hc : 0 < cyc.length) (i : ℕ) :
    lollipop pref cyc i ∈ pref ++ cyc := by
  by_cases h : i < pref.length
  · simp only [lollipop, h, ↓reduceDIte]
    exact List.mem_append_left cyc (List.getElem_mem h)
  · simp only [lollipop, h, hc, ↓reduceDIte]
    exact List.mem_append_right pref (List.getElem_mem (Nat.mod_lt _ hc))

lemma lollipop_step {pref cyc : List ℕ} (hc : 0 < cyc.length) (i : ℕ) :
    (lollipop pref cyc i, lollipop pref cyc (i + 1)) ∈ walkEdges pref cyc := by
  cases cyc with
  | nil => simp at hc
  | cons c0 ct =>
    have hL : 0 < (c0 :: ct).length := by simp
    unfold walkEdges
    by_cases h1 : i + 1 < pref.length
    · have hi : i < pref.length := by omega
      simp only [lollipop, hi, h1, ↓reduceDIte]
      apply List.mem_append_left
      have hm := adjPairs_getElem (l := pref ++ [c0]) (i := i) (by simp; omega)
      rw [List.getElem_append_left hi, List.getElem_append_left h1] at hm
      exact hm
    · by_cases h2 : i + 1 = pref.length
      · have hi : i < pref.length := by omega
        simp only [lollipop, hi, h1, hL, ↓reduceDIte]
        have hmod : (i + 1 - pref.length) % (c0 :: ct).length = 0 := by
          rw [h2, Nat.sub_self, Nat.zero_mod]
        simp only [hmod, List.getElem_cons_zero]
        apply List.mem_append_left
        have hm := adjPairs_getElem (l := pref ++ [c0]) (i := i) (by simp; omega)
        rw [List.getElem_append_left hi, List.getElem_append_right (by omega : pref.length ≤ i + 1)] at hm
        have hsub0 : i + 1 - pref.length = 0 := by omega
        simp only [hsub0, List.getElem_singleton] at hm
        exact hm
      · have hnot1 : ¬ i < pref.length := by omega
        simp only [lollipop, hnot1, h1, hL, ↓reduceDIte]
        apply List.mem_append_right
        let k := i - pref.length
        have hk1 : i + 1 - pref.length = k + 1 := by omega
        simp only [hk1]
        let L := (c0 :: ct).length
        let r := k % L
        have hr : r < L := Nat.mod_lt k hL
        have hm := adjPairs_getElem (l := (c0 :: ct) ++ [c0]) (i := r) (by simp; omega)
        rw [List.getElem_append_left hr] at hm
        change ((c0 :: ct)[r]'hr, (c0 :: ct)[(k + 1) % L]'(Nat.mod_lt _ hL)) ∈
          adjPairs ((c0 :: ct) ++ [c0])
        by_cases hr1 : r + 1 < L
        · have hmod1 : (k + 1) % L = r + 1 := by
            have hdiv := Nat.div_add_mod k L
            have hk_eq : k + 1 = L * (k / L) + (r + 1) := by omega
            rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
          rw [List.getElem_append_left hr1] at hm
          simpa only [hmod1] using hm
        · have hr_eq : r + 1 = L := by omega
          have hmod0 : (k + 1) % L = 0 := by
            have hdiv := Nat.div_add_mod k L
            have hk_eq : k + 1 = L * (k / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hk_eq, Nat.mul_mod_right]
          rw [List.getElem_append_right (by omega : L ≤ r + 1)] at hm
          simp only [List.getElem_singleton] at hm
          simpa only [hmod0, List.getElem_cons_zero] using hm

inductive Cert where
  | leaf (pPref pCyc qPref qCyc : List ℕ) : Cert
  | branch (v : ℕ) (cases : List (ℕ × Cert)) : Cert

mutual
def checkCert (extra : List (ℕ × ℕ)) : Cert → Bool
  | Cert.leaf pPref pCyc qPref qCyc =>
      checkWalk extra 2 pPref pCyc &&
      checkWalk extra 7 qPref qCyc &&
      (pPref ++ pCyc).all (fun x => !(qPref ++ qCyc).contains x)
  | Cert.branch v cases =>
      decide (v < 10) &&
      (allowedExtra v).all (fun w => cases.any (fun p => p.1 == w)) &&
      checkCases extra v cases

def checkCases (extra : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × Cert) → Bool
  | [] => true
  | (w, sub) :: rest => checkCert ((v, w) :: extra) sub && checkCases extra v rest
end

mutual
lemma sound {M : List (List ℕ)}
    (hM : ∀ v < 10, (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (extra : List (ℕ × ℕ)) (hextra : ∀ e ∈ extra, e.2 ∈ M.getD e.1 [])
    (c : Cert) (hc : checkCert extra c = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  cases c with
  | leaf pPref pCyc qPref qCyc =>
    simp only [checkCert, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨hpWalk, hqWalk⟩, hdisj⟩
    simp only [checkWalk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      beq_iff_eq, List.all_eq_true] at hpWalk hqWalk
    have hpLen : 0 < pCyc.length := List.length_pos_iff.mpr hpWalk.1.1
    have hqLen : 0 < qCyc.length := List.length_pos_iff.mpr hqWalk.1.1
    refine ⟨lollipop pPref pCyc, lollipop qPref qCyc,
      lollipop_zero hpLen hpWalk.1.2, lollipop_zero hqLen hqWalk.1.2, ?_, ?_⟩
    · intro i
      constructor
      · exact hasEdge_sound (fun v hv => (hM v hv).1) hextra
          (hpWalk.2 _ (lollipop_step hpLen i))
      · exact hasEdge_sound (fun v hv => (hM v hv).1) hextra
          (hqWalk.2 _ (lollipop_step hqLen i))
    · intro i j heq
      have hpm : lollipop pPref pCyc i ∈ pPref ++ pCyc := lollipop_mem hpLen i
      have hqm : lollipop qPref qCyc j ∈ qPref ++ qCyc := lollipop_mem hqLen j
      rw [List.all_eq_true] at hdisj
      have hnot := hdisj _ hpm
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hnot
      exact hnot (heq ▸ hqm)
  | branch v cases =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hv, hall⟩, hcases⟩
    obtain ⟨w, hwM, hwAll⟩ := exists_extra_mem hM hv
    rw [List.all_eq_true] at hall
    have hany : cases.any (fun p => p.1 == w) = true := hall w hwAll
    exact soundCases hM extra hextra v cases w hwM hany hcases

lemma soundCases {M : List (List ℕ)}
    (hM : ∀ v < 10, (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (extra : List (ℕ × ℕ)) (hextra : ∀ e ∈ extra, e.2 ∈ M.getD e.1 [])
    (v : ℕ) (cases : List (ℕ × Cert)) (w : ℕ) (hwM : w ∈ M.getD v [])
    (hany : cases.any (fun p => p.1 == w) = true)
    (hchk : checkCases extra v cases = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  cases cases with
  | nil => simp at hany
  | cons hd tl =>
    rcases hd with ⟨w', sub⟩
    simp only [checkCases, Bool.and_eq_true] at hchk
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hany
    rcases hany with rfl | htl
    · exact sound hM ((v, w') :: extra)
        (fun e he => by
          rcases List.mem_cons.mp he with rfl | he'
          · exact hwM
          · exact hextra e he')
        sub hchk.1
    · exact soundCases hM extra hextra v tl w hwM htl hchk.2
end

def cert_top_6_0 : Cert :=
  Cert.branch 5 [
    (0, Cert.leaf [] [2, 1, 9] [7] [0, 3, 4, 5]),
    (3, Cert.leaf [] [2, 1, 9] [7, 0] [3, 4, 5]),
    (4, Cert.leaf [] [2, 1, 9] [7, 0, 3] [4, 5]),
    (6, Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 4, 5, 6]),
    (7, Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 4, 5]),
    (8, Cert.leaf [] [2, 1, 9] [7] [0, 3, 4, 5, 8]),
    (9, Cert.branch 1 [
      (2, Cert.leaf [] [2, 1] [7] [0, 3, 4, 5, 9]),
      (3, Cert.leaf [] [2, 6, 0] [7, 8] [1, 3, 4]),
      (4, Cert.leaf [] [2, 6, 0] [7, 8] [1, 4]),
      (5, Cert.leaf [] [2, 6, 0] [7, 8] [1, 5]),
      (6, Cert.leaf [2] [1, 6] [7] [0, 3, 4, 5, 9]),
      (7, Cert.leaf [] [2, 6, 0] [] [7, 8, 1]),
      (8, Cert.leaf [] [2, 6, 0] [7] [8, 1])
    ])
  ]

def cert_top_6_2 : Cert :=
  Cert.leaf [] [2, 6] [7] [0, 3, 4, 1]

def cert_top_6_3 : Cert :=
  Cert.branch 0 [
    (1, Cert.leaf [] [2, 6, 3] [7] [0, 1]),
    (4, Cert.leaf [] [2, 6, 3] [7] [0, 4, 1]),
    (5, Cert.leaf [] [2, 6, 3] [7] [0, 5, 1]),
    (6, Cert.leaf [] [2, 1, 9] [] [7, 0, 6]),
    (7, Cert.leaf [] [2, 6, 3] [] [7, 0]),
    (8, Cert.leaf [] [2, 6, 3] [7] [0, 8]),
    (9, Cert.leaf [] [2, 6, 3] [7] [0, 9])
  ]

def cert_top_6_4 : Cert :=
  Cert.branch 3 [
    (0, Cert.leaf [] [2, 6, 4, 5] [7] [0, 3]),
    (1, Cert.leaf [] [2, 6, 4, 5] [7] [0, 3, 1]),
    (5, Cert.branch 4 [
      (0, Cert.leaf [] [2, 1, 9] [7] [0, 3, 4]),
      (2, Cert.leaf [] [2, 6, 4] [7] [0, 3, 5, 1]),
      (3, Cert.leaf [] [2, 1, 9] [7, 0] [3, 4]),
      (6, Cert.leaf [2] [6, 4] [7] [0, 3, 5, 1]),
      (7, Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 4]),
      (8, Cert.leaf [] [2, 1, 9] [7] [0, 3, 4, 8]),
      (9, Cert.leaf [] [2, 6, 4, 9] [7] [0, 3, 5, 1])
    ]),
    (6, Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 6]),
    (7, Cert.leaf [] [2, 6, 4, 5] [] [7, 0, 3]),
    (8, Cert.leaf [] [2, 6, 4, 5] [7] [0, 3, 8]),
    (9, Cert.leaf [] [2, 6, 4, 5] [7] [0, 3, 9])
  ]

def cert_top_6_5 : Cert :=
  Cert.leaf [] [2, 6, 5] [7] [0, 3, 4, 1]

def cert_top_6_8_5_0 : Cert :=
  Cert.leaf [] [2, 1, 9] [7] [0, 3, 4, 5]

def cert_top_6_8_5_3 : Cert :=
  Cert.leaf [] [2, 1, 9] [7, 0] [3, 4, 5]

def cert_top_6_8_5_4 : Cert :=
  Cert.leaf [] [2, 1, 9] [7, 0, 3] [4, 5]

def cert_top_6_8_5_6 : Cert :=
  Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 4, 5, 6]

def cert_top_6_8_5_7 : Cert :=
  Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 4, 5]

def cert_top_6_8_5_8 : Cert :=
  Cert.leaf [] [2, 1, 9] [7] [0, 3, 4, 5, 8]

def cert_top_6_8_5_9_4_0 : Cert :=
  Cert.leaf [] [2, 1, 9] [7] [0, 3, 4]

def cert_top_6_8_5_9_4_2 : Cert :=
  Cert.branch 8 [
    (2, Cert.leaf [] [2, 6, 8] [7] [0, 3, 4, 1]),
    (3, Cert.branch 0 [
      (1, Cert.leaf [] [2, 6, 8, 3] [7] [0, 1]),
      (4, Cert.leaf [] [2, 6, 8, 3] [7] [0, 4, 1]),
      (5, Cert.leaf [] [2, 6, 8, 3] [7] [0, 5, 1]),
      (6, Cert.leaf [] [2, 1, 9] [] [7, 0, 6]),
      (7, Cert.leaf [] [2, 6, 8, 3] [] [7, 0]),
      (8, Cert.leaf [] [2, 1, 9] [7] [0, 8]),
      (9, Cert.leaf [] [2, 6, 8, 3] [7] [0, 9])
    ]),
    (4, Cert.branch 3 [
      (0, Cert.leaf [] [2, 6, 8, 4] [7] [0, 3]),
      (1, Cert.leaf [] [2, 6, 8, 4] [7] [0, 3, 1]),
      (5, Cert.leaf [] [2, 6, 8, 4] [7] [0, 3, 5, 1]),
      (6, Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 6]),
      (7, Cert.leaf [] [2, 6, 8, 4] [] [7, 0, 3]),
      (8, Cert.leaf [] [2, 1, 9] [7] [0, 3, 8]),
      (9, Cert.leaf [] [2, 6, 8, 4] [7] [0, 3, 9])
    ]),
    (5, Cert.leaf [] [2, 6, 8, 5] [7] [0, 3, 4, 1]),
    (6, Cert.leaf [] [2, 1, 0] [] [7, 8, 6]),
    (7, Cert.leaf [] [2, 1, 0] [] [7, 8]),
    (9, Cert.leaf [] [2, 6, 8, 9] [7] [0, 3, 4, 1])
  ]

def cert_top_6_8_5_9_4_3 : Cert :=
  Cert.leaf [] [2, 1, 9] [7, 0] [3, 4]

def cert_top_6_8_5_9_4_6 : Cert :=
  Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 4, 6]

def cert_top_6_8_5_9_4_7 : Cert :=
  Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 4]

def cert_top_6_8_5_9_4_8 : Cert :=
  Cert.leaf [] [2, 1, 9] [7] [0, 3, 4, 8]

def cert_top_6_8_5_9_4_9 : Cert :=
  Cert.branch 8 [
    (2, Cert.leaf [] [2, 6, 8] [7] [0, 3, 4, 1]),
    (3, Cert.branch 0 [
      (1, Cert.leaf [] [2, 6, 8, 3] [7] [0, 1]),
      (4, Cert.leaf [] [2, 6, 8, 3] [7] [0, 4, 1]),
      (5, Cert.leaf [] [2, 6, 8, 3] [7] [0, 5, 1]),
      (6, Cert.leaf [] [2, 1, 9] [] [7, 0, 6]),
      (7, Cert.leaf [] [2, 6, 8, 3] [] [7, 0]),
      (8, Cert.leaf [] [2, 1, 9] [7] [0, 8]),
      (9, Cert.leaf [] [2, 6, 8, 3] [7] [0, 9])
    ]),
    (4, Cert.branch 3 [
      (0, Cert.leaf [] [2, 6, 8, 4, 5] [7] [0, 3]),
      (1, Cert.leaf [] [2, 6, 8, 4, 5] [7] [0, 3, 1]),
      (5, Cert.leaf [] [2, 6, 8, 4, 9] [7] [0, 3, 5, 1]),
      (6, Cert.leaf [] [2, 1, 9] [] [7, 0, 3, 6]),
      (7, Cert.leaf [] [2, 6, 8, 4, 5] [] [7, 0, 3]),
      (8, Cert.leaf [] [2, 1, 9] [7] [0, 3, 8]),
      (9, Cert.leaf [] [2, 6, 8, 4, 5] [7] [0, 3, 9])
    ]),
    (5, Cert.leaf [] [2, 6, 8, 5] [7] [0, 3, 4, 1]),
    (6, Cert.leaf [] [2, 1, 0] [] [7, 8, 6]),
    (7, Cert.leaf [] [2, 1, 0] [] [7, 8]),
    (9, Cert.leaf [] [2, 6, 8, 9] [7] [0, 3, 4, 1])
  ]

def cert_top_6_8_5_9 : Cert :=
  Cert.branch 4 [
    (0, cert_top_6_8_5_9_4_0),
    (2, cert_top_6_8_5_9_4_2),
    (3, cert_top_6_8_5_9_4_3),
    (6, cert_top_6_8_5_9_4_6),
    (7, cert_top_6_8_5_9_4_7),
    (8, cert_top_6_8_5_9_4_8),
    (9, cert_top_6_8_5_9_4_9)
  ]

def cert_top_6_8 : Cert :=
  Cert.branch 5 [
    (0, cert_top_6_8_5_0),
    (3, cert_top_6_8_5_3),
    (4, cert_top_6_8_5_4),
    (6, cert_top_6_8_5_6),
    (7, cert_top_6_8_5_7),
    (8, cert_top_6_8_5_8),
    (9, cert_top_6_8_5_9)
  ]

def cert_top_6_9 : Cert :=
  Cert.leaf [] [2, 6, 9] [7] [0, 3, 4, 1]

def cert_top : Cert :=
  Cert.branch 6 [
    (0, cert_top_6_0),
    (2, cert_top_6_2),
    (3, cert_top_6_3),
    (4, cert_top_6_4),
    (5, cert_top_6_5),
    (8, cert_top_6_8),
    (9, cert_top_6_9)
  ]

lemma cert_top_6_0_ok : checkCert [(6, 0)] cert_top_6_0 = true := by decide

lemma cert_top_6_2_ok : checkCert [(6, 2)] cert_top_6_2 = true := by decide

lemma cert_top_6_3_ok : checkCert [(6, 3)] cert_top_6_3 = true := by decide

lemma cert_top_6_4_ok : checkCert [(6, 4)] cert_top_6_4 = true := by decide

lemma cert_top_6_5_ok : checkCert [(6, 5)] cert_top_6_5 = true := by decide

lemma cert_top_6_8_5_0_ok : checkCert [(5, 0), (6, 8)] cert_top_6_8_5_0 = true := by decide

lemma cert_top_6_8_5_3_ok : checkCert [(5, 3), (6, 8)] cert_top_6_8_5_3 = true := by decide

lemma cert_top_6_8_5_4_ok : checkCert [(5, 4), (6, 8)] cert_top_6_8_5_4 = true := by decide

lemma cert_top_6_8_5_6_ok : checkCert [(5, 6), (6, 8)] cert_top_6_8_5_6 = true := by decide

lemma cert_top_6_8_5_7_ok : checkCert [(5, 7), (6, 8)] cert_top_6_8_5_7 = true := by decide

lemma cert_top_6_8_5_8_ok : checkCert [(5, 8), (6, 8)] cert_top_6_8_5_8 = true := by decide

lemma cert_top_6_8_5_9_4_0_ok : checkCert [(4, 0), (5, 9), (6, 8)] cert_top_6_8_5_9_4_0 = true := by decide

lemma cert_top_6_8_5_9_4_2_ok : checkCert [(4, 2), (5, 9), (6, 8)] cert_top_6_8_5_9_4_2 = true := by decide

lemma cert_top_6_8_5_9_4_3_ok : checkCert [(4, 3), (5, 9), (6, 8)] cert_top_6_8_5_9_4_3 = true := by decide

lemma cert_top_6_8_5_9_4_6_ok : checkCert [(4, 6), (5, 9), (6, 8)] cert_top_6_8_5_9_4_6 = true := by decide

lemma cert_top_6_8_5_9_4_7_ok : checkCert [(4, 7), (5, 9), (6, 8)] cert_top_6_8_5_9_4_7 = true := by decide

lemma cert_top_6_8_5_9_4_8_ok : checkCert [(4, 8), (5, 9), (6, 8)] cert_top_6_8_5_9_4_8 = true := by decide

lemma cert_top_6_8_5_9_4_9_ok : checkCert [(4, 9), (5, 9), (6, 8)] cert_top_6_8_5_9_4_9 = true := by decide

lemma cert_top_6_8_5_9_ok : checkCert [(5, 9), (6, 8)] cert_top_6_8_5_9 = true := by
  simp only [cert_top_6_8_5_9, checkCert, checkCases, cert_top_6_8_5_9_4_0_ok, cert_top_6_8_5_9_4_2_ok, cert_top_6_8_5_9_4_3_ok, cert_top_6_8_5_9_4_6_ok, cert_top_6_8_5_9_4_7_ok, cert_top_6_8_5_9_4_8_ok, cert_top_6_8_5_9_4_9_ok, Bool.and_true]
  decide

lemma cert_top_6_8_ok : checkCert [(6, 8)] cert_top_6_8 = true := by
  simp only [cert_top_6_8, checkCert, checkCases, cert_top_6_8_5_0_ok, cert_top_6_8_5_3_ok, cert_top_6_8_5_4_ok, cert_top_6_8_5_6_ok, cert_top_6_8_5_7_ok, cert_top_6_8_5_8_ok, cert_top_6_8_5_9_ok, Bool.and_true]
  decide

lemma cert_top_6_9_ok : checkCert [(6, 9)] cert_top_6_9 = true := by decide

lemma cert_top_ok : checkCert [] cert_top = true := by
  simp only [cert_top, checkCert, checkCases, cert_top_6_0_ok, cert_top_6_2_ok, cert_top_6_3_ok, cert_top_6_4_ok, cert_top_6_5_ok, cert_top_6_8_ok, cert_top_6_9_ok, Bool.and_true]
  decide

end PEqualNP.Outside.L_lib_28936

theorem PEqualNP.Outside.L_lib_28936 : (
  let N : List (List ℕ) := [[2, 3], [0, 9], [1, 6], [2, 4], [1, 5], [1, 2], [1, 7], [0, 8], [0, 1], [0, 2]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28936.sound hM [] (fun _ h => by simp at h)
    PEqualNP.Outside.L_lib_28936.cert_top PEqualNP.Outside.L_lib_28936.cert_top_ok
