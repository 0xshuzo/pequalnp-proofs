import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29154_aux

private def baseN : List (List ℕ) :=
  [[7, 8], [2, 9], [3, 10], [4, 5], [11, 12], [0, 6], [0, 13],
   [1, 2, 8], [1, 2], [2, 3], [3, 4], [5, 6, 12], [5, 6], [0, 1]]

private def memN (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if Nat.beq x a then true else memN a xs

private lemma memN_iff {a : ℕ} {l : List ℕ} : memN a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons x xs ih =>
    unfold memN
    cases hq : Nat.beq x a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      have hne : x ≠ a := Nat.ne_of_beq_eq_false hq
      exact ⟨Or.inr, fun h => h.resolve_left (fun heq => hne heq.symm)⟩
    · have heq : x = a := Nat.eq_of_beq_eq_true hq
      subst heq; simp

private def memPair (u v : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a, b) :: xs => if Nat.beq a u && Nat.beq b v then true else memPair u v xs

private lemma memPair_iff {u v : ℕ} {l : List (ℕ × ℕ)} : memPair u v l = true ↔ (u, v) ∈ l := by
  induction l with
  | nil => simp [memPair]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    unfold memPair
    cases ha : Nat.beq a u <;> cases hb : Nat.beq b v
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, Prod.mk.injEq]
      have hne : a ≠ u := Nat.ne_of_beq_eq_false ha
      exact ⟨Or.inr, fun h => h.resolve_left (fun ⟨h1, _⟩ => hne h1.symm)⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, Prod.mk.injEq]
      have hne : a ≠ u := Nat.ne_of_beq_eq_false ha
      exact ⟨Or.inr, fun h => h.resolve_left (fun ⟨h1, _⟩ => hne h1.symm)⟩
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, Prod.mk.injEq]
      have hne : b ≠ v := Nat.ne_of_beq_eq_false hb
      exact ⟨Or.inr, fun h => h.resolve_left (fun ⟨_, h2⟩ => hne h2.symm)⟩
    · have h1 : a = u := Nat.eq_of_beq_eq_true ha
      have h2 : b = v := Nat.eq_of_beq_eq_true hb
      subst h1; subst h2; simp

private def edgeOk (added : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  memN v (baseN.getD u []) || memPair u v added

private def chainOk (added : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => if edgeOk added a b then chainOk added (b :: t) else false

private lemma chainOk_get {added : List (ℕ × ℕ)} {l : List ℕ} (h : chainOk added l = true) :
    ∀ i : ℕ, i + 1 < l.length → edgeOk added (l.getD i 0) (l.getD (i + 1) 0) = true := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    cases t with
    | nil => intro i hi; simp at hi
    | cons b s =>
      unfold chainOk at h
      cases he : edgeOk added a b
      · rw [he] at h; cases h
      rw [he] at h; simp only [↓reduceIte] at h
      intro i hi
      cases i with
      | zero => simpa [List.getD] using he
      | succ j =>
        have hj : j + 1 < (b :: s).length := by simpa using hi
        simpa [List.getD] using ih h j hj

private def lastN : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | _ :: t => lastN t

private lemma lastN_eq {l : List ℕ} (hl : l ≠ []) : lastN l = l.getD (l.length - 1) 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp [lastN, List.getD]
    | cons b s =>
      simp only [lastN, List.length_cons, Nat.add_sub_cancel]
      have ht : b :: s ≠ [] := List.cons_ne_nil _ _
      rw [ih ht]
      simp [List.getD]

private def lassoOk (added : List (ℕ × ℕ)) (start : ℕ) (pref cyc : List ℕ) : Bool :=
  match cyc with
  | [] => false
  | c0 :: _ =>
    let all := pref ++ cyc
    match all with
    | [] => false
    | a0 :: _ =>
      Nat.beq a0 start && chainOk added all && edgeOk added (lastN all) c0

private def evalLasso (pref cyc : List ℕ) (i : ℕ) : ℕ :=
  if i < pref.length then pref.getD i 0
  else cyc.getD ((i - pref.length) % cyc.length) 0

private lemma getD_mem {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma evalLasso_mem {pref cyc : List ℕ} (hcyc : cyc ≠ []) (i : ℕ) :
    evalLasso pref cyc i ∈ pref ++ cyc := by
  unfold evalLasso
  split
  · rename_i h
    exact List.mem_append_left _ (getD_mem h)
  · have hpos : 0 < cyc.length := List.length_pos_of_ne_nil hcyc
    exact List.mem_append_right _ (getD_mem (Nat.mod_lt _ hpos))

private lemma getD_append_left {a b : List ℕ} {i : ℕ} (hi : i < a.length) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

private lemma getD_append_right {a b : List ℕ} {i : ℕ} (hi : a.length ≤ i) (hi2 : i < a.length + b.length) :
    (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
    List.getElem_append_right hi]

private lemma mod_succ_lt {k m : ℕ} (h : k % m + 1 < m) : (k + 1) % m = k % m + 1 := by
  have hm : 1 < m := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt h]

private lemma mod_succ_eq {k m : ℕ} (_ : 0 < m) (h : k % m + 1 = m) : (k + 1) % m = 0 := by
  have h1 : k + 1 = m * (k / m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.div_add_mod k m
    omega
  rw [h1, Nat.mul_mod_right]

private lemma lassoOk_sound {added : List (ℕ × ℕ)} {start : ℕ} {pref cyc : List ℕ}
    (h : lassoOk added start pref cyc = true) :
    cyc ≠ [] ∧ evalLasso pref cyc 0 = start ∧
    ∀ i : ℕ, edgeOk added (evalLasso pref cyc i) (evalLasso pref cyc (i + 1)) = true := by
  unfold lassoOk at h
  cases cyc with
  | nil => cases h
  | cons c0 cs =>
    dsimp only at h
    set cyc := c0 :: cs
    set all := pref ++ cyc
    have hcyc_ne : cyc ≠ [] := List.cons_ne_nil _ _
    have hcyc_pos : 0 < cyc.length := by simp [cyc]
    have hall_ne : all ≠ [] := by simp [all, cyc]
    cases hall_eq : all with
    | nil => exact absurd hall_eq hall_ne
    | cons a0 as =>
      rw [hall_eq] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨hstart, hchain⟩, hback⟩
      have ha0 : a0 = start := Nat.eq_of_beq_eq_true hstart
      rw [← hall_eq] at hchain hback
      have h0 : evalLasso pref cyc 0 = start := by
        unfold evalLasso
        by_cases hp : 0 < pref.length
        · simp only [hp, ↓reduceIte]
          have : all.getD 0 0 = a0 := by rw [hall_eq]; rfl
          rw [← ha0, ← this, getD_append_left hp]
        · have hpe : pref.length = 0 := by omega
          have hpn : pref = [] := List.eq_nil_of_length_eq_zero hpe
          rw [if_neg hp]
          simp only [hpe, Nat.sub_zero, Nat.zero_mod]
          have : all = cyc := by simp [all, hpn]
          have hc0 : a0 = c0 := by
            have := hall_eq.symm.trans this
            simpa [cyc] using congrArg List.head? this
          rw [← ha0, hc0]; rfl
      refine ⟨hcyc_ne, h0, ?_⟩
      intro i
      unfold evalLasso
      by_cases hi1 : i + 1 < pref.length
      · have hi0 : i < pref.length := by omega
        simp only [hi0, hi1, ↓reduceIte]
        rw [← getD_append_left hi0, ← getD_append_left hi1]
        exact chainOk_get hchain i (by simp [all]; omega)
      · by_cases hi0 : i < pref.length
        · have heqi : i + 1 = pref.length := by omega
          rw [if_pos hi0, if_neg hi1]
          simp only [heqi, Nat.sub_self, Nat.zero_mod]
          have h1 : pref.getD i 0 = all.getD i 0 := (getD_append_left hi0).symm
          have h2 : cyc.getD 0 0 = all.getD (i + 1) 0 := by
            rw [heqi, getD_append_right (le_refl _) (by omega), Nat.sub_self]
          rw [h1, h2]
          exact chainOk_get hchain i (by simp [all]; omega)
        · simp only [hi0, hi1, ↓reduceIte]
          set r := (i - pref.length) % cyc.length
          have hr : r < cyc.length := Nat.mod_lt _ hcyc_pos
          have hsucc : i + 1 - pref.length = (i - pref.length) + 1 := by omega
          rw [hsucc]
          by_cases hlast : r + 1 < cyc.length
          · rw [mod_succ_lt hlast]
            have h1 : cyc.getD r 0 = all.getD (pref.length + r) 0 := by
              rw [getD_append_right (by omega) (by omega), Nat.add_sub_cancel_left]
            have h2 : cyc.getD (r + 1) 0 = all.getD (pref.length + r + 1) 0 := by
              rw [getD_append_right (by omega) (by omega)]
              congr 1; omega
            rw [h1, h2]
            exact chainOk_get hchain (pref.length + r) (by simp [all]; omega)
          · have hreq : r + 1 = cyc.length := by omega
            rw [mod_succ_eq hcyc_pos hreq]
            have h1 : cyc.getD r 0 = lastN all := by
              rw [lastN_eq hall_ne, getD_append_right (by simp [all]; omega) (by simp [all]; omega)]
              congr 1; simp [all]; omega
            rw [h1]
            exact hback

private def disjLists (a b : List ℕ) : Bool :=
  a.all (fun x => !(memN x b))

private lemma disjLists_sound {a b : List ℕ} (h : disjLists a b = true) :
    ∀ x ∈ a, ∀ y ∈ b, x ≠ y := by
  intro x hx y hy hxy
  subst hxy
  unfold disjLists at h
  rw [List.all_eq_true] at h
  have h1 := h x hx
  simp only [Bool.not_eq_true'] at h1
  have h2 : memN x b = true := memN_iff.mpr hy
  rw [h2] at h1; cases h1

private inductive Cert where
  | win (p1 p2 q1 q2 : List ℕ) : Cert
  | branch (v : ℕ) (cases : List (ℕ × Cert)) : Cert

private def findCase (w : ℕ) : List (ℕ × Cert) → Option Cert
  | [] => none
  | (k, c) :: t => if Nat.beq k w then some c else findCase w t

private def checkAllW (added : List (ℕ × ℕ)) (v : ℕ) (cases : List (ℕ × Cert))
    (checkCert : List (ℕ × ℕ) → Cert → Bool) : ℕ → Bool
  | 0 => true
  | w + 1 =>
    let ok :=
      if Nat.beq w v || memN w (baseN.getD v []) then true
      else match findCase w cases with
           | some sub => checkCert ((v, w) :: added) sub
           | none => false
    if ok then checkAllW added v cases checkCert w else false

private def checkCert : ℕ → List (ℕ × ℕ) → Cert → Bool
  | 0, _, _ => false
  | _, added, .win p1 p2 q1 q2 =>
    lassoOk added 4 p1 p2 && lassoOk added 6 q1 q2 && disjLists (p1 ++ p2) (q1 ++ q2)
  | fuel + 1, added, .branch v cases =>
    Nat.ble (v + 1) 14 && Nat.ble (baseN.getD v []).length 2 &&
      checkAllW added v cases (checkCert fuel) 14

private lemma checkAllW_sound {added : List (ℕ × ℕ)} {v : ℕ} {cases : List (ℕ × Cert)}
    {f : List (ℕ × ℕ) → Cert → Bool} {n : ℕ}
    (h : checkAllW added v cases f n = true) :
    ∀ w < n, w ≠ v → w ∉ baseN.getD v [] →
      ∃ sub, findCase w cases = some sub ∧ f ((v, w) :: added) sub = true := by
  induction n with
  | zero => intro w hw; omega
  | succ m ih =>
    unfold checkAllW at h
    dsimp only at h
    cases hok : (if Nat.beq m v || memN m (baseN.getD v []) then true
      else match findCase m cases with | some sub => f ((v, m) :: added) sub | none => false)
    · rw [hok] at h; simp at h
    rw [hok] at h; simp only [↓reduceIte] at h
    intro w hw hne hnm
    by_cases hwm : w = m
    · subst hwm
      have h1 : Nat.beq w v = false := by
        cases hq : Nat.beq w v
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) hne
      have h2 : memN w (baseN.getD v []) = false := by
        cases hmem : memN w (baseN.getD v [])
        · rfl
        · exact absurd (memN_iff.mp hmem) hnm
      rw [h1, h2] at hok
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok
      cases hf : findCase w cases with
      | none => rw [hf] at hok; cases hok
      | some sub =>
        rw [hf] at hok
        exact ⟨sub, rfl, hok⟩
    · exact ih h w (by omega) hne hnm

private lemma checkCert_sound {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    {fuel : ℕ} {added : List (ℕ × ℕ)} (hadd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    {c : Cert} (hchk : checkCert fuel added c = true) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing added c with
  | zero => cases hchk
  | succ f ih =>
  cases c with
  | win p1 p2 q1 q2 =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hp, hq⟩, hdisj⟩
    rcases lassoOk_sound hp with ⟨hp2ne, hp0, hpedge⟩
    rcases lassoOk_sound hq with ⟨hq2ne, hq0, hqedge⟩
    have hedge : ∀ u v : ℕ, u < 14 → edgeOk added u v = true → v ∈ M.getD u [] := by
      intro u v hu he
      unfold edgeOk at he
      simp only [Bool.or_eq_true, memN_iff, memPair_iff] at he
      rcases he with hbase | hmem
      · exact (hM u hu).1 v hbase
      · exact hadd (u, v) hmem
    have hlt : ∀ u v : ℕ, u < 14 → edgeOk added u v = true → v < 14 := by
      intro u v hu he
      exact ((hM u hu).2.1 v (hedge u v hu he)).1
    have hp_lt : ∀ i : ℕ, evalLasso p1 p2 i < 14 := by
      intro i
      induction i with
      | zero => rw [hp0]; omega
      | succ k ih => exact hlt _ _ ih (hpedge k)
    have hq_lt : ∀ i : ℕ, evalLasso q1 q2 i < 14 := by
      intro i
      induction i with
      | zero => rw [hq0]; omega
      | succ k ih => exact hlt _ _ ih (hqedge k)
    refine ⟨evalLasso p1 p2, evalLasso q1 q2, hp0, hq0, ?_, ?_⟩
    · intro i
      exact ⟨hedge _ _ (hp_lt i) (hpedge i), hedge _ _ (hq_lt i) (hqedge i)⟩
    · intro i j
      exact disjLists_sound hdisj _ (evalLasso_mem hp2ne i) _ (evalLasso_mem hq2ne j)
  | branch v cases =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hvlt, hblen⟩, hall⟩
    have hv : v < 14 := by have := Nat.le_of_ble_eq_true hvlt; omega
    have hbl : (baseN.getD v []).length ≤ 2 := Nat.le_of_ble_eq_true hblen
    have hcard_base : (baseN.getD v []).toFinset.card ≤ 2 :=
      le_trans (List.toFinset_card_le _) hbl
    have hcard_M : 3 ≤ (M.getD v []).toFinset.card := (hM v hv).2.2
    have hne_sub : ¬ (M.getD v []).toFinset ⊆ (baseN.getD v []).toFinset := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    rw [Finset.not_subset] at hne_sub
    rcases hne_sub with ⟨w, hwM, hwB⟩
    rw [List.mem_toFinset] at hwM hwB
    rcases (hM v hv).2.1 w hwM with ⟨hwlt, hwne⟩
    rcases checkAllW_sound hall w hwlt hwne hwB with ⟨sub, hfind, hsubchk⟩
    have hadd' : ∀ p ∈ (v, w) :: added, p.2 ∈ M.getD p.1 [] := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hwM
      · exact hadd p hp'
    exact ih hadd' hsubchk

private def w0 : Cert := .win [] [4, 11, 12, 0, 7, 2, 10] [6, 13] [1, 9, 3, 5]
private def w1 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 13, 2, 3, 5]
private def w2 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 13, 3, 5]
private def w3 : Cert := .win [] [4, 11, 5, 1, 2, 3] [6] [0, 7, 8]
private def w4 : Cert := .win [] [4, 11, 5, 1, 2, 10] [6] [0, 7, 8, 3]
private def w5 : Cert := .win [] [4, 11, 5, 1, 9, 3] [6] [0, 7, 2, 10]
private def w6 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6] [1, 2, 10]
private def w7 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 1] [2, 10]
private def w8 : Cert := .win [] [4, 11, 12, 1, 9, 3] [6] [0, 7, 2, 10, 5]
private def w9 : Cert := .win [] [4, 11, 5, 0, 7, 8] [] [6, 1, 2, 10]
private def w10 : Cert := .win [] [4, 11, 5, 0, 8] [6] [1, 2, 10, 7]
private def w11 : Cert := .win [] [4, 11, 5, 1, 9, 3] [6, 0, 7] [2, 10, 8]
private def w12 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 1] [2, 10, 9]
private def w13 : Cert := .win [] [4, 12, 1, 9, 3] [6] [0, 7, 2, 10, 11, 5]
private def w14 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6] [1, 2, 10, 12]
private def w15 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6] [1, 2, 10, 13]
private def w16 : Cert := .win [] [4, 11, 12, 1, 2, 3] [6] [0, 7, 8, 5]
private def w17 : Cert := .win [] [4, 11, 5, 1, 2, 3] [] [6, 0, 7, 8]
private def w18 : Cert := .win [] [4, 11, 5, 1, 2, 3] [6, 0] [7, 8]
private def w19 : Cert := .win [] [4, 11, 5, 1, 2, 3] [6] [0, 7, 8, 9]
private def w20 : Cert := .win [] [4, 11, 5, 1, 9, 3] [6] [0, 7, 2]
private def w21 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6] [1, 2]
private def w22 : Cert := .win [] [4, 11, 5, 1, 2] [6] [0, 7, 8, 10, 3]
private def w23 : Cert := .win [4, 11] [5, 1, 2] [6] [0, 7, 8, 10, 3]
private def w24 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [] [6, 1, 2]
private def w25 : Cert := .win [] [4, 11, 5, 0, 8, 10] [6] [1, 2, 7]
private def w26 : Cert := .win [] [4, 11, 5, 1, 9, 3] [6, 0, 7] [2, 8]
private def w27 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6, 1] [2, 9]
private def w28 : Cert := .win [4] [11, 5, 1, 2] [6] [0, 7, 8, 10, 3]
private def w29 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6] [1, 2, 12]
private def w30 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6] [1, 2, 13]
private def w31 : Cert := .win [] [4, 12, 1, 2, 3] [6] [0, 7, 8, 11, 5]
private def w32 : Cert := .win [] [4, 11, 5, 1, 2, 3] [] [6, 0, 7, 8, 12]
private def w33 : Cert := .win [] [4, 11, 5, 1, 2, 3] [6] [0, 7, 8, 13]
private def w34 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 2, 3, 5]
private def w35 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 3, 5]
private def w36 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 13] [1, 2, 10]
private def w37 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 13, 1] [2, 10]
private def w38 : Cert := .win [] [4, 11, 5, 0, 7, 8] [] [6, 13, 1, 2, 10]
private def w39 : Cert := .win [] [4, 11, 5, 0, 8] [6, 13] [1, 2, 10, 7]
private def w40 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 13, 1] [2, 10, 9]
private def w41 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 13] [1, 2, 10, 12]
private def w42 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6] [13, 1, 2, 10]
private def w43 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6, 13] [1, 2]
private def w44 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [] [6, 13, 1, 2]
private def w45 : Cert := .win [] [4, 11, 5, 0, 8, 10] [6, 13] [1, 2, 7]
private def w46 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6, 13, 1] [2, 9]
private def w47 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6, 13] [1, 2, 12]
private def w48 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6] [13, 1, 2]
private def w49 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 5]
private def w50 : Cert := .win [4, 11, 12] [1, 0, 8] [] [6, 7, 2, 3, 5]
private def w51 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 8, 2, 3, 5]
private def w52 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 9, 2, 3, 5]
private def w53 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 10, 3, 5]
private def w54 : Cert := .win [4, 12] [1, 0, 7] [] [6, 11, 5]
private def w55 : Cert := .win [4, 11, 5] [0, 7, 1] [] [6, 12]
private def w56 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 13, 5]
private def w57 : Cert := .win [4, 11, 5] [0, 7, 1] [] [6, 13]
private def w58 : Cert := .win [4, 11, 12] [1, 0, 8] [] [6, 13, 7, 2, 3, 5]
private def w59 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 13, 8, 2, 3, 5]
private def w60 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 13, 9, 2, 3, 5]
private def w61 : Cert := .win [4, 11, 12] [1, 0, 7] [] [6, 13, 10, 3, 5]
private def w62 : Cert := .win [4, 12] [1, 0, 7] [] [6, 13, 11, 5]
private def w63 : Cert := .win [4, 11, 5] [0, 7, 1] [] [6, 13, 12]
private def w64 : Cert := .win [] [4, 11, 12, 2, 3] [6] [0, 7, 1]
private def w65 : Cert := .win [] [4, 11, 12, 3] [6] [0, 7, 1]
private def w66 : Cert := .win [] [4, 11, 12] [6] [0, 7, 1]
private def w67 : Cert := .win [] [4, 11, 12, 7, 2, 3] [6] [0, 8, 1]
private def w68 : Cert := .win [] [4, 11, 12, 8, 2, 3] [6] [0, 7, 1]
private def w69 : Cert := .win [] [4, 11, 12, 9, 2, 3] [6] [0, 7, 1]
private def w70 : Cert := .win [] [4, 11, 12, 10] [6] [0, 7, 1]
private def w71 : Cert := .win [4] [11, 12] [6] [0, 7, 1]
private def w72 : Cert := .win [] [4, 11, 12, 13, 0, 7, 2, 10] [6] [1, 9, 3, 5]
private def w73 : Cert := .win [4, 11, 12, 13] [0, 7, 1] [] [6, 2, 3, 5]
private def w74 : Cert := .win [4, 11, 12, 13] [0, 7, 1] [] [6, 3, 5]
private def w75 : Cert := .win [] [4, 11, 12, 13, 2, 3] [6] [0, 7, 1]
private def w76 : Cert := .win [] [4, 11, 12, 13, 3] [6] [0, 7, 1]
private def w77 : Cert := .win [] [4, 11, 12, 13] [6] [0, 7, 1]
private def w78 : Cert := .win [] [4, 11, 12, 13, 1, 9, 3] [6] [0, 7, 2, 10, 5]
private def w79 : Cert := .win [] [4, 12, 5, 0, 7, 8] [] [6, 13, 1, 2, 10, 11]
private def w80 : Cert := .win [] [4, 11, 5, 0, 7, 8] [] [6, 13, 1, 2, 10, 12]
private def w81 : Cert := .win [] [4, 11, 12, 13, 1, 2, 3] [6] [0, 7, 8, 5]
private def w82 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [] [6, 13, 1, 2, 12]
private def w83 : Cert := .win [] [4, 12, 5, 1, 2, 3] [] [6, 0, 7, 8, 11]
private def w84 : Cert := .win [] [4, 11, 12, 13, 7, 2, 3] [6] [0, 8, 1]
private def w85 : Cert := .win [] [4, 11, 12, 13, 8, 2, 3] [6] [0, 7, 1]
private def w86 : Cert := .win [] [4, 11, 12, 13, 9, 2, 3] [6] [0, 7, 1]
private def w87 : Cert := .win [] [4, 11, 12, 13, 10] [6] [0, 7, 1]
private def w88 : Cert := .win [4] [11, 12, 13] [6] [0, 7, 1]
private def w89 : Cert := .win [4, 11, 12, 13] [0, 7, 1] [] [6, 5]
private def w90 : Cert := .win [4, 11, 12, 13] [0, 8, 1] [] [6, 7, 2, 3, 5]
private def w91 : Cert := .win [4, 11, 12, 13] [0, 7, 1] [] [6, 8, 2, 3, 5]
private def w92 : Cert := .win [4, 11, 12, 13] [0, 7, 1] [] [6, 9, 2, 3, 5]
private def w93 : Cert := .win [4, 11, 12, 13] [0, 7, 1] [] [6, 10, 3, 5]
private def w94 : Cert := .win [4, 12, 5] [0, 7, 1] [] [6, 11]
private def w95 : Cert := .win [] [4, 11, 5, 1, 3] [6] [0, 7, 2, 10]
private def w96 : Cert := .win [4, 11, 5] [0, 7, 8] [6, 13] [1, 2, 10]
private def w97 : Cert := .win [4, 11, 5] [0, 7, 8, 3] [6, 13] [1, 2, 10]
private def w98 : Cert := .win [4, 11] [5, 0, 7, 8] [6, 13] [1, 2, 10]
private def w99 : Cert := .win [4, 11, 5, 0] [7, 8] [6, 13] [1, 2, 10]
private def w100 : Cert := .win [4, 11, 5] [0, 7, 8, 9] [6, 13] [1, 2, 10]
private def w101 : Cert := .win [] [4, 11, 5, 1, 3] [6] [0, 7, 2]
private def w102 : Cert := .win [] [4, 11, 5, 1, 3] [6, 0, 7] [2, 8]
private def w103 : Cert := .win [4] [11, 5, 0, 7, 8] [6, 13] [1, 2, 10]
private def w104 : Cert := .win [4, 11] [5, 0, 7, 8, 12] [6, 13] [1, 2, 10]
private def w105 : Cert := .win [] [4, 11, 5, 1, 3] [6, 0, 7] [2, 10]
private def w106 : Cert := .win [] [4, 11, 12, 0, 7, 2, 10] [6, 13] [1, 3, 5]
private def w107 : Cert := .win [] [4, 11, 12, 1, 3] [6] [0, 7, 2, 10, 5]
private def w108 : Cert := .win [] [4, 11, 12, 2, 3] [6] [0, 7, 1, 9]
private def w109 : Cert := .win [] [4, 11, 12, 3] [6] [0, 7, 1, 2, 10, 5]
private def w110 : Cert := .win [] [4, 11, 12] [6] [0, 7, 1, 2, 3]
private def w111 : Cert := .win [] [4, 11, 12, 7, 1, 3] [6] [0, 8, 2, 10, 5]
private def w112 : Cert := .win [] [4, 11, 12, 8, 1, 3] [6] [0, 7, 2, 10, 5]
private def w113 : Cert := .win [] [4, 11, 12, 9, 0, 7, 2, 10] [6, 13] [1, 3, 5]
private def w114 : Cert := .win [] [4, 11, 12, 10] [6] [0, 7, 1, 2, 3]
private def w115 : Cert := .win [4] [11, 12] [6] [0, 7, 1, 2, 3]
private def w116 : Cert := .win [] [4, 11, 12, 13, 1, 3] [6] [0, 7, 2, 10, 5]
private def w117 : Cert := .win [] [4, 11, 5, 1, 3] [] [6, 0, 7, 2, 10]
private def w118 : Cert := .win [] [4, 11, 5, 1, 3] [6, 0] [7, 2, 10]
private def w119 : Cert := .win [] [4, 11, 5, 1, 3] [6, 0, 7] [2, 10, 8]
private def w120 : Cert := .win [] [4, 11, 5, 1, 3] [6] [0, 7, 2, 10, 9]
private def w121 : Cert := .win [] [4, 12, 5, 1, 3] [] [6, 0, 7, 2, 10, 11]
private def w122 : Cert := .win [] [4, 11, 5, 1, 3] [] [6, 0, 7, 2, 10, 12]
private def w123 : Cert := .win [] [4, 11, 5, 1, 3] [6] [0, 7, 2, 10, 13]
private def w124 : Cert := .win [] [4, 11, 5, 1] [6] [0, 7, 2, 3]
private def w125 : Cert := .win [4, 11] [5, 1] [6] [0, 7, 2, 3]
private def w126 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [] [6, 13, 1]
private def w127 : Cert := .win [4, 11, 5] [0, 8, 2, 3] [6, 13] [1, 7]
private def w128 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [6, 13] [1, 8]
private def w129 : Cert := .win [] [4, 11, 5, 1, 10] [6] [0, 7, 2, 3]
private def w130 : Cert := .win [4] [11, 5, 1] [6] [0, 7, 2, 3]
private def w131 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [] [6, 13, 1, 12]
private def w132 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [6] [13, 1]
private def w133 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [6, 13] [1, 9]
private def w134 : Cert := .win [] [4, 11, 5, 1, 9] [6] [0, 7, 2, 3]
private def w135 : Cert := .win [4, 11] [5, 1, 9] [6] [0, 7, 2, 3]
private def w136 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [] [6, 13, 1, 9]
private def w137 : Cert := .win [4, 11, 5] [0, 8, 2, 3] [6, 13] [1, 9, 7]
private def w138 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [6, 13] [1, 9, 8]
private def w139 : Cert := .win [] [4, 11, 5, 1, 9, 10] [6] [0, 7, 2, 3]
private def w140 : Cert := .win [4] [11, 5, 1, 9] [6] [0, 7, 2, 3]
private def w141 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [] [6, 13, 1, 9, 12]
private def w142 : Cert := .win [4, 11, 5] [0, 7, 2, 3] [6] [13, 1, 9]
private def w143 : Cert := .win [] [4, 11, 5, 2, 10] [6] [0, 7, 1, 9, 3]
private def w144 : Cert := .win [] [4, 11, 5, 3] [6] [0, 7, 1, 2, 10]
private def w145 : Cert := .win [] [4, 11, 5, 3] [6, 0, 7] [1, 2, 10]
private def w146 : Cert := .win [] [4, 11, 5, 3] [6, 0, 7, 1] [2, 10]
private def w147 : Cert := .win [] [4, 11, 12, 0, 7, 2, 10] [6, 13, 1, 9] [3, 5]
private def w148 : Cert := .win [] [4, 11, 12, 2, 10] [6] [0, 7, 1, 9, 3]
private def w149 : Cert := .win [] [4, 11, 12, 7, 1, 9, 3] [6] [0, 8, 2, 10, 5]
private def w150 : Cert := .win [] [4, 11, 12, 8, 1, 9, 3] [6] [0, 7, 2, 10, 5]
private def w151 : Cert := .win [] [4, 11, 12, 9, 3] [6] [0, 7, 1, 2, 10, 5]
private def w152 : Cert := .win [] [4, 11, 5, 3] [] [6, 0, 7, 1, 2, 10]
private def w153 : Cert := .win [] [4, 11, 5, 3] [6, 0] [7, 1, 2, 10]
private def w154 : Cert := .win [] [4, 11, 5, 3] [6, 0, 7] [1, 2, 10, 8]
private def w155 : Cert := .win [] [4, 11, 5, 3] [6, 0, 7, 1] [2, 10, 9]
private def w156 : Cert := .win [] [4, 12, 5, 3] [] [6, 0, 7, 1, 2, 10, 11]
private def w157 : Cert := .win [] [4, 11, 5, 3] [] [6, 0, 7, 1, 2, 10, 12]
private def w158 : Cert := .win [] [4, 11, 5, 3] [6] [0, 7, 1, 2, 10, 13]
private def w159 : Cert := .win [] [4, 11, 5] [6] [0, 7, 1, 2, 3]
private def w160 : Cert := .win [] [4, 11, 5, 7, 2, 10] [6] [0, 8, 1, 9, 3]
private def w161 : Cert := .win [] [4, 11, 5, 8, 2, 10] [6] [0, 7, 1, 9, 3]
private def w162 : Cert := .win [] [4, 11, 5, 9, 3] [6] [0, 7, 1, 2, 10]
private def w163 : Cert := .win [] [4, 11, 5, 9, 3] [6, 0, 7] [1, 2, 10]
private def w164 : Cert := .win [] [4, 11, 5, 9, 3] [6, 0, 7, 1] [2, 10]
private def w165 : Cert := .win [] [4, 11, 12, 0, 7, 2, 10] [] [6, 13, 1, 9, 3, 5]
private def w166 : Cert := .win [] [4, 11, 5, 9, 3] [] [6, 0, 7, 1, 2, 10]
private def w167 : Cert := .win [] [4, 11, 5, 9, 3] [6, 0] [7, 1, 2, 10]
private def w168 : Cert := .win [] [4, 11, 5, 9, 3] [6, 0, 7] [1, 2, 10, 8]
private def w169 : Cert := .win [4, 11, 5] [0, 7, 8] [6, 13, 1] [2, 10, 9]
private def w170 : Cert := .win [4, 11, 5] [0, 7, 8, 3] [6, 13, 1] [2, 10, 9]
private def w171 : Cert := .win [4, 11] [5, 0, 7, 8] [6, 13, 1] [2, 10, 9]
private def w172 : Cert := .win [] [4, 11, 5, 9, 2, 3] [] [6, 0, 7, 8]
private def w173 : Cert := .win [4, 11, 5, 0] [7, 8] [6, 13, 1] [2, 10, 9]
private def w174 : Cert := .win [] [4, 11, 12, 1, 2, 3] [6] [0, 7, 8, 9]
private def w175 : Cert := .win [] [4, 11, 12, 3] [6] [0, 7, 1, 2, 10, 9]
private def w176 : Cert := .win [] [4, 11, 12, 7, 1, 2, 3] [6] [0, 8, 9]
private def w177 : Cert := .win [] [4, 11, 12, 8, 2, 3] [6] [0, 7, 1, 9]
private def w178 : Cert := .win [4, 11, 12] [9, 0, 7, 8] [] [6, 13, 1, 2, 3, 5]
private def w179 : Cert := .win [] [4, 11, 12, 13, 1, 2, 3] [6] [0, 7, 8, 9]
private def w180 : Cert := .win [] [4, 11, 5, 9, 3] [6] [0, 7, 1, 2]
private def w181 : Cert := .win [] [4, 11, 5, 9, 2] [6] [0, 7, 8, 10, 3]
private def w182 : Cert := .win [4, 11] [5, 9, 2] [6] [0, 7, 8, 10, 3]
private def w183 : Cert := .win [] [4, 11, 5, 9, 3] [6, 0, 7] [1, 2, 8]
private def w184 : Cert := .win [4] [11, 5, 9, 2] [6] [0, 7, 8, 10, 3]
private def w185 : Cert := .win [4] [11, 5, 0, 7, 8] [6, 13, 1] [2, 10, 9]
private def w186 : Cert := .win [4, 11] [5, 0, 7, 8, 12] [6, 13, 1] [2, 10, 9]
private def w187 : Cert := .win [] [4, 11, 5, 9, 2, 3] [6] [0, 7, 8, 13]
private def w188 : Cert := .win [] [4, 12, 5, 9, 3] [] [6, 0, 7, 1, 2, 10, 11]
private def w189 : Cert := .win [] [4, 11, 5, 9, 3] [] [6, 0, 7, 1, 2, 10, 12]
private def w190 : Cert := .win [] [4, 11, 5, 9, 3] [6] [0, 7, 1, 2, 10, 13]
private def w191 : Cert := .win [] [4, 11, 5, 9] [6] [0, 7, 1, 2, 3]
private def w192 : Cert := .win [4, 11] [5, 9] [6] [0, 7, 1, 2, 3]
private def w193 : Cert := .win [] [4, 11, 5, 9, 10] [6] [0, 7, 1, 2, 3]
private def w194 : Cert := .win [4] [11, 5, 9] [6] [0, 7, 1, 2, 3]
private def w195 : Cert := .win [] [4, 11, 5, 10] [6] [0, 7, 1, 2, 3]
private def w196 : Cert := .win [4] [11, 5] [6] [0, 7, 1, 2, 3]
private def w197 : Cert := .win [4, 11] [5, 12] [6] [0, 7, 1, 2, 3]
private def w198 : Cert := .win [] [4, 11, 5, 13, 2, 3] [6] [0, 7, 1, 9]
private def w199 : Cert := .win [] [4, 11, 5, 13, 3] [6] [0, 7, 1, 9]
private def w200 : Cert := .win [] [4, 11, 5, 13] [6] [0, 7, 1, 2, 3]
private def w201 : Cert := .win [4, 11] [5, 13] [6] [0, 7, 1, 2, 3]
private def w202 : Cert := .win [4, 11, 5] [0, 7, 1, 2, 3] [] [6, 13]
private def w203 : Cert := .win [] [4, 11, 5, 13, 7, 2, 3] [6] [0, 8, 1, 9]
private def w204 : Cert := .win [] [4, 11, 5, 13, 8, 2, 3] [6] [0, 7, 1, 9]
private def w205 : Cert := .win [] [4, 11, 5, 13, 9, 2, 3] [6] [0, 7, 1]
private def w206 : Cert := .win [] [4, 11, 5, 13, 9, 2, 10] [6] [0, 7, 1, 3]
private def w207 : Cert := .win [] [4, 11, 5, 13, 1] [6] [0, 7, 2, 3]
private def w208 : Cert := .win [4, 11] [5, 13, 1] [6] [0, 7, 2, 3]
private def w209 : Cert := .win [] [4, 11, 5, 13, 1, 10] [6] [0, 7, 2, 3]
private def w210 : Cert := .win [4] [11, 5, 13, 1] [6] [0, 7, 2, 3]
private def w211 : Cert := .win [] [4, 11, 5, 13, 10] [6] [0, 7, 1, 2, 3]
private def w212 : Cert := .win [4] [11, 5, 13] [6] [0, 7, 1, 2, 3]
private def w213 : Cert := .win [4, 11, 5] [0, 7, 1, 2, 3] [] [6, 13, 12]
private def w214 : Cert := .win [] [4, 11, 5, 13, 1, 9] [6] [0, 7, 2, 3]
private def w215 : Cert := .win [4, 11] [5, 13, 1, 9] [6] [0, 7, 2, 3]
private def w216 : Cert := .win [] [4, 11, 5, 13, 1, 9, 10] [6] [0, 7, 2, 3]
private def w217 : Cert := .win [4] [11, 5, 13, 1, 9] [6] [0, 7, 2, 3]
private def w218 : Cert := .win [] [4, 11, 5, 0, 7, 2, 10] [6, 13] [1, 9, 3]
private def w219 : Cert := .win [4, 11, 5] [0, 7, 8] [6, 13, 1] [2, 3]
private def w220 : Cert := .win [] [4, 11, 12, 1, 2, 10] [6] [0, 7, 8, 3, 5]
private def w221 : Cert := .win [] [4, 11, 12, 2, 10] [6] [0, 7, 1, 9, 3, 5]
private def w222 : Cert := .win [] [4, 11, 12, 3] [6] [0, 7, 1, 2, 10]
private def w223 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [6, 13] [1, 2, 10]
private def w224 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [6, 13, 1] [2, 10]
private def w225 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [] [6, 13, 1, 2, 10]
private def w226 : Cert := .win [] [4, 11, 5, 0, 8, 3] [6, 13] [1, 2, 10, 7]
private def w227 : Cert := .win [] [4, 11, 12, 3] [6, 0, 7] [1, 2, 10, 8]
private def w228 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [6, 13, 1] [2, 10, 9]
private def w229 : Cert := .win [] [4, 12, 3] [6] [0, 7, 1, 2, 10, 11, 5]
private def w230 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [] [6, 13, 1, 2, 10, 12]
private def w231 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [6] [13, 1, 2, 10]
private def w232 : Cert := .win [] [4, 11, 12] [6, 0, 7, 1] [2, 3]
private def w233 : Cert := .win [] [4, 11, 12, 7, 1, 2, 10] [6] [0, 8, 3, 5]
private def w234 : Cert := .win [] [4, 11, 12, 8, 2, 10] [6] [0, 7, 1, 9, 3, 5]
private def w235 : Cert := .win [] [4, 11, 12, 9, 2, 10] [6] [0, 7, 8, 3, 5]
private def w236 : Cert := .win [] [4, 11, 12, 10] [6, 0, 7, 1] [2, 3]
private def w237 : Cert := .win [4] [11, 12] [6, 0, 7, 1] [2, 3]
private def w238 : Cert := .win [] [4, 11, 12, 13, 1, 2, 10] [6] [0, 7, 8, 3, 5]
private def w239 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 13, 1] [2, 3]
private def w240 : Cert := .win [4, 11] [5, 0, 7, 8] [6, 13, 1] [2, 3]
private def w241 : Cert := .win [4, 11, 12, 1] [2, 3] [] [6, 0, 7, 8]
private def w242 : Cert := .win [4, 11, 12] [2, 3] [] [6, 0, 7, 8]
private def w243 : Cert := .win [] [4, 11, 12, 3] [] [6, 0, 7, 8]
private def w244 : Cert := .win [4, 11, 12, 7, 1] [2, 3] [] [6, 0, 8]
private def w245 : Cert := .win [4, 11, 12, 9] [2, 3] [] [6, 0, 7, 8]
private def w246 : Cert := .win [4, 11, 12, 13, 1] [2, 3] [] [6, 0, 7, 8]
private def w247 : Cert := .win [4, 11, 5, 0] [7, 8] [6, 13, 1] [2, 3]
private def w248 : Cert := .win [4, 11, 5] [0, 7, 8, 9] [6, 13, 1] [2, 3]
private def w249 : Cert := .win [4, 11, 5, 0, 7] [2, 3] [6, 13] [1, 9]
private def w250 : Cert := .win [] [4, 11, 5, 0, 7, 8, 9] [6, 13, 1] [2, 3]
private def w251 : Cert := .win [4, 11] [5, 0, 7, 8, 9] [6, 13, 1] [2, 3]
private def w252 : Cert := .win [4, 11, 5, 0, 7] [2, 3] [] [6, 13, 1, 9]
private def w253 : Cert := .win [4, 11, 5, 0] [7, 8, 9] [6, 13, 1] [2, 3]
private def w254 : Cert := .win [4, 11, 5, 0, 7] [2, 3] [6, 13] [1, 9, 8]
private def w255 : Cert := .win [] [4, 11, 5, 0, 7, 8, 9, 10] [6, 13, 1] [2, 3]
private def w256 : Cert := .win [4] [11, 5, 0, 7, 8, 9] [6, 13, 1] [2, 3]
private def w257 : Cert := .win [4, 11, 5, 0, 7] [2, 3] [] [6, 13, 1, 9, 12]
private def w258 : Cert := .win [4, 11, 5, 0, 7] [2, 3] [6] [13, 1, 9]
private def w259 : Cert := .win [] [4, 11, 5, 0, 7, 8, 10] [6, 13, 1] [2, 3]
private def w260 : Cert := .win [4] [11, 5, 0, 7, 8] [6, 13, 1] [2, 3]
private def w261 : Cert := .win [4, 11] [5, 0, 7, 8, 12] [6, 13, 1] [2, 3]
private def w262 : Cert := .win [4, 11, 12, 1] [2, 3] [6] [0, 7, 8, 13]
private def w263 : Cert := .win [4, 11, 12] [2, 3] [6] [0, 7, 8, 13]
private def w264 : Cert := .win [] [4, 11, 12, 3] [6] [0, 7, 8, 13]
private def w265 : Cert := .win [4, 11, 12, 7, 1] [2, 3] [6] [0, 8, 13]
private def w266 : Cert := .win [4, 11, 12, 9] [2, 3] [6] [0, 7, 8, 13]
private def w267 : Cert := .win [4, 11, 5] [0, 7, 8, 13] [6, 1] [2, 3]
private def w268 : Cert := .win [4, 11, 5] [0, 7, 8, 13] [6] [2, 3]
private def w269 : Cert := .win [4, 11, 5] [0, 7, 8, 13] [6] [3, 2]
private def w270 : Cert := .win [4, 11, 5, 1] [2, 3] [6] [0, 7, 8, 13]
private def w271 : Cert := .win [4, 11, 5] [2, 3] [6] [0, 7, 8, 13]
private def w272 : Cert := .win [] [4, 11, 5, 3] [6] [0, 7, 8, 13]
private def w273 : Cert := .win [] [4, 11, 5] [6, 0, 7, 1] [2, 3]
private def w274 : Cert := .win [4, 11, 5, 7, 1] [2, 3] [6] [0, 8, 13]
private def w275 : Cert := .win [4, 11, 5, 8] [2, 3] [6] [0, 7, 1, 9]
private def w276 : Cert := .win [] [4, 11, 5, 8, 1, 9] [6, 0, 7] [2, 3]
private def w277 : Cert := .win [4, 11] [5, 8, 1, 9] [6, 0, 7] [2, 3]
private def w278 : Cert := .win [4, 11, 5, 0, 8] [2, 3] [6, 13] [1, 9, 7]
private def w279 : Cert := .win [] [4, 11, 5, 8, 1, 9, 10] [6, 0, 7] [2, 3]
private def w280 : Cert := .win [4] [11, 5, 8, 1, 9] [6, 0, 7] [2, 3]
private def w281 : Cert := .win [4, 11, 5, 9] [2, 3] [6] [0, 7, 8, 13]
private def w282 : Cert := .win [] [4, 11, 5, 10] [6, 0, 7, 1] [2, 3]
private def w283 : Cert := .win [4] [11, 5] [6, 0, 7, 1] [2, 3]
private def w284 : Cert := .win [4, 11] [5, 12] [6, 0, 7, 1] [2, 3]
private def w285 : Cert := .win [4, 11, 5] [0, 7, 1, 9] [6, 13] [2, 3]
private def w286 : Cert := .win [4, 11, 5] [0, 7, 1, 9] [6, 13] [3, 2]
private def w287 : Cert := .win [] [4, 11, 5, 13] [6, 0, 7, 1] [2, 3]
private def w288 : Cert := .win [4, 11] [5, 13] [6, 0, 7, 1] [2, 3]
private def w289 : Cert := .win [4, 11, 5, 0, 7, 1] [2, 3] [] [6, 13]
private def w290 : Cert := .win [4, 11, 5] [0, 8, 1, 9] [6, 13, 7] [2, 3]
private def w291 : Cert := .win [4, 11, 5, 0, 7, 1] [2, 3] [6] [13, 8]
private def w292 : Cert := .win [4, 11, 5] [0, 7, 1] [6, 13, 9] [2, 3]
private def w293 : Cert := .win [] [4, 11, 12, 13, 9, 2, 10] [6] [0, 7, 1, 3, 5]
private def w294 : Cert := .win [] [4, 11, 5, 0, 7, 1] [6, 13, 9] [2, 3]
private def w295 : Cert := .win [4, 11] [5, 0, 7, 1] [6, 13, 9] [2, 3]
private def w296 : Cert := .win [4, 11, 5, 0, 7] [2, 3] [] [6, 13, 1]
private def w297 : Cert := .win [4, 11, 5, 0] [7, 1] [6, 13, 9] [2, 3]
private def w298 : Cert := .win [4, 11, 5, 0, 7] [1, 8] [6, 13, 9] [2, 3]
private def w299 : Cert := .win [] [4, 11, 5, 0, 7, 1, 10] [6, 13, 9] [2, 3]
private def w300 : Cert := .win [4] [11, 5, 0, 7, 1] [6, 13, 9] [2, 3]
private def w301 : Cert := .win [4, 11] [5, 0, 7, 1, 12] [6, 13, 9] [2, 3]
private def w302 : Cert := .win [4, 11, 5, 0, 7] [2, 3] [6] [13, 1]
private def w303 : Cert := .win [4, 11, 5] [0, 7, 1, 9] [6, 13, 10] [3, 2]
private def w304 : Cert := .win [4] [11, 5, 13] [6, 0, 7, 1] [2, 3]
private def w305 : Cert := .win [4, 11, 5, 0, 7, 1] [2, 3] [] [6, 13, 12]
private def w306 : Cert := .win [] [4, 11, 5, 13, 1, 9] [6, 0, 7] [2, 3]
private def w307 : Cert := .win [4, 11] [5, 13, 1, 9] [6, 0, 7] [2, 3]
private def w308 : Cert := .win [] [4, 11, 5, 13, 1, 9, 10] [6, 0, 7] [2, 3]
private def w309 : Cert := .win [4] [11, 5, 13, 1, 9] [6, 0, 7] [2, 3]
private def w310 : Cert := .win [4, 11, 12, 13, 0, 7, 1] [2, 3] [] [6, 5]
private def w311 : Cert := .win [4, 11, 5] [0, 8, 13] [6, 7, 1] [2, 3]
private def w312 : Cert := .win [] [4, 11, 12, 13, 0, 7, 2, 10] [] [6, 8, 1, 9, 3, 5]
private def w313 : Cert := .win [4, 11, 5] [0, 7, 8, 13] [6, 9] [2, 3]
private def w314 : Cert := .win [4, 11, 5] [0, 7, 8, 13] [6, 10] [3, 2]
private def w315 : Cert := .win [4, 12, 5, 0, 7, 1] [2, 3] [] [6, 11]
private def w316 : Cert := .win [4, 11, 5, 0, 7, 1] [2, 3] [] [6, 12]
private def w317 : Cert := .win [] [4, 11, 5, 0, 7, 2, 10] [] [6, 13, 1, 9, 3]
private def w318 : Cert := .win [] [4, 11, 5, 0, 8, 2, 10] [6, 13] [1, 9, 3, 7]
private def w319 : Cert := .win [] [4, 11, 5, 0, 7, 2, 10] [6, 13] [1, 9, 3, 8]
private def w320 : Cert := .win [] [4, 11, 5, 0, 7, 2, 10] [6, 13, 1] [9, 3]
private def w321 : Cert := .win [4, 11, 5] [0, 7, 2] [6, 13, 1, 9] [3, 10]
private def w322 : Cert := .win [4, 11, 5] [0, 7, 8] [6, 13] [1, 2]
private def w323 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [6, 13] [1, 2]
private def w324 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 13] [1, 2]
private def w325 : Cert := .win [4, 11] [5, 0, 7, 8] [6, 13] [1, 2]
private def w326 : Cert := .win [4, 11, 12] [1, 2] [] [6, 0, 7, 8]
private def w327 : Cert := .win [4, 11, 12] [2, 1] [] [6, 0, 7, 8]
private def w328 : Cert := .win [] [4, 11, 12, 3] [6, 0, 7] [1, 2]
private def w329 : Cert := .win [] [4, 11, 12] [6, 0, 7] [1, 2]
private def w330 : Cert := .win [4, 11, 12, 7] [1, 2] [] [6, 0, 8]
private def w331 : Cert := .win [4, 11, 12, 9] [2, 1] [] [6, 0, 7, 8]
private def w332 : Cert := .win [] [4, 11, 12, 10] [6, 0, 7] [1, 2]
private def w333 : Cert := .win [4] [11, 12] [6, 0, 7] [1, 2]
private def w334 : Cert := .win [4, 11, 12, 13] [1, 2] [] [6, 0, 7, 8]
private def w335 : Cert := .win [4, 11, 5, 0] [7, 8] [6, 13] [1, 2]
private def w336 : Cert := .win [] [4, 11, 5, 0, 7, 8, 9, 3] [6, 13] [1, 2]
private def w337 : Cert := .win [4] [11, 5, 0, 7, 8] [6, 13] [1, 2]
private def w338 : Cert := .win [4, 11] [5, 0, 7, 8, 12] [6, 13] [1, 2]
private def w339 : Cert := .win [4, 11, 12] [1, 2] [6] [0, 7, 8, 13]
private def w340 : Cert := .win [4, 11, 12] [2, 1] [6] [0, 7, 8, 13]
private def w341 : Cert := .win [4, 11, 12, 7] [1, 2] [6] [0, 8, 13]
private def w342 : Cert := .win [4, 11, 12, 9] [2, 1] [6] [0, 7, 8, 13]
private def w343 : Cert := .win [4, 11, 5] [0, 7, 8, 13] [6] [1, 2]
private def w344 : Cert := .win [4, 11, 5] [0, 7, 8, 13] [6] [2, 1]
private def w345 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [6] [3, 10]
private def w346 : Cert := .win [] [4, 11, 12, 13, 2, 10] [6] [0, 7, 1, 9, 3, 5]
private def w347 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [6, 13] [3, 10]
private def w348 : Cert := .win [] [4, 11, 12, 13] [6, 0, 7] [1, 2]
private def w349 : Cert := .win [4, 11, 5] [1, 2] [6] [0, 7, 8, 13]
private def w350 : Cert := .win [4, 11, 5] [2, 1] [6] [0, 7, 8, 13]
private def w351 : Cert := .win [] [4, 11, 5, 3] [6, 0, 7] [1, 2]
private def w352 : Cert := .win [] [4, 11, 5] [6, 0, 7] [1, 2]
private def w353 : Cert := .win [4, 11, 5, 7] [1, 2] [6] [0, 8, 13]
private def w354 : Cert := .win [4, 11] [5, 8, 13] [6, 0, 7] [1, 2]
private def w355 : Cert := .win [4, 11, 5, 9] [2, 1] [6] [0, 7, 8, 13]
private def w356 : Cert := .win [] [4, 11, 5, 10] [6, 0, 7] [1, 2]
private def w357 : Cert := .win [4] [11, 5] [6, 0, 7] [1, 2]
private def w358 : Cert := .win [4, 11] [5, 12] [6, 0, 7] [1, 2]
private def w359 : Cert := .win [4, 11] [5, 13] [6, 0, 7] [1, 2]
private def w360 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [] [6, 13]
private def w361 : Cert := .win [] [4, 11, 12, 13, 7, 2, 10] [6] [0, 8, 1, 9, 3, 5]
private def w362 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [6] [13, 8]
private def w363 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [6, 13, 9] [3, 10]
private def w364 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [6, 13] [10, 3]
private def w365 : Cert := .win [4] [11, 12, 13] [6, 0, 7] [1, 2]
private def w366 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [] [6, 13, 12]
private def w367 : Cert := .win [4, 11, 12, 13, 0, 7] [1, 2] [] [6, 5]
private def w368 : Cert := .win [4, 11, 5] [0, 8, 13] [6, 7] [1, 2]
private def w369 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [6, 9] [3, 10]
private def w370 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [6] [10, 3]
private def w371 : Cert := .win [4, 12, 5, 0, 7] [1, 2] [] [6, 11]
private def w372 : Cert := .win [4, 11, 5, 0, 7] [1, 2] [] [6, 12]
private def w373 : Cert := .win [] [4, 11, 5, 0, 7, 2] [6, 13, 1, 9] [3, 10]
private def w374 : Cert := .win [4, 11] [5, 0, 7, 2] [6, 13, 1, 9] [3, 10]
private def w375 : Cert := .win [] [4, 11, 12, 1, 9, 3] [] [6, 0, 7, 2]
private def w376 : Cert := .win [] [4, 11, 12, 3] [] [6, 0, 7, 1, 2]
private def w377 : Cert := .win [] [4, 11, 12] [6] [0, 7, 1, 2, 3, 5]
private def w378 : Cert := .win [] [4, 11, 12, 7, 1, 9, 3] [] [6, 0, 8, 2]
private def w379 : Cert := .win [] [4, 11, 12, 8, 1, 9, 3] [] [6, 0, 7, 2]
private def w380 : Cert := .win [] [4, 11, 12, 9, 3] [] [6, 0, 7, 1, 2]
private def w381 : Cert := .win [] [4, 11, 12, 10] [6] [0, 7, 1, 2, 3, 5]
private def w382 : Cert := .win [4] [11, 12] [6] [0, 7, 1, 2, 3, 5]
private def w383 : Cert := .win [] [4, 11, 12, 13, 1, 9, 3] [] [6, 0, 7, 2]
private def w384 : Cert := .win [4, 11, 5, 0] [7, 2] [6, 13, 1, 9] [3, 10]
private def w385 : Cert := .win [4, 11, 5, 0, 7] [2, 8] [6, 13, 1, 9] [3, 10]
private def w386 : Cert := .win [4, 11, 5] [0, 7, 8] [6, 13, 1, 2] [3, 10]
private def w387 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [6, 13, 1] [2, 9]
private def w388 : Cert := .win [] [4, 11, 5, 0, 7, 8] [6, 13, 1, 2] [3, 10]
private def w389 : Cert := .win [4, 11] [5, 0, 7, 8] [6, 13, 1, 2] [3, 10]
private def w390 : Cert := .win [4, 11, 5, 0] [7, 8] [6, 13, 1, 2] [3, 10]
private def w391 : Cert := .win [] [4, 11, 12, 1, 2, 10] [6] [0, 7, 8, 9, 3, 5]
private def w392 : Cert := .win [] [4, 11, 12, 7, 1, 2, 10] [6] [0, 8, 9, 3, 5]
private def w393 : Cert := .win [4, 11, 12] [9, 2] [6] [0, 7, 1]
private def w394 : Cert := .win [] [4, 11, 12, 13, 1, 2, 10] [6] [0, 7, 8, 9, 3, 5]
private def w395 : Cert := .win [4] [11, 5, 0, 7, 8] [6, 13, 1, 2] [3, 10]
private def w396 : Cert := .win [4, 11] [5, 0, 7, 8, 12] [6, 13, 1, 2] [3, 10]
private def w397 : Cert := .win [] [4, 11, 5, 2, 3] [6] [0, 7, 1]
private def w398 : Cert := .win [] [4, 11, 5, 3] [6] [0, 7, 1]
private def w399 : Cert := .win [] [4, 11, 5] [6] [0, 7, 1]
private def w400 : Cert := .win [] [4, 11, 5, 7, 2, 3] [6] [0, 8, 1]
private def w401 : Cert := .win [] [4, 11, 5, 8, 2, 3] [6] [0, 7, 1]
private def w402 : Cert := .win [4, 11, 5] [9, 2] [6] [0, 7, 1]
private def w403 : Cert := .win [] [4, 11, 5, 10] [6] [0, 7, 1]
private def w404 : Cert := .win [4] [11, 5] [6] [0, 7, 1]
private def w405 : Cert := .win [4, 11] [5, 12] [6] [0, 7, 1]
private def w406 : Cert := .win [4, 11, 5] [0, 7, 1] [6, 13, 2] [3, 10]
private def w407 : Cert := .win [4, 11, 5] [0, 7, 1] [6, 13] [3, 10]
private def w408 : Cert := .win [] [4, 11, 5, 13] [6] [0, 7, 1]
private def w409 : Cert := .win [4, 11] [5, 13] [6] [0, 7, 1]
private def w410 : Cert := .win [4, 11, 5] [0, 8, 1] [6, 13, 7, 2] [3, 10]
private def w411 : Cert := .win [4, 11, 5] [0, 7, 1] [6, 13, 8, 2] [3, 10]
private def w412 : Cert := .win [4, 11, 5] [0, 7, 1] [6, 13, 9, 2] [3, 10]
private def w413 : Cert := .win [4, 11, 5] [0, 7, 1] [6, 13] [10, 3]
private def w414 : Cert := .win [4] [11, 5, 13] [6] [0, 7, 1]
private def w415 : Cert := .win [4, 11, 5, 0, 7] [2, 9] [6, 13, 1] [3, 10]
private def w416 : Cert := .win [] [4, 11, 12, 1] [6] [0, 7, 2, 3, 5]
private def w417 : Cert := .win [] [4, 11, 12, 3] [6, 0, 7, 1] [2, 9]
private def w418 : Cert := .win [] [4, 11, 12, 7, 1] [6] [0, 8, 2, 3, 5]
private def w419 : Cert := .win [] [4, 11, 12, 8, 1] [6] [0, 7, 2, 3, 5]
private def w420 : Cert := .win [4, 11, 12] [9, 2] [] [6, 0, 7, 8]
private def w421 : Cert := .win [4, 11, 5] [0, 7, 8, 9] [6, 13, 1, 2] [3, 10]
private def w422 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [6, 13] [1, 9]
private def w423 : Cert := .win [] [4, 11, 5, 0, 7, 8, 9] [6, 13, 1, 2] [3, 10]
private def w424 : Cert := .win [4, 11] [5, 0, 7, 8, 9] [6, 13, 1, 2] [3, 10]
private def w425 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [] [6, 13, 1, 9]
private def w426 : Cert := .win [4, 11, 5, 0] [7, 8, 9] [6, 13, 1, 2] [3, 10]
private def w427 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [6, 13] [1, 9, 8]
private def w428 : Cert := .win [] [4, 11, 12, 9, 10] [6] [0, 7, 1, 2, 3, 5]
private def w429 : Cert := .win [4] [11, 5, 0, 7, 8, 9] [6, 13, 1, 2] [3, 10]
private def w430 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [] [6, 13, 1, 9, 12]
private def w431 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [6] [13, 1, 9]
private def w432 : Cert := .win [4, 11, 12] [9, 2] [6] [0, 7, 8, 13]
private def w433 : Cert := .win [] [4, 11, 12, 13, 1] [6] [0, 7, 2, 3, 5]
private def w434 : Cert := .win [4, 11] [5, 1] [6, 0, 7, 2] [3, 10]
private def w435 : Cert := .win [] [4, 11, 5, 2, 3] [] [6, 0, 7, 8]
private def w436 : Cert := .win [] [4, 11, 12, 0, 7, 2, 3] [] [6, 13, 1, 5]
private def w437 : Cert := .win [] [4, 11, 12, 2, 3] [6] [0, 7, 1, 5]
private def w438 : Cert := .win [] [4, 11, 12, 8, 2, 3] [6] [0, 7, 1, 5]
private def w439 : Cert := .win [4, 11, 12] [9, 2] [6] [0, 7, 1, 5]
private def w440 : Cert := .win [] [4, 11, 5, 2, 3] [6] [0, 7, 8, 13]
private def w441 : Cert := .win [] [4, 11, 5, 3] [6, 0, 7, 1] [2, 9]
private def w442 : Cert := .win [] [4, 11, 5] [6, 0, 7, 1, 2] [3, 10]
private def w443 : Cert := .win [4, 11] [5, 7, 1] [6, 0, 8, 2] [3, 10]
private def w444 : Cert := .win [4, 11] [5, 8, 1] [6, 0, 7, 2] [3, 10]
private def w445 : Cert := .win [4, 11, 5] [9, 2] [] [6, 0, 7, 8]
private def w446 : Cert := .win [4, 11, 5] [9, 2] [6] [0, 7, 8, 13]
private def w447 : Cert := .win [] [4, 11, 5, 10] [6, 0, 7, 1] [2, 9]
private def w448 : Cert := .win [4] [11, 5] [6, 0, 7, 1, 2] [3, 10]
private def w449 : Cert := .win [4, 11] [5, 12] [6, 0, 7, 1, 2] [3, 10]
private def w450 : Cert := .win [4, 11] [5, 13, 1] [6, 0, 7, 2] [3, 10]
private def w451 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [] [6, 13, 1]
private def w452 : Cert := .win [] [4, 11, 5, 0, 8, 2, 3] [6, 13] [1, 7]
private def w453 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [6, 13] [1, 8]
private def w454 : Cert := .win [4, 11, 5, 0, 7] [2, 9] [6, 13, 1] [10, 3]
private def w455 : Cert := .win [] [4, 12, 5, 0, 7, 2, 3] [] [6, 13, 1, 11]
private def w456 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [] [6, 13, 1, 12]
private def w457 : Cert := .win [] [4, 11, 5, 0, 7, 2, 3] [6] [13, 1]
private def w458 : Cert := .win [4] [11, 5, 0, 7, 2] [6, 13, 1, 9] [3, 10]
private def w459 : Cert := .win [4, 11] [5, 0, 7, 2, 12] [6, 13, 1, 9] [3, 10]
private def w460 : Cert := .win [] [4, 11, 12, 1, 9, 3] [6] [0, 7, 2, 13]
private def w461 : Cert := .win [] [4, 11, 12, 3] [6] [0, 7, 1, 2, 13]
private def w462 : Cert := .win [] [4, 11, 12, 7, 1, 9, 3] [6] [0, 8, 2, 13]
private def w463 : Cert := .win [] [4, 11, 12, 8, 1, 9, 3] [6] [0, 7, 2, 13]
private def w464 : Cert := .win [] [4, 11, 12, 9, 3] [6] [0, 7, 1, 2, 13]
private def w465 : Cert := .win [] [4, 11, 5, 0, 7, 8, 3] [6] [13, 1, 2]
private def w466 : Cert := .win [4, 11, 12] [13, 1, 2] [] [6, 0, 7, 8]
private def w467 : Cert := .win [] [4, 11, 5, 0, 7, 8, 9, 3] [6] [13, 1, 2]
private def w468 : Cert := .win [] [4, 11, 5, 3] [6] [0, 7, 1, 2, 13]
private def w469 : Cert := .win [] [4, 11, 5, 7, 1, 2, 3] [6] [0, 8, 13]
private def w470 : Cert := .win [] [4, 11, 5, 8, 1, 9, 3] [6] [0, 7, 2, 13]
private def w471 : Cert := .win [] [4, 11, 5, 10] [6] [0, 7, 1, 2, 13]
private def w472 : Cert := .win [4, 11, 5] [0, 7, 2, 13] [6, 1, 9] [3, 10]
private def w473 : Cert := .win [4, 11, 5] [0, 7, 8, 13] [6, 2] [3, 10]
private def w474 : Cert := .win [4, 11, 5] [0, 7, 1, 2, 13] [6] [3, 10]
private def w475 : Cert := .win [4, 11, 5] [0, 7, 1, 9] [6, 13, 2] [3, 10]
private def w476 : Cert := .win [4, 11, 5] [0, 7, 1, 9] [6, 13] [3, 10]
private def w477 : Cert := .win [] [4, 11, 5, 13] [6, 0, 7, 1, 2] [3, 10]
private def w478 : Cert := .win [4, 11] [5, 13] [6, 0, 7, 1, 2] [3, 10]
private def w479 : Cert := .win [] [4, 11, 5, 0, 7, 1, 2, 3] [] [6, 13]
private def w480 : Cert := .win [4, 11, 5] [0, 8, 1, 9] [6, 13, 7, 2] [3, 10]
private def w481 : Cert := .win [] [4, 11, 5, 0, 7, 1, 2, 3] [6] [13, 8]
private def w482 : Cert := .win [] [4, 11, 5, 0, 7, 1, 3] [6] [13, 9, 2]
private def w483 : Cert := .win [] [4, 11, 5, 0, 7, 1] [6, 13, 9, 2] [3, 10]
private def w484 : Cert := .win [4, 11] [5, 0, 7, 1] [6, 13, 9, 2] [3, 10]
private def w485 : Cert := .win [4, 11, 5, 0] [7, 1] [6, 13, 9, 2] [3, 10]
private def w486 : Cert := .win [4, 11, 5, 0, 7] [1, 8] [6, 13, 9, 2] [3, 10]
private def w487 : Cert := .win [] [4, 11, 5, 0, 7, 1, 10] [6] [13, 9, 2]
private def w488 : Cert := .win [4] [11, 5, 0, 7, 1] [6, 13, 9, 2] [3, 10]
private def w489 : Cert := .win [4, 11] [5, 0, 7, 1, 12] [6, 13, 9, 2] [3, 10]
private def w490 : Cert := .win [4, 11, 5] [0, 7, 1, 9] [6, 13] [10, 3]
private def w491 : Cert := .win [4] [11, 5, 13] [6, 0, 7, 1, 2] [3, 10]
private def w492 : Cert := .win [] [4, 11, 5, 0, 7, 1, 2, 3] [] [6, 13, 12]
private def w493 : Cert := .win [] [4, 11, 5, 13, 1, 9] [6, 0, 7, 2] [3, 10]
private def w494 : Cert := .win [4, 11] [5, 13, 1, 9] [6, 0, 7, 2] [3, 10]
private def w495 : Cert := .win [] [4, 11, 5, 0, 8, 2, 3] [6, 13] [1, 9, 7]
private def w496 : Cert := .win [] [4, 11, 12, 13, 1, 9, 10] [6] [0, 7, 2, 3, 5]
private def w497 : Cert := .win [4] [11, 5, 13, 1, 9] [6, 0, 7, 2] [3, 10]
private def w498 : Cert := .win [4, 11, 12] [13, 0, 7, 1, 2] [] [6, 5]
private def w499 : Cert := .win [4, 11, 5] [0, 8, 2, 13] [6, 7, 1, 9] [3, 10]
private def w500 : Cert := .win [4, 11, 5] [0, 7, 2, 13] [6, 8, 1, 9] [3, 10]
private def w501 : Cert := .win [4, 11, 5] [0, 7, 1, 2, 13] [6, 9] [3, 10]
private def w502 : Cert := .win [4, 11, 5] [0, 7, 1, 2, 13] [6] [10, 3]
private def w503 : Cert := .win [] [4, 12, 5, 0, 7, 1, 2, 3] [] [6, 11]
private def w504 : Cert := .win [] [4, 11, 5, 0, 7, 1, 2, 3] [] [6, 12]
private def w505 : Cert := .win [] [4, 12, 5, 0, 7, 2, 10] [] [6, 13, 1, 9, 3, 11]
private def w506 : Cert := .win [] [4, 11, 5, 0, 7, 2, 10] [] [6, 13, 1, 9, 3, 12]
private def w507 : Cert := .win [] [4, 11, 5, 0, 7, 2, 10] [6] [13, 1, 9, 3]
private def b13 : Cert := .branch 10 [(0, w5), (1, w6), (2, w7), (5, w8), (6, w9), (7, w10), (8, w11), (9, w12), (11, w13), (12, w14), (13, w15)]
private def b29 : Cert := .branch 2 [(0, w20), (1, w21), (4, w22), (5, w23), (6, w24), (7, w25), (8, w26), (9, w27), (11, w28), (12, w29), (13, w30)]
private def b10 : Cert := .branch 8 [(0, w3), (3, w4), (4, b13), (5, w16), (6, w17), (7, w18), (9, w19), (10, b29), (11, w31), (12, w32), (13, w33)]
private def b49 : Cert := .branch 10 [(0, w5), (1, w36), (2, w37), (5, w8), (6, w38), (7, w39), (8, w11), (9, w40), (11, w13), (12, w41), (13, w42)]
private def b65 : Cert := .branch 2 [(0, w20), (1, w43), (4, w22), (5, w23), (6, w44), (7, w45), (8, w26), (9, w46), (11, w28), (12, w47), (13, w48)]
private def b46 : Cert := .branch 8 [(0, w3), (3, w4), (4, b49), (5, w16), (6, w17), (7, w18), (9, w19), (10, b65), (11, w31), (12, w32), (13, w33)]
private def b9 : Cert := .branch 6 [(1, b10), (2, w34), (3, w35), (4, b46), (5, w49), (7, w50), (8, w51), (9, w52), (10, w53), (11, w54), (12, w55)]
private def b6 : Cert := .branch 13 [(2, w1), (3, w2), (4, b9), (5, w56), (6, w57), (7, w58), (8, w59), (9, w60), (10, w61), (11, w62), (12, w63)]
private def b114 : Cert := .branch 10 [(0, w5), (1, w36), (2, w37), (5, w78), (6, w38), (7, w39), (8, w11), (9, w40), (11, w79), (12, w80), (13, w42)]
private def b130 : Cert := .branch 2 [(0, w20), (1, w43), (4, w22), (5, w23), (6, w44), (7, w45), (8, w26), (9, w46), (11, w28), (12, w82), (13, w48)]
private def b111 : Cert := .branch 8 [(0, w3), (3, w4), (4, b114), (5, w81), (6, w17), (7, w18), (9, w19), (10, b130), (11, w83), (12, w32), (13, w33)]
private def b107 : Cert := .branch 13 [(2, w75), (3, w76), (4, w77), (5, b111), (6, w57), (7, w84), (8, w85), (9, w86), (10, w87), (11, w88), (12, w63)]
private def b103 : Cert := .branch 6 [(1, w72), (2, w73), (3, w74), (4, b107), (5, w89), (7, w90), (8, w91), (9, w92), (10, w93), (11, w94), (12, w55)]
private def b4 : Cert := .branch 12 [(0, w0), (1, b6), (2, w64), (3, w65), (4, w66), (7, w67), (8, w68), (9, w69), (10, w70), (11, w71), (13, b103)]
private def b169 : Cert := .branch 2 [(0, w101), (1, w43), (4, w22), (5, w23), (6, w44), (7, w45), (8, w102), (9, w46), (11, w28), (12, w82), (13, w48)]
private def b161 : Cert := .branch 8 [(0, w96), (3, w97), (4, w36), (5, w98), (6, w17), (7, w99), (9, w100), (10, b169), (11, w103), (12, w104), (13, w33)]
private def b185 : Cert := .branch 12 [(0, w106), (1, w107), (2, w108), (3, w109), (4, w110), (7, w111), (8, w112), (9, w113), (10, w114), (11, w115), (13, w116)]
private def b159 : Cert := .branch 10 [(0, w95), (1, b161), (2, w105), (5, b185), (6, w117), (7, w118), (8, w119), (9, w120), (11, w121), (12, w122), (13, w123)]
private def b3 : Cert := .branch 1 [(0, b4), (3, b159), (4, w124), (5, w125), (6, w126), (7, w127), (8, w128), (10, w129), (11, w130), (12, w131), (13, w132)]
private def b2 : Cert := .branch 9 [(0, b3), (1, w133), (4, w134), (5, w135), (6, w136), (7, w137), (8, w138), (10, w139), (11, w140), (12, w141), (13, w142)]
private def b228 : Cert := .branch 12 [(0, w147), (1, w8), (2, w148), (3, w109), (4, w110), (7, w149), (8, w150), (9, w151), (10, w114), (11, w115), (13, w78)]
private def b224 : Cert := .branch 10 [(0, w144), (1, w145), (2, w146), (5, b228), (6, w152), (7, w153), (8, w154), (9, w155), (11, w156), (12, w157), (13, w158)]
private def b255 : Cert := .branch 12 [(0, w165), (1, w8), (2, w108), (3, w109), (4, w110), (7, w149), (8, w150), (9, w151), (10, w114), (11, w115), (13, w78)]
private def b277 : Cert := .branch 12 [(0, w165), (1, w174), (2, w108), (3, w175), (4, w110), (7, w176), (8, w177), (9, w178), (10, w114), (11, w115), (13, w179)]
private def b289 : Cert := .branch 2 [(0, w180), (1, w43), (4, w181), (5, w182), (6, w44), (7, w45), (8, w183), (9, w46), (11, w184), (12, w82), (13, w48)]
private def b270 : Cert := .branch 8 [(0, w169), (3, w170), (4, w40), (5, w171), (6, w172), (7, w173), (9, b277), (10, b289), (11, w185), (12, w186), (13, w187)]
private def b251 : Cert := .branch 10 [(0, w162), (1, w163), (2, w164), (5, b255), (6, w166), (7, w167), (8, w168), (9, b270), (11, w188), (12, w189), (13, w190)]
private def b250 : Cert := .branch 9 [(0, b251), (1, w133), (4, w191), (5, w192), (6, w136), (7, w137), (8, w138), (10, w193), (11, w194), (12, w141), (13, w142)]
private def b329 : Cert := .branch 1 [(0, w205), (3, w206), (4, w207), (5, w208), (6, w126), (7, w127), (8, w128), (10, w209), (11, w210), (12, w131), (13, w132)]
private def b321 : Cert := .branch 13 [(2, w198), (3, w199), (4, w200), (5, w201), (6, w202), (7, w203), (8, w204), (9, b329), (10, w211), (11, w212), (12, w213)]
private def b320 : Cert := .branch 9 [(0, b321), (1, w133), (4, w214), (5, w215), (6, w136), (7, w137), (8, w138), (10, w216), (11, w217), (12, w141), (13, w142)]
private def b1 : Cert := .branch 5 [(1, b2), (2, w143), (3, b224), (4, w159), (7, w160), (8, w161), (9, b250), (10, w195), (11, w196), (12, w197), (13, b320)]
private def b361 : Cert := .branch 10 [(0, w222), (1, w223), (2, w224), (5, w109), (6, w225), (7, w226), (8, w227), (9, w228), (11, w229), (12, w230), (13, w231)]
private def b357 : Cert := .branch 12 [(0, w165), (1, w220), (2, w221), (3, b361), (4, w232), (7, w233), (8, w234), (9, w235), (10, w236), (11, w237), (13, w238)]
private def b382 : Cert := .branch 12 [(0, w165), (1, w241), (2, w242), (3, w243), (4, w232), (7, w244), (8, w234), (9, w245), (10, w236), (11, w237), (13, w246)]
private def b395 : Cert := .branch 9 [(0, w248), (1, w249), (4, w250), (5, w251), (6, w252), (7, w253), (8, w254), (10, w255), (11, w256), (12, w257), (13, w258)]
private def b431 : Cert := .branch 9 [(0, w275), (1, w249), (4, w276), (5, w277), (6, w252), (7, w278), (8, w254), (10, w279), (11, w280), (12, w257), (13, w258)]
private def b456 : Cert := .branch 1 [(0, w292), (3, w293), (4, w294), (5, w295), (6, w296), (7, w297), (8, w298), (10, w299), (11, w300), (12, w301), (13, w302)]
private def b448 : Cert := .branch 13 [(2, w285), (3, w286), (4, w287), (5, w288), (6, w289), (7, w290), (8, w291), (9, b456), (10, w303), (11, w304), (12, w305)]
private def b447 : Cert := .branch 9 [(0, b448), (1, w249), (4, w306), (5, w307), (6, w252), (7, w278), (8, w254), (10, w308), (11, w309), (12, w257), (13, w258)]
private def b425 : Cert := .branch 5 [(1, w270), (2, w271), (3, w272), (4, w273), (7, w274), (8, b431), (9, w281), (10, w282), (11, w283), (12, w284), (13, b447)]
private def b421 : Cert := .branch 6 [(1, w267), (2, w268), (3, w269), (4, b425), (5, w310), (7, w311), (8, w312), (9, w313), (10, w314), (11, w315), (12, w316)]
private def b410 : Cert := .branch 12 [(0, w165), (1, w262), (2, w263), (3, w264), (4, w232), (7, w265), (8, w234), (9, w266), (10, w236), (11, w237), (13, b421)]
private def b355 : Cert := .branch 8 [(0, w219), (3, b357), (4, w239), (5, w240), (6, b382), (7, w247), (9, b395), (10, w259), (11, w260), (12, w261), (13, b410)]
private def b499 : Cert := .branch 12 [(0, w165), (1, w326), (2, w327), (3, w328), (4, w329), (7, w330), (8, w234), (9, w331), (10, w332), (11, w333), (13, w334)]
private def b535 : Cert := .branch 5 [(1, w349), (2, w350), (3, w351), (4, w352), (7, w353), (8, w354), (9, w355), (10, w356), (11, w357), (12, w358), (13, w359)]
private def b531 : Cert := .branch 13 [(2, w346), (3, w347), (4, w348), (5, b535), (6, w360), (7, w361), (8, w362), (9, w363), (10, w364), (11, w365), (12, w366)]
private def b527 : Cert := .branch 6 [(1, w343), (2, w344), (3, w345), (4, b531), (5, w367), (7, w368), (8, w312), (9, w369), (10, w370), (11, w371), (12, w372)]
private def b516 : Cert := .branch 12 [(0, w165), (1, w339), (2, w340), (3, w328), (4, w329), (7, w341), (8, w234), (9, w342), (10, w332), (11, w333), (13, b527)]
private def b494 : Cert := .branch 8 [(0, w322), (3, w323), (4, w324), (5, w325), (6, b499), (7, w335), (9, w336), (10, w43), (11, w337), (12, w338), (13, b516)]
private def b563 : Cert := .branch 12 [(0, w165), (1, w375), (2, w221), (3, w376), (4, w377), (7, w378), (8, w379), (9, w380), (10, w381), (11, w382), (13, w383)]
private def b586 : Cert := .branch 12 [(0, w0), (1, w391), (2, w64), (3, w65), (4, w66), (7, w392), (8, w68), (9, w393), (10, w70), (11, w71), (13, w394)]
private def b579 : Cert := .branch 8 [(0, w386), (3, w387), (4, w388), (5, w389), (6, w17), (7, w390), (9, b586), (10, w46), (11, w395), (12, w396), (13, w33)]
private def b611 : Cert := .branch 13 [(2, w406), (3, w407), (4, w408), (5, w409), (6, w57), (7, w410), (8, w411), (9, w412), (10, w413), (11, w414), (12, w63)]
private def b578 : Cert := .branch 5 [(1, b579), (2, w397), (3, w398), (4, w399), (7, w400), (8, w401), (9, w402), (10, w403), (11, w404), (12, w405), (13, b611)]
private def b639 : Cert := .branch 9 [(0, w421), (1, w422), (4, w423), (5, w424), (6, w425), (7, w426), (8, w427), (10, w428), (11, w429), (12, w430), (13, w431)]
private def b632 : Cert := .branch 8 [(0, w386), (3, w387), (4, w388), (5, w389), (6, w420), (7, w390), (9, b639), (10, w46), (11, w395), (12, w396), (13, w432)]
private def b624 : Cert := .branch 12 [(0, w165), (1, w416), (2, w221), (3, w417), (4, w377), (7, w418), (8, w419), (9, b632), (10, w381), (11, w382), (13, w433)]
private def b667 : Cert := .branch 12 [(0, w436), (1, w391), (2, w437), (3, w417), (4, w377), (7, w392), (8, w438), (9, w439), (10, w381), (11, w382), (13, w394)]
private def b660 : Cert := .branch 8 [(0, w386), (3, w387), (4, w388), (5, w389), (6, w435), (7, w390), (9, b667), (10, w46), (11, w395), (12, w396), (13, w440)]
private def b694 : Cert := .branch 12 [(0, w436), (1, w391), (2, w437), (3, w417), (4, w377), (7, w392), (8, w438), (9, w439), (10, w381), (11, w382), (13, w394)]
private def b687 : Cert := .branch 8 [(0, w386), (3, w387), (4, w388), (5, w389), (6, w445), (7, w390), (9, b694), (10, w46), (11, w395), (12, w396), (13, w446)]
private def b658 : Cert := .branch 5 [(1, w434), (2, b660), (3, w441), (4, w442), (7, w443), (8, w444), (9, b687), (10, w447), (11, w448), (12, w449), (13, w450)]
private def b577 : Cert := .branch 1 [(0, b578), (3, w415), (4, b624), (5, b658), (6, w451), (7, w452), (8, w453), (10, w454), (11, w455), (12, w456), (13, w457)]
private def b769 : Cert := .branch 1 [(0, w412), (3, w482), (4, w483), (5, w484), (6, w451), (7, w485), (8, w486), (10, w487), (11, w488), (12, w489), (13, w457)]
private def b761 : Cert := .branch 13 [(2, w475), (3, w476), (4, w477), (5, w478), (6, w479), (7, w480), (8, w481), (9, b769), (10, w490), (11, w491), (12, w492)]
private def b760 : Cert := .branch 9 [(0, b761), (1, w422), (4, w493), (5, w494), (6, w425), (7, w495), (8, w427), (10, w496), (11, w497), (12, w430), (13, w431)]
private def b756 : Cert := .branch 6 [(1, w472), (2, w473), (3, w474), (4, b760), (5, w498), (7, w499), (8, w500), (9, w501), (10, w502), (11, w503), (12, w504)]
private def b745 : Cert := .branch 5 [(1, w33), (2, w440), (3, w468), (4, w442), (7, w469), (8, w470), (9, w187), (10, w471), (11, w448), (12, w449), (13, b756)]
private def b734 : Cert := .branch 8 [(0, w386), (3, w465), (4, w388), (5, w389), (6, w466), (7, w390), (9, w467), (10, w48), (11, w395), (12, w396), (13, b745)]
private def b723 : Cert := .branch 12 [(0, w165), (1, w460), (2, w221), (3, w461), (4, w377), (7, w462), (8, w463), (9, w464), (10, w381), (11, w382), (13, b734)]
private def b492 : Cert := .branch 2 [(0, w321), (1, b494), (4, w373), (5, w374), (6, b563), (7, w384), (8, w385), (9, b577), (11, w458), (12, w459), (13, b723)]
private def b0 : Cert := .branch 3 [(0, b1), (1, w218), (2, b355), (6, w317), (7, w318), (8, w319), (9, w320), (10, b492), (11, w505), (12, w506), (13, w507)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private lemma cert_ok : checkCert 16 [] b0 = true := rfl

private lemma main_proof :
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  exact checkCert_sound hM (fun _ h => by cases h) cert_ok

end PEqualNP.Outside.L_lib_29154_aux

theorem PEqualNP.Outside.L_lib_29154 : (
  let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 5], [11, 12], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4], [5, 6, 12], [5, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) :=
  PEqualNP.Outside.L_lib_29154_aux.main_proof
