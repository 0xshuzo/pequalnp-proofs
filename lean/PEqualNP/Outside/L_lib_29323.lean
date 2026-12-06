import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29323_aux

private def baseN : List (List ℕ) :=
  [[11, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 13],
   [9, 14], [10, 15], [0, 16], [1, 2, 12], [1, 2], [8, 9], [9, 10], [0, 10], [0, 1]]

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
    lassoOk added 5 p1 p2 && lassoOk added 10 q1 q2 && disjLists (p1 ++ p2) (q1 ++ q2)
  | fuel + 1, added, .branch v cases =>
    Nat.ble (v + 1) 17 && Nat.ble (baseN.getD v []).length 2 &&
      checkAllW added v cases (checkCert fuel) 17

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
    (hM : ∀ v : ℕ, v < 17 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    {fuel : ℕ} {added : List (ℕ × ℕ)} (hadd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    {c : Cert} (hchk : checkCert fuel added c = true) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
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
    have hedge : ∀ u v : ℕ, u < 17 → edgeOk added u v = true → v ∈ M.getD u [] := by
      intro u v hu he
      unfold edgeOk at he
      simp only [Bool.or_eq_true, memN_iff, memPair_iff] at he
      rcases he with hbase | hmem
      · exact (hM u hu).1 v hbase
      · exact hadd (u, v) hmem
    have hlt : ∀ u v : ℕ, u < 17 → edgeOk added u v = true → v < 17 := by
      intro u v hu he
      exact ((hM u hu).2.1 v (hedge u v hu he)).1
    have hp_lt : ∀ i : ℕ, evalLasso p1 p2 i < 17 := by
      intro i
      induction i with
      | zero => rw [hp0]; omega
      | succ k ih => exact hlt _ _ ih (hpedge k)
    have hq_lt : ∀ i : ℕ, evalLasso q1 q2 i < 17 := by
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
    have hv : v < 17 := by have := Nat.le_of_ble_eq_true hvlt; omega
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

private def w0 : Cert := .win [] [5, 7, 13, 9, 15, 1, 3] [] [10, 0, 11, 2, 4, 6, 8, 14]
private def w1 : Cert := .win [] [5, 6, 7, 8, 9, 15, 2, 3] [10] [0, 11, 12]
private def w2 : Cert := .win [] [5, 7, 13, 9, 15, 0, 11, 12, 3] [] [10, 16, 1, 2, 4, 6, 8, 14]
private def w3 : Cert := .win [] [5, 7, 13, 9, 15, 2, 3] [] [10, 0, 11, 12, 4, 6, 8, 14]
private def w4 : Cert := .win [] [5, 7, 13, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w5 : Cert := .win [] [5, 7, 13, 9, 15, 2, 3] [] [10, 0, 11, 12, 6, 8, 14]
private def w6 : Cert := .win [5] [7, 13, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w7 : Cert := .win [] [5, 6, 7, 13, 9, 15, 2, 3] [] [10, 0, 11, 12, 8, 14]
private def w8 : Cert := .win [5, 7, 13] [9, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w9 : Cert := .win [] [5, 6, 7, 8, 9, 15, 2, 3] [] [10, 0, 11, 12]
private def w10 : Cert := .win [] [5, 6, 7, 8, 9, 15, 2, 3] [10, 0] [11, 12]
private def w11 : Cert := .win [5, 7] [13, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w12 : Cert := .win [] [5, 6, 7, 8, 9, 15, 2, 3] [] [10, 0, 11, 12, 14]
private def w13 : Cert := .win [5, 7, 13, 9] [15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w14 : Cert := .win [] [5, 6, 7, 8, 9, 15, 2, 3] [10] [0, 11, 12, 16]
private def w15 : Cert := .win [] [5, 7, 13, 9, 15, 3] [] [10, 0, 11, 1, 2, 4, 6, 8, 14]
private def w16 : Cert := .win [] [5, 6, 7, 8, 9, 15, 4] [10] [0, 11, 1, 2]
private def w17 : Cert := .win [] [5, 6, 7, 8, 9, 15, 4] [10, 0, 11] [1, 2]
private def w18 : Cert := .win [] [5, 7, 13, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 8, 14]
private def w19 : Cert := .win [] [5, 7, 13, 9, 15, 4] [] [10, 0, 11, 1, 2, 6, 8, 14]
private def w20 : Cert := .win [5] [7, 13, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 8, 14]
private def w21 : Cert := .win [] [5, 6, 7, 13, 9, 15, 4] [] [10, 0, 11, 1, 2, 8, 14]
private def w22 : Cert := .win [5, 7, 13] [9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 8, 14]
private def w23 : Cert := .win [] [5, 6, 7, 8, 9, 15, 4] [] [10, 0, 11, 1, 2]
private def w24 : Cert := .win [] [5, 6, 7, 8, 9, 15, 4] [10, 0] [11, 1, 2]
private def w25 : Cert := .win [] [5, 6, 7, 8, 9, 15, 4] [10, 0, 11] [1, 2, 12]
private def w26 : Cert := .win [5, 7] [13, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 8, 14]
private def w27 : Cert := .win [] [5, 6, 7, 8, 9, 15, 4] [] [10, 0, 11, 1, 2, 14]
private def w28 : Cert := .win [5, 7, 13, 9] [15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 8, 14]
private def w29 : Cert := .win [] [5, 6, 7, 8, 9, 15, 4] [10] [0, 11, 1, 2, 16]
private def w30 : Cert := .win [] [5, 7, 13, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 6, 8, 14]
private def w31 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 1, 2]
private def w32 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11] [1, 2]
private def w33 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 12]
private def w34 : Cert := .win [] [5, 7, 13, 9, 15, 0, 11, 12, 4] [] [10, 16, 1, 2, 6, 8, 14]
private def w35 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 1, 2, 3, 4]
private def w36 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3, 4]
private def w37 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 1] [2, 3, 4]
private def w38 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 1, 2] [3, 4]
private def w39 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 1, 2, 3, 4, 7, 13]
private def w40 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [1, 2, 3, 4, 7, 13]
private def w41 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 1] [2, 3, 4, 7, 13]
private def w42 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 1, 2] [3, 4, 7, 13]
private def w43 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 1, 2, 3] [4, 7, 13]
private def w44 : Cert := .win [] [5, 7, 13] [] [10, 0, 1, 2, 3, 4, 6, 8, 9]
private def w45 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 1, 2, 3]
private def w46 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3]
private def w47 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 1] [2, 3]
private def w48 : Cert := .win [] [5, 7, 13, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 6, 8, 14]
private def w49 : Cert := .win [] [5, 0, 11, 2, 4] [] [10, 16, 1, 3, 7, 8, 9]
private def w50 : Cert := .win [] [5, 1, 2, 3] [] [10, 0, 11, 12, 6, 7, 8, 9]
private def w51 : Cert := .win [] [5, 2, 3] [] [10, 0, 11, 12, 6, 7, 8, 9]
private def w52 : Cert := .win [] [5, 3] [] [10, 0, 1, 2, 4, 6, 7, 8, 9]
private def w53 : Cert := .win [] [5, 4] [] [10, 0, 1, 2, 3, 7, 8, 9]
private def w54 : Cert := .win [] [5, 8, 9, 15, 0, 11, 2, 4] [10, 16, 1, 3] [7, 13, 6]
private def w55 : Cert := .win [] [5, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 7, 8, 14]
private def w56 : Cert := .win [5] [6, 8, 14, 0, 11, 2] [] [10, 16, 1, 3, 4, 7, 13, 9]
private def w57 : Cert := .win [] [5, 6, 8, 14, 1, 3] [] [10, 0, 11, 2, 4, 7, 13, 9]
private def w58 : Cert := .win [5] [6, 8, 14, 2] [] [10, 0, 1, 3, 4, 7, 13, 9]
private def w59 : Cert := .win [] [5, 6, 8, 14, 3] [] [10, 0, 1, 2, 4, 7, 13, 9]
private def w60 : Cert := .win [] [5, 6, 8, 14, 4] [] [10, 0, 1, 2, 3, 7, 13, 9]
private def w61 : Cert := .win [] [5, 6, 8, 14] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w62 : Cert := .win [5] [6, 8, 14] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w63 : Cert := .win [5] [6, 0, 11, 2] [] [10, 16, 1, 3, 4, 7, 8, 9]
private def w64 : Cert := .win [] [5, 6, 1, 3] [] [10, 0, 11, 2, 4, 7, 8, 9]
private def w65 : Cert := .win [5] [6, 2] [] [10, 0, 1, 3, 4, 7, 8, 9]
private def w66 : Cert := .win [] [5, 6, 3] [] [10, 0, 1, 2, 4, 7, 8, 9]
private def w67 : Cert := .win [] [5, 6, 4] [] [10, 0, 1, 2, 3, 7, 8, 9]
private def w68 : Cert := .win [] [5, 6] [] [10, 0, 1, 2, 3, 4, 7, 8, 9]
private def w69 : Cert := .win [5] [6, 9, 15] [10, 0, 1, 2, 3, 4] [7, 8, 14]
private def w70 : Cert := .win [5] [7, 8, 14] [] [10, 0, 1, 2, 3, 4, 6]
private def w71 : Cert := .win [] [5, 6, 11, 1, 3] [] [10, 0, 12, 2, 4, 7, 8, 9]
private def w72 : Cert := .win [5] [6, 12] [] [10, 0, 1, 2, 3, 4, 7, 8, 9]
private def w73 : Cert := .win [5] [6, 13] [] [10, 0, 1, 2, 3, 4, 7, 8, 9]
private def w74 : Cert := .win [5] [6, 8, 0, 11, 2] [] [10, 16, 1, 3, 4, 7, 13, 9]
private def w75 : Cert := .win [] [5, 6, 8, 1, 3] [] [10, 0, 11, 2, 4, 7, 13, 9]
private def w76 : Cert := .win [5] [6, 8, 2] [] [10, 0, 1, 3, 4, 7, 13, 9]
private def w77 : Cert := .win [] [5, 6, 8, 3] [] [10, 0, 1, 2, 4, 7, 13, 9]
private def w78 : Cert := .win [] [5, 6, 8, 4] [] [10, 0, 1, 2, 3, 7, 13, 9]
private def w79 : Cert := .win [] [5, 6, 8] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w80 : Cert := .win [5] [6, 8] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w81 : Cert := .win [5] [6, 14, 9, 15] [10, 0, 1, 2, 3, 4] [7, 8]
private def w82 : Cert := .win [5] [6, 14, 9, 15] [] [10, 0, 1, 2, 3, 4, 7, 8]
private def w83 : Cert := .win [] [5, 6, 8, 11, 1, 3] [] [10, 0, 12, 2, 4, 7, 13, 9]
private def w84 : Cert := .win [5] [6, 8, 12] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w85 : Cert := .win [5] [6, 14, 9, 15] [10, 0, 1, 2, 3, 4, 7] [8, 13]
private def w86 : Cert := .win [5] [6, 8, 15] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w87 : Cert := .win [] [5, 6, 8, 16, 1, 3] [] [10, 0, 11, 2, 4, 7, 13, 9]
private def w88 : Cert := .win [5] [6, 15] [] [10, 0, 1, 2, 3, 4, 7, 8, 9]
private def w89 : Cert := .win [] [5, 6, 16, 1, 3] [] [10, 0, 11, 2, 4, 7, 8, 9]
private def w90 : Cert := .win [5, 6] [8, 14] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w91 : Cert := .win [] [5, 6, 8, 14, 11, 1, 3] [] [10, 0, 12, 2, 4, 7, 13, 9]
private def w92 : Cert := .win [5] [6, 8, 14, 12] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w93 : Cert := .win [5] [6, 9, 15] [] [10, 0, 1, 2, 3, 4, 7, 8, 14]
private def w94 : Cert := .win [5, 7] [8, 14, 13] [] [10, 0, 1, 2, 3, 4, 6]
private def w95 : Cert := .win [5] [6, 14, 13] [] [10, 0, 1, 2, 3, 4, 7, 8, 9]
private def w96 : Cert := .win [5] [6, 8, 14, 15] [] [10, 0, 1, 2, 3, 4, 7, 13, 9]
private def w97 : Cert := .win [] [5, 6, 8, 14, 16, 1, 3] [] [10, 0, 11, 2, 4, 7, 13, 9]
private def w98 : Cert := .win [] [5, 11, 1, 2, 3] [] [10, 0, 12, 6, 7, 8, 9]
private def w99 : Cert := .win [] [5, 12, 1, 3] [] [10, 0, 11, 2, 4, 6, 7, 8, 9]
private def w100 : Cert := .win [] [5, 13, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 7, 8, 14]
private def w101 : Cert := .win [] [5, 14, 9, 15, 0, 11, 2, 4] [10, 16, 1, 3] [7, 13, 6]
private def w102 : Cert := .win [] [5, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 7, 8, 9]
private def w103 : Cert := .win [] [5, 16, 1, 2, 3] [] [10, 0, 11, 12, 6, 7, 8, 9]
private def w104 : Cert := .win [5] [6, 7, 13] [] [10, 0, 1, 2, 3, 8, 9]
private def w105 : Cert := .win [5] [6, 7, 13] [] [10, 0, 1, 2, 3, 9]
private def w106 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 1, 2, 3]
private def w107 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3, 11]
private def w108 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3, 12]
private def w109 : Cert := .win [5] [6, 7, 0, 11, 2] [] [10, 16, 1, 3, 13, 8, 9]
private def w110 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [1, 2, 3, 4, 7]
private def w111 : Cert := .win [5] [6, 7, 2] [] [10, 0, 1, 3, 13, 8, 9]
private def w112 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 1, 2] [3, 4, 7]
private def w113 : Cert := .win [] [5, 6, 7, 4] [] [10, 0, 1, 2, 3, 13, 8, 9]
private def w114 : Cert := .win [] [5, 6, 7] [] [10, 0, 1, 2, 3, 13, 8, 9]
private def w115 : Cert := .win [5] [6, 7] [] [10, 0, 1, 2, 3, 13, 8, 9]
private def w116 : Cert := .win [5] [6, 7, 9, 15] [] [10, 0, 1, 2, 3, 13, 8, 14]
private def w117 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 1, 2, 3, 4, 7]
private def w118 : Cert := .win [5] [6, 7, 11, 2] [] [10, 0, 1, 3, 13, 8, 9]
private def w119 : Cert := .win [5] [6, 7, 12] [] [10, 0, 1, 2, 3, 13, 8, 9]
private def w120 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 1, 2, 3, 4, 7, 14]
private def w121 : Cert := .win [5] [6, 7, 15] [] [10, 0, 1, 2, 3, 13, 8, 9]
private def w122 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 1, 2, 3, 4, 7, 16]
private def w123 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 1, 2, 3, 14]
private def w124 : Cert := .win [5] [6, 7, 13] [10] [0, 1, 2, 3, 15]
private def w125 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 1, 2, 3, 16]
private def w126 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 1, 2, 3, 4] [7, 13]
private def w127 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 1, 2, 3, 4, 7, 13]
private def w128 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [1, 2, 3, 4, 7, 13, 11]
private def w129 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [1, 2, 3, 4, 7, 13, 12]
private def w130 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 1, 2, 3, 4, 7, 13, 14]
private def w131 : Cert := .win [5] [6, 8, 9, 0, 11, 2] [] [10, 16, 1, 3, 4, 7, 13, 15]
private def w132 : Cert := .win [] [5, 6, 8, 9, 1, 3] [10] [0, 11, 2, 4, 7, 13, 15]
private def w133 : Cert := .win [5] [6, 8, 9, 2] [10] [0, 1, 3, 4, 7, 13, 15]
private def w134 : Cert := .win [] [5, 6, 8, 9, 3] [10] [0, 1, 2, 4, 7, 13, 15]
private def w135 : Cert := .win [] [5, 7, 13, 9, 4] [] [10, 0, 1, 2, 6, 8, 14]
private def w136 : Cert := .win [] [5, 6, 8, 9] [10] [0, 1, 2, 3, 4, 7, 13, 15]
private def w137 : Cert := .win [5] [6, 8, 9] [10] [0, 1, 2, 3, 4, 7, 13, 15]
private def w138 : Cert := .win [5] [7, 13, 9] [] [10, 0, 1, 2, 3, 4, 6, 8, 14]
private def w139 : Cert := .win [5, 6] [8, 9] [10] [0, 1, 2, 3, 4, 7, 13, 15]
private def w140 : Cert := .win [] [5, 6, 8, 9, 11, 1, 3] [10] [0, 12, 2, 4, 7, 13, 15]
private def w141 : Cert := .win [5] [6, 8, 9, 12] [10] [0, 1, 2, 3, 4, 7, 13, 15]
private def w142 : Cert := .win [5, 7] [13, 9] [] [10, 0, 1, 2, 3, 4, 6, 8, 14]
private def w143 : Cert := .win [5, 6, 8] [9, 14] [10] [0, 1, 2, 3, 4, 7, 13, 15]
private def w144 : Cert := .win [] [5, 6, 8, 9, 16, 1, 3] [10] [0, 11, 2, 4, 7, 13, 15]
private def w145 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 1, 2, 3, 4, 7, 13, 16]
private def w146 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 1, 2, 3, 4, 8, 14]
private def w147 : Cert := .win [5] [6, 7, 8, 14, 0, 11, 2] [] [10, 16, 1, 3, 4, 9]
private def w148 : Cert := .win [] [5, 6, 7, 8, 14, 1, 3] [] [10, 0, 11, 2, 4, 9]
private def w149 : Cert := .win [5] [6, 7, 8, 14, 2] [] [10, 0, 1, 3, 4, 9]
private def w150 : Cert := .win [] [5, 6, 7, 8, 14, 3] [] [10, 0, 1, 2, 4, 9]
private def w151 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 1, 2, 3, 8, 14]
private def w152 : Cert := .win [] [5, 6, 7, 8, 14, 4] [] [10, 0, 1, 2, 3, 9]
private def w153 : Cert := .win [] [5, 6, 7, 8, 14, 4] [] [10, 0, 1, 2, 3, 13, 9]
private def w154 : Cert := .win [] [5, 6, 7, 8, 14, 4] [10] [0, 1, 2, 3, 15]
private def w155 : Cert := .win [] [5, 6, 7, 8, 14] [] [10, 0, 1, 2, 3, 4, 9]
private def w156 : Cert := .win [5] [6, 7, 8, 14] [] [10, 0, 1, 2, 3, 4, 9]
private def w157 : Cert := .win [5, 6] [7, 8, 14] [] [10, 0, 1, 2, 3, 4, 9]
private def w158 : Cert := .win [5, 6, 7] [8, 14] [] [10, 0, 1, 2, 3, 4, 9]
private def w159 : Cert := .win [] [5, 6, 7, 8, 14, 11, 1, 3] [] [10, 0, 12, 2, 4, 9]
private def w160 : Cert := .win [5] [6, 7, 8, 14, 12] [] [10, 0, 1, 2, 3, 4, 9]
private def w161 : Cert := .win [5, 6, 7] [8, 14, 13] [] [10, 0, 1, 2, 3, 4, 9]
private def w162 : Cert := .win [5] [6, 7, 8, 14, 15] [] [10, 0, 1, 2, 3, 4, 9]
private def w163 : Cert := .win [] [5, 6, 7, 8, 14, 16, 1, 3] [] [10, 0, 11, 2, 4, 9]
private def w164 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 1, 2, 3, 4]
private def w165 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3, 4, 11]
private def w166 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3, 4, 12]
private def w167 : Cert := .win [5] [6, 7, 0, 11, 2] [] [10, 16, 1, 3, 4, 13, 8, 9]
private def w168 : Cert := .win [] [5, 6, 7, 1, 3] [] [10, 0, 11, 2, 4, 13, 8, 9]
private def w169 : Cert := .win [5] [6, 7, 2] [] [10, 0, 1, 3, 4, 13, 8, 9]
private def w170 : Cert := .win [] [5, 6, 7, 3] [] [10, 0, 1, 2, 4, 13, 8, 9]
private def w171 : Cert := .win [] [5, 7, 4] [] [10, 0, 1, 2, 6, 8, 9]
private def w172 : Cert := .win [] [5, 6, 7] [] [10, 0, 1, 2, 3, 4, 13, 8, 9]
private def w173 : Cert := .win [5] [6, 7] [] [10, 0, 1, 2, 3, 4, 13, 8, 9]
private def w174 : Cert := .win [5] [6, 7, 9, 15] [] [10, 0, 1, 2, 3, 4, 13, 8, 14]
private def w175 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 1, 2, 3, 4, 13]
private def w176 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3, 4, 13]
private def w177 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 1] [2, 3, 4, 13]
private def w178 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 1, 2] [3, 4, 13]
private def w179 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 1, 2, 3] [4, 13]
private def w180 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 1, 2, 3, 7]
private def w181 : Cert := .win [5] [6, 0, 11, 2] [] [10, 16, 1, 3, 4, 13, 8, 9]
private def w182 : Cert := .win [] [5, 6, 1, 3] [] [10, 0, 11, 2, 4, 13, 8, 9]
private def w183 : Cert := .win [5] [6, 2] [] [10, 0, 1, 3, 4, 13, 8, 9]
private def w184 : Cert := .win [] [5, 6, 3] [] [10, 0, 1, 2, 4, 13, 8, 9]
private def w185 : Cert := .win [] [5, 6, 4] [] [10, 0, 1, 2, 3, 13, 8, 9]
private def w186 : Cert := .win [] [5, 6] [] [10, 0, 1, 2, 3, 4, 13, 8, 9]
private def w187 : Cert := .win [5] [6, 9, 15] [] [10, 0, 1, 2, 3, 4, 13, 8, 14]
private def w188 : Cert := .win [] [5, 7, 8, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 13, 6]
private def w189 : Cert := .win [] [5, 6, 11, 1, 3] [] [10, 0, 12, 2, 4, 13, 8, 9]
private def w190 : Cert := .win [5] [6, 12] [] [10, 0, 1, 2, 3, 4, 13, 8, 9]
private def w191 : Cert := .win [] [5, 7, 8, 9, 15, 0, 11, 2, 4] [10, 16, 1, 3] [13, 6]
private def w192 : Cert := .win [] [5, 7, 8, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 13, 6, 14]
private def w193 : Cert := .win [5] [6, 15] [] [10, 0, 1, 2, 3, 4, 13, 8, 9]
private def w194 : Cert := .win [] [5, 6, 16, 1, 3] [] [10, 0, 11, 2, 4, 13, 8, 9]
private def w195 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 1, 2, 3, 4, 13, 7]
private def w196 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 1, 2, 3, 4, 13]
private def w197 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3, 4, 13, 11]
private def w198 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [1, 2, 3, 4, 13, 12]
private def w199 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 1, 2, 3, 4, 13, 14]
private def w200 : Cert := .win [5] [6, 7, 8, 9, 0, 11, 2] [] [10, 16, 1, 3, 4, 13, 15]
private def w201 : Cert := .win [] [5, 6, 7, 8, 9, 1, 3] [10] [0, 11, 2, 4, 13, 15]
private def w202 : Cert := .win [5] [6, 7, 8, 9, 2] [10] [0, 1, 3, 4, 13, 15]
private def w203 : Cert := .win [] [5, 6, 7, 8, 9, 3] [10] [0, 1, 2, 4, 13, 15]
private def w204 : Cert := .win [] [5, 6, 7, 8, 9] [10] [0, 1, 2, 3, 4, 13, 15]
private def w205 : Cert := .win [5] [6, 7, 8, 9] [10] [0, 1, 2, 3, 4, 13, 15]
private def w206 : Cert := .win [5, 6] [7, 8, 9] [10] [0, 1, 2, 3, 4, 13, 15]
private def w207 : Cert := .win [5, 6, 7] [8, 9] [10] [0, 1, 2, 3, 4, 13, 15]
private def w208 : Cert := .win [] [5, 6, 7, 8, 9, 11, 1, 3] [10] [0, 12, 2, 4, 13, 15]
private def w209 : Cert := .win [5] [6, 7, 8, 9, 12] [10] [0, 1, 2, 3, 4, 13, 15]
private def w210 : Cert := .win [5, 6, 7, 8] [9, 14] [10] [0, 1, 2, 3, 4, 13, 15]
private def w211 : Cert := .win [] [5, 6, 7, 8, 9, 16, 1, 3] [10] [0, 11, 2, 4, 13, 15]
private def w212 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 1, 2, 3, 4, 13, 16]
private def w213 : Cert := .win [] [5, 6, 7, 11, 1, 3] [] [10, 0, 12, 2, 4, 13, 8, 9]
private def w214 : Cert := .win [5] [6, 7, 12] [] [10, 0, 1, 2, 3, 4, 13, 8, 9]
private def w215 : Cert := .win [5] [6, 7, 8, 0, 11, 2] [] [10, 16, 1, 3, 4, 13, 9]
private def w216 : Cert := .win [] [5, 6, 7, 8, 1, 3] [] [10, 0, 11, 2, 4, 13, 9]
private def w217 : Cert := .win [5] [6, 7, 8, 2] [] [10, 0, 1, 3, 4, 13, 9]
private def w218 : Cert := .win [] [5, 6, 7, 8, 3] [] [10, 0, 1, 2, 4, 13, 9]
private def w219 : Cert := .win [5] [6, 7, 14, 9, 15] [10, 0, 1, 2, 3] [4, 13, 8]
private def w220 : Cert := .win [] [5, 6, 7, 8] [] [10, 0, 1, 2, 3, 4, 13, 9]
private def w221 : Cert := .win [5] [6, 7, 8] [] [10, 0, 1, 2, 3, 4, 13, 9]
private def w222 : Cert := .win [5, 6] [7, 8] [] [10, 0, 1, 2, 3, 4, 13, 9]
private def w223 : Cert := .win [5] [6, 7, 14, 9, 15] [] [10, 0, 1, 2, 3, 4, 13, 8]
private def w224 : Cert := .win [] [5, 6, 7, 8, 11, 1, 3] [] [10, 0, 12, 2, 4, 13, 9]
private def w225 : Cert := .win [5] [6, 7, 8, 12] [] [10, 0, 1, 2, 3, 4, 13, 9]
private def w226 : Cert := .win [5] [6, 7, 14, 9, 15] [10, 0, 1, 2, 3, 4] [13, 8]
private def w227 : Cert := .win [5] [6, 7, 8, 15] [] [10, 0, 1, 2, 3, 4, 13, 9]
private def w228 : Cert := .win [] [5, 6, 7, 8, 16, 1, 3] [] [10, 0, 11, 2, 4, 13, 9]
private def w229 : Cert := .win [5] [6, 7, 15] [] [10, 0, 1, 2, 3, 4, 13, 8, 9]
private def w230 : Cert := .win [] [5, 6, 7, 16, 1, 3] [] [10, 0, 11, 2, 4, 13, 8, 9]
private def w231 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 1, 2, 3, 4, 14]
private def w232 : Cert := .win [5] [6, 7, 8, 9, 0, 11, 2] [] [10, 16, 1, 3, 4, 15]
private def w233 : Cert := .win [] [5, 6, 7, 8, 9, 1, 3] [10] [0, 11, 2, 4, 15]
private def w234 : Cert := .win [5] [6, 7, 8, 9, 2] [10] [0, 1, 3, 4, 15]
private def w235 : Cert := .win [] [5, 6, 7, 8, 9, 3] [10] [0, 1, 2, 4, 15]
private def w236 : Cert := .win [] [5, 6, 7, 8, 9] [10] [0, 1, 2, 3, 4, 15]
private def w237 : Cert := .win [5] [6, 7, 8, 9] [10] [0, 1, 2, 3, 4, 15]
private def w238 : Cert := .win [5, 6] [7, 8, 9] [10] [0, 1, 2, 3, 4, 15]
private def w239 : Cert := .win [5, 6, 7] [8, 9] [10] [0, 1, 2, 3, 4, 15]
private def w240 : Cert := .win [] [5, 6, 7, 8, 9, 11, 1, 3] [10] [0, 12, 2, 4, 15]
private def w241 : Cert := .win [5] [6, 7, 8, 9, 12] [10] [0, 1, 2, 3, 4, 15]
private def w242 : Cert := .win [5, 6, 7] [8, 9, 13] [10] [0, 1, 2, 3, 4, 15]
private def w243 : Cert := .win [5, 6, 7, 8] [9, 14] [10] [0, 1, 2, 3, 4, 15]
private def w244 : Cert := .win [] [5, 6, 7, 8, 9, 16, 1, 3] [10] [0, 11, 2, 4, 15]
private def w245 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 1, 2, 3, 4, 16]
private def w246 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 2, 3, 4]
private def w247 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 4, 1]
private def w248 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 4]
private def w249 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 2] [3, 4]
private def w250 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 2, 3, 4, 7, 13]
private def w251 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [2, 3, 4, 7, 13, 1]
private def w252 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [2, 3, 4, 7, 13]
private def w253 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 2] [3, 4, 7, 13]
private def w254 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 2, 3] [4, 7, 13]
private def w255 : Cert := .win [] [5, 7, 13] [] [10, 0, 2, 3, 4, 6, 8, 9]
private def w256 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 2, 3]
private def w257 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 1]
private def w258 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3]
private def w259 : Cert := .win [] [5, 7, 13, 9, 15, 0, 2, 4] [] [10, 16, 1, 3, 6, 8, 14]
private def w260 : Cert := .win [] [5, 0, 2, 4] [] [10, 16, 1, 3, 7, 8, 9]
private def w261 : Cert := .win [] [5, 3] [] [10, 0, 2, 4, 6, 7, 8, 9]
private def w262 : Cert := .win [] [5, 4] [] [10, 0, 2, 3, 7, 8, 9]
private def w263 : Cert := .win [] [5, 8, 9, 15, 0, 2, 4] [10, 16, 1, 3] [7, 13, 6]
private def w264 : Cert := .win [] [5, 9, 15, 0, 2, 4] [] [10, 16, 1, 3, 7, 8, 14]
private def w265 : Cert := .win [5] [6, 8, 14, 0, 2] [] [10, 16, 1, 3, 4, 7, 13, 9]
private def w266 : Cert := .win [] [5, 6, 8, 14, 1, 3] [] [10, 0, 2, 4, 7, 13, 9]
private def w267 : Cert := .win [5] [6, 8, 14, 2] [] [10, 0, 11, 1, 3, 4, 7, 13, 9]
private def w268 : Cert := .win [] [5, 6, 8, 14, 3] [] [10, 0, 2, 4, 7, 13, 9]
private def w269 : Cert := .win [] [5, 6, 8, 14, 4] [] [10, 0, 2, 3, 7, 13, 9]
private def w270 : Cert := .win [] [5, 6, 8, 14] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w271 : Cert := .win [5] [6, 8, 14] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w272 : Cert := .win [5] [6, 0, 2] [] [10, 16, 1, 3, 4, 7, 8, 9]
private def w273 : Cert := .win [] [5, 6, 1, 3] [] [10, 0, 2, 4, 7, 8, 9]
private def w274 : Cert := .win [5] [6, 2] [] [10, 0, 11, 1, 3, 4, 7, 8, 9]
private def w275 : Cert := .win [] [5, 6, 3] [] [10, 0, 2, 4, 7, 8, 9]
private def w276 : Cert := .win [] [5, 6, 4] [] [10, 0, 2, 3, 7, 8, 9]
private def w277 : Cert := .win [] [5, 6] [] [10, 0, 2, 3, 4, 7, 8, 9]
private def w278 : Cert := .win [5] [6, 9, 15] [10, 0, 2, 3, 4] [7, 8, 14]
private def w279 : Cert := .win [5] [7, 8, 14] [] [10, 0, 2, 3, 4, 6]
private def w280 : Cert := .win [] [5, 6, 11, 1, 3] [] [10, 0, 2, 4, 7, 8, 9]
private def w281 : Cert := .win [5] [6, 12] [] [10, 0, 2, 3, 4, 7, 8, 9]
private def w282 : Cert := .win [5] [6, 13] [] [10, 0, 2, 3, 4, 7, 8, 9]
private def w283 : Cert := .win [5] [6, 8, 0, 2] [] [10, 16, 1, 3, 4, 7, 13, 9]
private def w284 : Cert := .win [] [5, 6, 8, 1, 3] [] [10, 0, 2, 4, 7, 13, 9]
private def w285 : Cert := .win [5] [6, 8, 2] [] [10, 0, 11, 1, 3, 4, 7, 13, 9]
private def w286 : Cert := .win [] [5, 6, 8, 3] [] [10, 0, 2, 4, 7, 13, 9]
private def w287 : Cert := .win [] [5, 6, 8, 4] [] [10, 0, 2, 3, 7, 13, 9]
private def w288 : Cert := .win [] [5, 6, 8] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w289 : Cert := .win [5] [6, 8] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w290 : Cert := .win [5] [6, 14, 9, 15] [10, 0, 2, 3, 4] [7, 8]
private def w291 : Cert := .win [5] [6, 14, 9, 15] [] [10, 0, 2, 3, 4, 7, 8]
private def w292 : Cert := .win [] [5, 6, 8, 11, 1, 3] [] [10, 0, 2, 4, 7, 13, 9]
private def w293 : Cert := .win [5] [6, 8, 12] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w294 : Cert := .win [5] [6, 14, 9, 15] [10, 0, 2, 3, 4, 7] [8, 13]
private def w295 : Cert := .win [5] [6, 8, 15] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w296 : Cert := .win [] [5, 6, 8, 16, 1, 3] [] [10, 0, 2, 4, 7, 13, 9]
private def w297 : Cert := .win [5] [6, 15] [] [10, 0, 2, 3, 4, 7, 8, 9]
private def w298 : Cert := .win [] [5, 6, 16, 1, 3] [] [10, 0, 2, 4, 7, 8, 9]
private def w299 : Cert := .win [5, 6] [8, 14] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w300 : Cert := .win [] [5, 6, 8, 14, 11, 1, 3] [] [10, 0, 2, 4, 7, 13, 9]
private def w301 : Cert := .win [5] [6, 8, 14, 12] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w302 : Cert := .win [5] [6, 9, 15] [] [10, 0, 2, 3, 4, 7, 8, 14]
private def w303 : Cert := .win [5, 7] [8, 14, 13] [] [10, 0, 2, 3, 4, 6]
private def w304 : Cert := .win [5] [6, 14, 13] [] [10, 0, 2, 3, 4, 7, 8, 9]
private def w305 : Cert := .win [5] [6, 8, 14, 15] [] [10, 0, 2, 3, 4, 7, 13, 9]
private def w306 : Cert := .win [] [5, 6, 8, 14, 16, 1, 3] [] [10, 0, 2, 4, 7, 13, 9]
private def w307 : Cert := .win [] [5, 12, 1, 3] [] [10, 0, 2, 4, 6, 7, 8, 9]
private def w308 : Cert := .win [] [5, 13, 9, 15, 0, 2, 4] [] [10, 16, 1, 3, 7, 8, 14]
private def w309 : Cert := .win [] [5, 14, 9, 15, 0, 2, 4] [10, 16, 1, 3] [7, 13, 6]
private def w310 : Cert := .win [] [5, 15, 0, 2, 4] [] [10, 16, 1, 3, 7, 8, 9]
private def w311 : Cert := .win [5] [6, 7, 13] [] [10, 0, 2, 3, 8, 9]
private def w312 : Cert := .win [5] [6, 7, 13] [] [10, 0, 2, 3, 9]
private def w313 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 2, 3]
private def w314 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 11, 1]
private def w315 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 12, 1]
private def w316 : Cert := .win [5] [6, 7, 0, 2] [] [10, 16, 1, 3, 13, 8, 9]
private def w317 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [2, 3, 4, 7, 1]
private def w318 : Cert := .win [5] [6, 7, 2] [] [10, 0, 11, 1, 3, 13, 8, 9]
private def w319 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 2] [3, 4, 7]
private def w320 : Cert := .win [] [5, 6, 7, 4] [] [10, 0, 2, 3, 13, 8, 9]
private def w321 : Cert := .win [] [5, 6, 7] [] [10, 0, 2, 3, 13, 8, 9]
private def w322 : Cert := .win [5] [6, 7] [] [10, 0, 2, 3, 13, 8, 9]
private def w323 : Cert := .win [5] [6, 7, 9, 15] [] [10, 0, 2, 3, 13, 8, 14]
private def w324 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 2, 3, 4, 7]
private def w325 : Cert := .win [5] [6, 7, 11, 2] [] [10, 0, 12, 1, 3, 13, 8, 9]
private def w326 : Cert := .win [5] [6, 7, 12] [] [10, 0, 2, 3, 13, 8, 9]
private def w327 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 2, 3, 4, 7, 14]
private def w328 : Cert := .win [5] [6, 7, 15] [] [10, 0, 2, 3, 13, 8, 9]
private def w329 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 2, 3, 4, 7, 16]
private def w330 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 2, 3, 14]
private def w331 : Cert := .win [5] [6, 7, 13] [10] [0, 2, 3, 15]
private def w332 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 2, 3, 16]
private def w333 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 2, 3, 4] [7, 13]
private def w334 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 2, 3, 4, 7, 13]
private def w335 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [2, 3, 4, 7, 13, 11, 1]
private def w336 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [2, 3, 4, 7, 13, 12, 1]
private def w337 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 2, 3, 4, 7, 13, 14]
private def w338 : Cert := .win [5] [6, 8, 9, 0, 2] [] [10, 16, 1, 3, 4, 7, 13, 15]
private def w339 : Cert := .win [] [5, 6, 8, 9, 1, 3] [10] [0, 2, 4, 7, 13, 15]
private def w340 : Cert := .win [5] [6, 8, 9, 2] [10] [0, 11, 1, 3, 4, 7, 13, 15]
private def w341 : Cert := .win [] [5, 6, 8, 9, 3] [10] [0, 2, 4, 7, 13, 15]
private def w342 : Cert := .win [] [5, 7, 13, 9, 4] [] [10, 0, 2, 6, 8, 14]
private def w343 : Cert := .win [] [5, 6, 8, 9] [10] [0, 2, 3, 4, 7, 13, 15]
private def w344 : Cert := .win [5] [6, 8, 9] [10] [0, 2, 3, 4, 7, 13, 15]
private def w345 : Cert := .win [5] [7, 13, 9] [] [10, 0, 2, 3, 4, 6, 8, 14]
private def w346 : Cert := .win [5, 6] [8, 9] [10] [0, 2, 3, 4, 7, 13, 15]
private def w347 : Cert := .win [] [5, 6, 8, 9, 11, 1, 3] [10] [0, 2, 4, 7, 13, 15]
private def w348 : Cert := .win [5] [6, 8, 9, 12] [10] [0, 2, 3, 4, 7, 13, 15]
private def w349 : Cert := .win [5, 7] [13, 9] [] [10, 0, 2, 3, 4, 6, 8, 14]
private def w350 : Cert := .win [5, 6, 8] [9, 14] [10] [0, 2, 3, 4, 7, 13, 15]
private def w351 : Cert := .win [] [5, 6, 8, 9, 16, 1, 3] [10] [0, 2, 4, 7, 13, 15]
private def w352 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 2, 3, 4, 7, 13, 16]
private def w353 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 2, 3, 4, 8, 14]
private def w354 : Cert := .win [5] [6, 7, 8, 14, 0, 2] [] [10, 16, 1, 3, 4, 9]
private def w355 : Cert := .win [] [5, 6, 7, 8, 14, 1, 3] [] [10, 0, 2, 4, 9]
private def w356 : Cert := .win [5] [6, 7, 8, 14, 2] [] [10, 0, 11, 1, 3, 4, 9]
private def w357 : Cert := .win [] [5, 6, 7, 8, 14, 3] [] [10, 0, 2, 4, 9]
private def w358 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 2, 3, 8, 14]
private def w359 : Cert := .win [] [5, 6, 7, 8, 14, 4] [] [10, 0, 2, 3, 9]
private def w360 : Cert := .win [] [5, 6, 7, 8, 14, 4] [] [10, 0, 2, 3, 13, 9]
private def w361 : Cert := .win [] [5, 6, 7, 8, 14, 4] [10] [0, 2, 3, 15]
private def w362 : Cert := .win [] [5, 6, 7, 8, 14] [] [10, 0, 2, 3, 4, 9]
private def w363 : Cert := .win [5] [6, 7, 8, 14] [] [10, 0, 2, 3, 4, 9]
private def w364 : Cert := .win [5, 6] [7, 8, 14] [] [10, 0, 2, 3, 4, 9]
private def w365 : Cert := .win [5, 6, 7] [8, 14] [] [10, 0, 2, 3, 4, 9]
private def w366 : Cert := .win [] [5, 6, 7, 8, 14, 11, 1, 3] [] [10, 0, 2, 4, 9]
private def w367 : Cert := .win [5] [6, 7, 8, 14, 12] [] [10, 0, 2, 3, 4, 9]
private def w368 : Cert := .win [5, 6, 7] [8, 14, 13] [] [10, 0, 2, 3, 4, 9]
private def w369 : Cert := .win [5] [6, 7, 8, 14, 15] [] [10, 0, 2, 3, 4, 9]
private def w370 : Cert := .win [] [5, 6, 7, 8, 14, 16, 1, 3] [] [10, 0, 2, 4, 9]
private def w371 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 2, 3, 4]
private def w372 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 4, 11, 1]
private def w373 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 4, 12, 1]
private def w374 : Cert := .win [5] [6, 7, 0, 2] [] [10, 16, 1, 3, 4, 13, 8, 9]
private def w375 : Cert := .win [] [5, 6, 7, 1, 3] [] [10, 0, 2, 4, 13, 8, 9]
private def w376 : Cert := .win [5] [6, 7, 2] [] [10, 0, 11, 1, 3, 4, 13, 8, 9]
private def w377 : Cert := .win [] [5, 6, 7, 3] [] [10, 0, 2, 4, 13, 8, 9]
private def w378 : Cert := .win [] [5, 7, 4] [] [10, 0, 2, 6, 8, 9]
private def w379 : Cert := .win [] [5, 6, 7] [] [10, 0, 2, 3, 4, 13, 8, 9]
private def w380 : Cert := .win [5] [6, 7] [] [10, 0, 2, 3, 4, 13, 8, 9]
private def w381 : Cert := .win [5] [6, 7, 9, 15] [] [10, 0, 2, 3, 4, 13, 8, 14]
private def w382 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 2, 3, 4, 13]
private def w383 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 4, 13, 1]
private def w384 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 4, 13]
private def w385 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 2] [3, 4, 13]
private def w386 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 2, 3] [4, 13]
private def w387 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 2, 3, 7]
private def w388 : Cert := .win [5] [6, 0, 2] [] [10, 16, 1, 3, 4, 13, 8, 9]
private def w389 : Cert := .win [] [5, 6, 1, 3] [] [10, 0, 2, 4, 13, 8, 9]
private def w390 : Cert := .win [5] [6, 2] [] [10, 0, 11, 1, 3, 4, 13, 8, 9]
private def w391 : Cert := .win [] [5, 6, 3] [] [10, 0, 2, 4, 13, 8, 9]
private def w392 : Cert := .win [] [5, 6, 4] [] [10, 0, 2, 3, 13, 8, 9]
private def w393 : Cert := .win [] [5, 6] [] [10, 0, 2, 3, 4, 13, 8, 9]
private def w394 : Cert := .win [5] [6, 9, 15] [] [10, 0, 2, 3, 4, 13, 8, 14]
private def w395 : Cert := .win [] [5, 7, 8, 9, 15, 0, 2, 4] [] [10, 16, 1, 3, 13, 6]
private def w396 : Cert := .win [] [5, 6, 11, 1, 3] [] [10, 0, 2, 4, 13, 8, 9]
private def w397 : Cert := .win [5] [6, 12] [] [10, 0, 2, 3, 4, 13, 8, 9]
private def w398 : Cert := .win [] [5, 7, 8, 9, 15, 0, 2, 4] [10, 16, 1, 3] [13, 6]
private def w399 : Cert := .win [] [5, 7, 8, 9, 15, 0, 2, 4] [] [10, 16, 1, 3, 13, 6, 14]
private def w400 : Cert := .win [5] [6, 15] [] [10, 0, 2, 3, 4, 13, 8, 9]
private def w401 : Cert := .win [] [5, 6, 16, 1, 3] [] [10, 0, 2, 4, 13, 8, 9]
private def w402 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 2, 3, 4, 13, 7]
private def w403 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 2, 3, 4, 13]
private def w404 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 4, 13, 11, 1]
private def w405 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [2, 3, 4, 13, 12, 1]
private def w406 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 2, 3, 4, 13, 14]
private def w407 : Cert := .win [5] [6, 7, 8, 9, 0, 2] [] [10, 16, 1, 3, 4, 13, 15]
private def w408 : Cert := .win [] [5, 6, 7, 8, 9, 1, 3] [10] [0, 2, 4, 13, 15]
private def w409 : Cert := .win [5] [6, 7, 8, 9, 2] [10] [0, 11, 1, 3, 4, 13, 15]
private def w410 : Cert := .win [] [5, 6, 7, 8, 9, 3] [10] [0, 2, 4, 13, 15]
private def w411 : Cert := .win [] [5, 6, 7, 8, 9] [10] [0, 2, 3, 4, 13, 15]
private def w412 : Cert := .win [5] [6, 7, 8, 9] [10] [0, 2, 3, 4, 13, 15]
private def w413 : Cert := .win [5, 6] [7, 8, 9] [10] [0, 2, 3, 4, 13, 15]
private def w414 : Cert := .win [5, 6, 7] [8, 9] [10] [0, 2, 3, 4, 13, 15]
private def w415 : Cert := .win [] [5, 6, 7, 8, 9, 11, 1, 3] [10] [0, 2, 4, 13, 15]
private def w416 : Cert := .win [5] [6, 7, 8, 9, 12] [10] [0, 2, 3, 4, 13, 15]
private def w417 : Cert := .win [5, 6, 7, 8] [9, 14] [10] [0, 2, 3, 4, 13, 15]
private def w418 : Cert := .win [] [5, 6, 7, 8, 9, 16, 1, 3] [10] [0, 2, 4, 13, 15]
private def w419 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 2, 3, 4, 13, 16]
private def w420 : Cert := .win [] [5, 6, 7, 11, 1, 3] [] [10, 0, 2, 4, 13, 8, 9]
private def w421 : Cert := .win [5] [6, 7, 12] [] [10, 0, 2, 3, 4, 13, 8, 9]
private def w422 : Cert := .win [5] [6, 7, 8, 0, 2] [] [10, 16, 1, 3, 4, 13, 9]
private def w423 : Cert := .win [] [5, 6, 7, 8, 1, 3] [] [10, 0, 2, 4, 13, 9]
private def w424 : Cert := .win [5] [6, 7, 8, 2] [] [10, 0, 11, 1, 3, 4, 13, 9]
private def w425 : Cert := .win [] [5, 6, 7, 8, 3] [] [10, 0, 2, 4, 13, 9]
private def w426 : Cert := .win [5] [6, 7, 14, 9, 15] [10, 0, 2, 3] [4, 13, 8]
private def w427 : Cert := .win [] [5, 6, 7, 8] [] [10, 0, 2, 3, 4, 13, 9]
private def w428 : Cert := .win [5] [6, 7, 8] [] [10, 0, 2, 3, 4, 13, 9]
private def w429 : Cert := .win [5, 6] [7, 8] [] [10, 0, 2, 3, 4, 13, 9]
private def w430 : Cert := .win [5] [6, 7, 14, 9, 15] [] [10, 0, 2, 3, 4, 13, 8]
private def w431 : Cert := .win [] [5, 6, 7, 8, 11, 1, 3] [] [10, 0, 2, 4, 13, 9]
private def w432 : Cert := .win [5] [6, 7, 8, 12] [] [10, 0, 2, 3, 4, 13, 9]
private def w433 : Cert := .win [5] [6, 7, 14, 9, 15] [10, 0, 2, 3, 4] [13, 8]
private def w434 : Cert := .win [5] [6, 7, 8, 15] [] [10, 0, 2, 3, 4, 13, 9]
private def w435 : Cert := .win [] [5, 6, 7, 8, 16, 1, 3] [] [10, 0, 2, 4, 13, 9]
private def w436 : Cert := .win [5] [6, 7, 15] [] [10, 0, 2, 3, 4, 13, 8, 9]
private def w437 : Cert := .win [] [5, 6, 7, 16, 1, 3] [] [10, 0, 2, 4, 13, 8, 9]
private def w438 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 2, 3, 4, 14]
private def w439 : Cert := .win [5] [6, 7, 8, 9, 0, 2] [] [10, 16, 1, 3, 4, 15]
private def w440 : Cert := .win [] [5, 6, 7, 8, 9, 1, 3] [10] [0, 2, 4, 15]
private def w441 : Cert := .win [5] [6, 7, 8, 9, 2] [10] [0, 11, 1, 3, 4, 15]
private def w442 : Cert := .win [] [5, 6, 7, 8, 9, 3] [10] [0, 2, 4, 15]
private def w443 : Cert := .win [] [5, 6, 7, 8, 9] [10] [0, 2, 3, 4, 15]
private def w444 : Cert := .win [5] [6, 7, 8, 9] [10] [0, 2, 3, 4, 15]
private def w445 : Cert := .win [5, 6] [7, 8, 9] [10] [0, 2, 3, 4, 15]
private def w446 : Cert := .win [5, 6, 7] [8, 9] [10] [0, 2, 3, 4, 15]
private def w447 : Cert := .win [] [5, 6, 7, 8, 9, 11, 1, 3] [10] [0, 2, 4, 15]
private def w448 : Cert := .win [5] [6, 7, 8, 9, 12] [10] [0, 2, 3, 4, 15]
private def w449 : Cert := .win [5, 6, 7] [8, 9, 13] [10] [0, 2, 3, 4, 15]
private def w450 : Cert := .win [5, 6, 7, 8] [9, 14] [10] [0, 2, 3, 4, 15]
private def w451 : Cert := .win [] [5, 6, 7, 8, 9, 16, 1, 3] [10] [0, 2, 4, 15]
private def w452 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 2, 3, 4, 16]
private def w453 : Cert := .win [] [5, 7, 13, 9, 15, 0, 3] [] [10, 16, 1, 2, 4, 6, 8, 14]
private def w454 : Cert := .win [] [5, 7, 13, 9, 15, 0, 4] [] [10, 16, 1, 2, 6, 8, 14]
private def w455 : Cert := .win [] [5, 7, 13, 9, 15, 0] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w456 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 1, 2, 3, 4]
private def w457 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11] [1, 2, 3, 4]
private def w458 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11, 1] [2, 3, 4]
private def w459 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11, 1, 2] [3, 4]
private def w460 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 7, 13]
private def w461 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 7, 13]
private def w462 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 11, 1] [2, 3, 4, 7, 13]
private def w463 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 11, 1, 2] [3, 4, 7, 13]
private def w464 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 11, 1, 2, 3] [4, 7, 13]
private def w465 : Cert := .win [] [5, 7, 13] [] [10, 0, 6, 8, 9]
private def w466 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 1, 2, 3]
private def w467 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11] [1, 2, 3]
private def w468 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11, 1] [2, 3]
private def w469 : Cert := .win [] [5, 1, 2, 3] [] [10, 0, 6, 7, 8, 9]
private def w470 : Cert := .win [] [5, 2, 3] [] [10, 0, 6, 7, 8, 9]
private def w471 : Cert := .win [] [5, 3] [] [10, 0, 6, 7, 8, 9]
private def w472 : Cert := .win [] [5, 4] [] [10, 0, 6, 7, 8, 9]
private def w473 : Cert := .win [5] [6, 8, 14, 0] [] [10, 16, 1, 2, 3, 4, 7, 13, 9]
private def w474 : Cert := .win [] [5, 6, 8, 14, 3] [] [10, 0, 11, 1, 2, 4, 7, 13, 9]
private def w475 : Cert := .win [] [5, 6, 8, 14, 4] [] [10, 0, 11, 1, 2, 3, 7, 13, 9]
private def w476 : Cert := .win [] [5, 6, 8, 14] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w477 : Cert := .win [5] [6, 8, 14] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w478 : Cert := .win [5] [6, 0] [] [10, 16, 1, 2, 3, 4, 7, 8, 9]
private def w479 : Cert := .win [] [5, 6, 3] [] [10, 0, 11, 1, 2, 4, 7, 8, 9]
private def w480 : Cert := .win [] [5, 6, 4] [] [10, 0, 11, 1, 2, 3, 7, 8, 9]
private def w481 : Cert := .win [] [5, 6] [] [10, 0, 11, 1, 2, 3, 4, 7, 8, 9]
private def w482 : Cert := .win [5] [6, 9, 15] [10, 0, 11, 1, 2, 3, 4] [7, 8, 14]
private def w483 : Cert := .win [5] [7, 8, 14] [] [10, 0, 6]
private def w484 : Cert := .win [5] [6, 12] [] [10, 0, 11, 1, 2, 3, 4, 7, 8, 9]
private def w485 : Cert := .win [5] [6, 13] [] [10, 0, 11, 1, 2, 3, 4, 7, 8, 9]
private def w486 : Cert := .win [5] [6, 8, 0] [] [10, 16, 1, 2, 3, 4, 7, 13, 9]
private def w487 : Cert := .win [] [5, 6, 8, 3] [] [10, 0, 11, 1, 2, 4, 7, 13, 9]
private def w488 : Cert := .win [] [5, 6, 8, 4] [] [10, 0, 11, 1, 2, 3, 7, 13, 9]
private def w489 : Cert := .win [] [5, 6, 8] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w490 : Cert := .win [5] [6, 8] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w491 : Cert := .win [5] [6, 14, 9, 15] [10, 0, 11, 1, 2, 3, 4] [7, 8]
private def w492 : Cert := .win [5] [6, 14, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 7, 8]
private def w493 : Cert := .win [5] [6, 8, 12] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w494 : Cert := .win [5] [6, 14, 9, 15] [10, 0, 11, 1, 2, 3, 4, 7] [8, 13]
private def w495 : Cert := .win [5] [6, 8, 15] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w496 : Cert := .win [5] [6, 15] [] [10, 0, 11, 1, 2, 3, 4, 7, 8, 9]
private def w497 : Cert := .win [5, 6] [8, 14] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w498 : Cert := .win [5] [6, 8, 14, 12] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w499 : Cert := .win [5] [6, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 7, 8, 14]
private def w500 : Cert := .win [5, 7] [8, 14, 13] [] [10, 0, 6]
private def w501 : Cert := .win [5] [6, 14, 13] [] [10, 0, 11, 1, 2, 3, 4, 7, 8, 9]
private def w502 : Cert := .win [5] [6, 8, 14, 15] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 9]
private def w503 : Cert := .win [] [5, 11, 1, 2, 3] [] [10, 0, 6, 7, 8, 9]
private def w504 : Cert := .win [] [5, 12, 1, 2, 3] [] [10, 0, 6, 7, 8, 9]
private def w505 : Cert := .win [] [5, 16, 1, 2, 3] [] [10, 0, 6, 7, 8, 9]
private def w506 : Cert := .win [5] [6, 7, 13] [] [10, 0, 11, 1, 2, 3, 8, 9]
private def w507 : Cert := .win [5] [6, 7, 13] [] [10, 0, 11, 1, 2, 3, 9]
private def w508 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 1, 2, 3]
private def w509 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [11, 1, 2, 3]
private def w510 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11] [1, 2, 3, 12]
private def w511 : Cert := .win [5] [6, 7, 0] [] [10, 16, 1, 2, 3, 13, 8, 9]
private def w512 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 7]
private def w513 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 11, 1, 2] [3, 4, 7]
private def w514 : Cert := .win [] [5, 6, 7, 4] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w515 : Cert := .win [] [5, 6, 7] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w516 : Cert := .win [5] [6, 7] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w517 : Cert := .win [5] [6, 7, 9, 15] [] [10, 0, 11, 1, 2, 3, 13, 8, 14]
private def w518 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 7]
private def w519 : Cert := .win [5] [6, 7, 12] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w520 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 7, 14]
private def w521 : Cert := .win [5] [6, 7, 15] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w522 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 7, 16]
private def w523 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 14]
private def w524 : Cert := .win [5] [6, 7, 13] [10] [0, 11, 1, 2, 3, 15]
private def w525 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 1, 2, 3, 16]
private def w526 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 11, 1, 2, 3, 4] [7, 13]
private def w527 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 7, 13]
private def w528 : Cert := .win [5] [6, 8, 9, 15] [10, 0] [11, 1, 2, 3, 4, 7, 13]
private def w529 : Cert := .win [5] [6, 8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 7, 13, 12]
private def w530 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 7, 13, 14]
private def w531 : Cert := .win [5] [6, 8, 9, 0] [] [10, 16, 1, 2, 3, 4, 7, 13, 15]
private def w532 : Cert := .win [] [5, 6, 8, 9, 3] [10] [0, 11, 1, 2, 4, 7, 13, 15]
private def w533 : Cert := .win [] [5, 7, 13, 9, 4] [] [10, 0, 6, 8, 14]
private def w534 : Cert := .win [] [5, 6, 8, 9] [10] [0, 11, 1, 2, 3, 4, 7, 13, 15]
private def w535 : Cert := .win [5] [6, 8, 9] [10] [0, 11, 1, 2, 3, 4, 7, 13, 15]
private def w536 : Cert := .win [5] [7, 13, 9] [] [10, 0, 6, 8, 14]
private def w537 : Cert := .win [5, 6] [8, 9] [10] [0, 11, 1, 2, 3, 4, 7, 13, 15]
private def w538 : Cert := .win [5] [6, 8, 9, 12] [10] [0, 11, 1, 2, 3, 4, 7, 13, 15]
private def w539 : Cert := .win [5, 7] [13, 9] [] [10, 0, 6, 8, 14]
private def w540 : Cert := .win [5, 6, 8] [9, 14] [10] [0, 11, 1, 2, 3, 4, 7, 13, 15]
private def w541 : Cert := .win [5] [6, 8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 7, 13, 16]
private def w542 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 8, 14]
private def w543 : Cert := .win [5] [6, 7, 8, 14, 0] [] [10, 16, 1, 2, 3, 4, 9]
private def w544 : Cert := .win [] [5, 6, 7, 8, 14, 3] [] [10, 0, 11, 1, 2, 4, 9]
private def w545 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 11, 1, 2, 3, 8, 14]
private def w546 : Cert := .win [] [5, 6, 7, 8, 14, 4] [] [10, 0, 11, 1, 2, 3, 9]
private def w547 : Cert := .win [] [5, 6, 7, 8, 14, 4] [] [10, 0, 11, 1, 2, 3, 13, 9]
private def w548 : Cert := .win [] [5, 6, 7, 8, 14, 4] [10] [0, 11, 1, 2, 3, 15]
private def w549 : Cert := .win [] [5, 6, 7, 8, 14] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w550 : Cert := .win [5] [6, 7, 8, 14] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w551 : Cert := .win [5, 6] [7, 8, 14] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w552 : Cert := .win [5, 6, 7] [8, 14] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w553 : Cert := .win [5] [6, 7, 8, 14, 12] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w554 : Cert := .win [5, 6, 7] [8, 14, 13] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w555 : Cert := .win [5] [6, 7, 8, 14, 15] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w556 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4]
private def w557 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [11, 1, 2, 3, 4]
private def w558 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 12]
private def w559 : Cert := .win [5] [6, 7, 0] [] [10, 16, 1, 2, 3, 4, 13, 8, 9]
private def w560 : Cert := .win [] [5, 6, 7, 3] [] [10, 0, 11, 1, 2, 4, 13, 8, 9]
private def w561 : Cert := .win [] [5, 7, 4] [] [10, 0, 6, 8, 9]
private def w562 : Cert := .win [] [5, 6, 7] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 9]
private def w563 : Cert := .win [5] [6, 7] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 9]
private def w564 : Cert := .win [5] [6, 7, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 14]
private def w565 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 13]
private def w566 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 13]
private def w567 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11, 1] [2, 3, 4, 13]
private def w568 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11, 1, 2] [3, 4, 13]
private def w569 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11, 1, 2, 3] [4, 13]
private def w570 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 7]
private def w571 : Cert := .win [5] [6, 0] [] [10, 16, 1, 2, 3, 4, 13, 8, 9]
private def w572 : Cert := .win [] [5, 6, 3] [] [10, 0, 11, 1, 2, 4, 13, 8, 9]
private def w573 : Cert := .win [] [5, 6, 4] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w574 : Cert := .win [] [5, 6] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 9]
private def w575 : Cert := .win [5] [6, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 14]
private def w576 : Cert := .win [5] [6, 12] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 9]
private def w577 : Cert := .win [5] [6, 15] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 9]
private def w578 : Cert := .win [5] [6, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 13, 7]
private def w579 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 13]
private def w580 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [11, 1, 2, 3, 4, 13]
private def w581 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 13, 12]
private def w582 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 13, 14]
private def w583 : Cert := .win [5] [6, 7, 8, 9, 0] [] [10, 16, 1, 2, 3, 4, 13, 15]
private def w584 : Cert := .win [] [5, 6, 7, 8, 9, 3] [10] [0, 11, 1, 2, 4, 13, 15]
private def w585 : Cert := .win [] [5, 6, 7, 8, 9] [10] [0, 11, 1, 2, 3, 4, 13, 15]
private def w586 : Cert := .win [5] [6, 7, 8, 9] [10] [0, 11, 1, 2, 3, 4, 13, 15]
private def w587 : Cert := .win [5, 6] [7, 8, 9] [10] [0, 11, 1, 2, 3, 4, 13, 15]
private def w588 : Cert := .win [5, 6, 7] [8, 9] [10] [0, 11, 1, 2, 3, 4, 13, 15]
private def w589 : Cert := .win [5] [6, 7, 8, 9, 12] [10] [0, 11, 1, 2, 3, 4, 13, 15]
private def w590 : Cert := .win [5, 6, 7, 8] [9, 14] [10] [0, 11, 1, 2, 3, 4, 13, 15]
private def w591 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 13, 16]
private def w592 : Cert := .win [5] [6, 7, 12] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 9]
private def w593 : Cert := .win [5] [6, 7, 8, 0] [] [10, 16, 1, 2, 3, 4, 13, 9]
private def w594 : Cert := .win [] [5, 6, 7, 8, 3] [] [10, 0, 11, 1, 2, 4, 13, 9]
private def w595 : Cert := .win [5] [6, 7, 14, 9, 15] [10, 0, 11, 1, 2, 3] [4, 13, 8]
private def w596 : Cert := .win [] [5, 6, 7, 8] [] [10, 0, 11, 1, 2, 3, 4, 13, 9]
private def w597 : Cert := .win [5] [6, 7, 8] [] [10, 0, 11, 1, 2, 3, 4, 13, 9]
private def w598 : Cert := .win [5, 6] [7, 8] [] [10, 0, 11, 1, 2, 3, 4, 13, 9]
private def w599 : Cert := .win [5] [6, 7, 14, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 13, 8]
private def w600 : Cert := .win [5] [6, 7, 8, 12] [] [10, 0, 11, 1, 2, 3, 4, 13, 9]
private def w601 : Cert := .win [5] [6, 7, 14, 9, 15] [10, 0, 11, 1, 2, 3, 4] [13, 8]
private def w602 : Cert := .win [5] [6, 7, 8, 15] [] [10, 0, 11, 1, 2, 3, 4, 13, 9]
private def w603 : Cert := .win [5] [6, 7, 15] [] [10, 0, 11, 1, 2, 3, 4, 13, 8, 9]
private def w604 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 14]
private def w605 : Cert := .win [5] [6, 7, 8, 9, 0] [] [10, 16, 1, 2, 3, 4, 15]
private def w606 : Cert := .win [] [5, 6, 7, 8, 9, 3] [10] [0, 11, 1, 2, 4, 15]
private def w607 : Cert := .win [] [5, 6, 7, 8, 9] [10] [0, 11, 1, 2, 3, 4, 15]
private def w608 : Cert := .win [5] [6, 7, 8, 9] [10] [0, 11, 1, 2, 3, 4, 15]
private def w609 : Cert := .win [5, 6] [7, 8, 9] [10] [0, 11, 1, 2, 3, 4, 15]
private def w610 : Cert := .win [5, 6, 7] [8, 9] [10] [0, 11, 1, 2, 3, 4, 15]
private def w611 : Cert := .win [5] [6, 7, 8, 9, 12] [10] [0, 11, 1, 2, 3, 4, 15]
private def w612 : Cert := .win [5, 6, 7] [8, 9, 13] [10] [0, 11, 1, 2, 3, 4, 15]
private def w613 : Cert := .win [5, 6, 7, 8] [9, 14] [10] [0, 11, 1, 2, 3, 4, 15]
private def w614 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 16]
private def w615 : Cert := .win [5] [7, 13, 9, 15, 0] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w616 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 8, 14]
private def w617 : Cert := .win [5, 7, 13] [9, 15, 0] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w618 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0]
private def w619 : Cert := .win [5, 7] [13, 9, 15, 0] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w620 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 14]
private def w621 : Cert := .win [5, 7, 13, 9] [15, 0] [] [10, 16, 1, 2, 3, 4, 6, 8, 14]
private def w622 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 16]
private def w623 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 11, 12, 8, 14]
private def w624 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 12]
private def w625 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [11, 12]
private def w626 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 12, 14]
private def w627 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 12, 16]
private def w628 : Cert := .win [5] [6, 7, 13, 9, 15] [] [10, 0, 11, 1, 2, 8, 14]
private def w629 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 1, 2]
private def w630 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0] [11, 1, 2]
private def w631 : Cert := .win [5] [6, 7, 8, 9, 15] [10, 0, 11] [1, 2, 12]
private def w632 : Cert := .win [5] [6, 7, 8, 9, 15] [] [10, 0, 11, 1, 2, 14]
private def w633 : Cert := .win [5] [6, 7, 8, 9, 15] [10] [0, 11, 1, 2, 16]
private def w634 : Cert := .win [5] [7, 13, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 6, 8, 14]
private def w635 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 1, 2]
private def w636 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11] [1, 2]
private def w637 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 12]
private def w638 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3]
private def w639 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3]
private def w640 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11, 1] [2, 3]
private def w641 : Cert := .win [5] [6, 0, 11, 2] [] [10, 16, 1, 3, 7, 8, 9]
private def w642 : Cert := .win [5, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 6]
private def w643 : Cert := .win [5] [6, 2] [] [10, 0, 11, 1, 3, 7, 8, 9]
private def w644 : Cert := .win [5, 7] [8, 9, 15] [10, 0, 11, 1, 2] [3, 4, 6]
private def w645 : Cert := .win [] [5, 6] [] [10, 0, 11, 1, 2, 3, 7, 8, 9]
private def w646 : Cert := .win [5] [6, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 7, 8, 14]
private def w647 : Cert := .win [5, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 6]
private def w648 : Cert := .win [5] [6, 11, 2] [] [10, 0, 12, 1, 3, 7, 8, 9]
private def w649 : Cert := .win [5] [6, 12] [] [10, 0, 11, 1, 2, 3, 7, 8, 9]
private def w650 : Cert := .win [5] [6, 13, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 7, 8, 14]
private def w651 : Cert := .win [5, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 6, 14]
private def w652 : Cert := .win [5] [6, 15, 0, 11, 2] [] [10, 16, 1, 3, 7, 8, 9]
private def w653 : Cert := .win [5, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 6, 16]
private def w654 : Cert := .win [5] [6, 7, 13, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 8, 14]
private def w655 : Cert := .win [5] [6, 0, 11, 2] [] [10, 16, 1, 3, 9]
private def w656 : Cert := .win [5] [6, 2] [] [10, 0, 11, 1, 3, 9]
private def w657 : Cert := .win [] [5, 6, 4] [] [10, 0, 11, 1, 2, 3, 9]
private def w658 : Cert := .win [] [5, 6] [] [10, 0, 11, 1, 2, 3, 9]
private def w659 : Cert := .win [5] [6, 7, 8, 14, 0, 11, 2] [] [10, 16, 1, 3, 9]
private def w660 : Cert := .win [] [5, 7, 8, 14, 1, 2, 3] [] [10, 0, 11, 12, 6, 9]
private def w661 : Cert := .win [5] [6, 7, 8, 14, 2] [] [10, 0, 11, 1, 3, 9]
private def w662 : Cert := .win [] [5, 7, 8, 14, 3] [] [10, 0, 11, 1, 2, 4, 6, 9]
private def w663 : Cert := .win [] [5, 6, 7, 8, 14] [] [10, 0, 11, 1, 2, 3, 9]
private def w664 : Cert := .win [5] [6, 7, 8, 14] [] [10, 0, 11, 1, 2, 3, 9]
private def w665 : Cert := .win [5, 6] [7, 8, 14] [] [10, 0, 11, 1, 2, 3, 9]
private def w666 : Cert := .win [5, 6, 7] [8, 14] [] [10, 0, 11, 1, 2, 3, 9]
private def w667 : Cert := .win [5] [6, 7, 8, 14, 11, 2] [] [10, 0, 12, 1, 3, 9]
private def w668 : Cert := .win [5] [6, 7, 8, 14, 12] [] [10, 0, 11, 1, 2, 3, 9]
private def w669 : Cert := .win [5, 6, 7] [8, 14, 13] [] [10, 0, 11, 1, 2, 3, 9]
private def w670 : Cert := .win [5, 6, 7] [8, 14, 15] [] [10, 0, 11, 1, 2, 3, 9]
private def w671 : Cert := .win [] [5, 7, 8, 14, 16, 1, 2, 3] [] [10, 0, 11, 12, 6, 9]
private def w672 : Cert := .win [5] [6, 11, 2] [] [10, 0, 12, 1, 3, 9]
private def w673 : Cert := .win [5] [6, 12] [] [10, 0, 11, 1, 2, 3, 9]
private def w674 : Cert := .win [5] [6, 7, 13, 0, 11, 2] [] [10, 16, 1, 3, 9]
private def w675 : Cert := .win [5, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 6, 13]
private def w676 : Cert := .win [5] [6, 7, 13, 2] [] [10, 0, 11, 1, 3, 9]
private def w677 : Cert := .win [5, 7] [8, 9, 15] [10, 0, 11, 1, 2] [3, 4, 6, 13]
private def w678 : Cert := .win [] [5, 6, 7, 13, 4] [] [10, 0, 11, 1, 2, 3, 9]
private def w679 : Cert := .win [] [5, 6, 7, 13] [] [10, 0, 11, 1, 2, 3, 9]
private def w680 : Cert := .win [5, 6] [7, 13] [] [10, 0, 11, 1, 2, 3, 9]
private def w681 : Cert := .win [5, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 6, 13]
private def w682 : Cert := .win [5] [6, 7, 13, 11, 2] [] [10, 0, 12, 1, 3, 9]
private def w683 : Cert := .win [5] [6, 7, 13, 12] [] [10, 0, 11, 1, 2, 3, 9]
private def w684 : Cert := .win [5, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 6, 13, 14]
private def w685 : Cert := .win [5] [6, 7, 13, 15, 0, 11, 2] [] [10, 16, 1, 3, 9]
private def w686 : Cert := .win [5, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 6, 13, 16]
private def w687 : Cert := .win [5] [6, 15, 0, 11, 2] [] [10, 16, 1, 3, 9]
private def w688 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3]
private def w689 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0] [11, 1, 2, 3]
private def w690 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 12]
private def w691 : Cert := .win [5] [6, 0, 11, 2] [] [10, 16, 1, 3, 13, 8, 9]
private def w692 : Cert := .win [5] [6, 2] [] [10, 0, 11, 1, 3, 13, 8, 9]
private def w693 : Cert := .win [] [5, 6] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w694 : Cert := .win [5] [6, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 13, 8, 14]
private def w695 : Cert := .win [5] [6, 11, 2] [] [10, 0, 12, 1, 3, 13, 8, 9]
private def w696 : Cert := .win [5] [6, 12] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w697 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 13]
private def w698 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 13]
private def w699 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11, 1] [2, 3, 13]
private def w700 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11, 1, 2] [3, 13]
private def w701 : Cert := .win [5, 7] [8, 9, 15] [10, 0, 11, 1, 2, 3] [4, 6, 13]
private def w702 : Cert := .win [] [5, 7, 13] [] [10, 0, 11, 1, 2, 3, 4, 6, 8, 9]
private def w703 : Cert := .win [5, 7] [8, 9, 15] [10, 0, 11, 1, 2, 3, 4] [6, 13]
private def w704 : Cert := .win [5, 6] [8, 9, 15] [10, 0, 11, 1, 2, 3] [13, 7]
private def w705 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 13]
private def w706 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0] [11, 1, 2, 3, 13]
private def w707 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 13, 12]
private def w708 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 13, 14]
private def w709 : Cert := .win [5] [6, 7, 8, 9, 0, 11, 2] [] [10, 16, 1, 3, 13, 15]
private def w710 : Cert := .win [] [5, 7, 8, 9, 1, 2, 3] [10] [0, 11, 12, 6, 13, 15]
private def w711 : Cert := .win [5] [6, 7, 8, 9, 2] [10] [0, 11, 1, 3, 13, 15]
private def w712 : Cert := .win [] [5, 7, 8, 9, 3] [10] [0, 11, 1, 2, 4, 6, 13, 15]
private def w713 : Cert := .win [] [5, 6, 7, 8, 9, 4] [10] [0, 11, 1, 2, 3, 13, 15]
private def w714 : Cert := .win [] [5, 6, 7, 8, 9] [10] [0, 11, 1, 2, 3, 13, 15]
private def w715 : Cert := .win [5] [6, 7, 8, 9] [10] [0, 11, 1, 2, 3, 13, 15]
private def w716 : Cert := .win [5, 6] [7, 8, 9] [10] [0, 11, 1, 2, 3, 13, 15]
private def w717 : Cert := .win [5, 6, 7] [8, 9] [10] [0, 11, 1, 2, 3, 13, 15]
private def w718 : Cert := .win [5] [6, 7, 8, 9, 11, 2] [10] [0, 12, 1, 3, 13, 15]
private def w719 : Cert := .win [5] [6, 7, 8, 9, 12] [10] [0, 11, 1, 2, 3, 13, 15]
private def w720 : Cert := .win [5, 7] [13, 9] [] [10, 0, 11, 1, 2, 3, 4, 6, 8, 14]
private def w721 : Cert := .win [5, 6, 7, 8] [9, 14] [10] [0, 11, 1, 2, 3, 13, 15]
private def w722 : Cert := .win [] [5, 7, 8, 9, 16, 1, 2, 3] [10] [0, 11, 12, 6, 13, 15]
private def w723 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 13, 16]
private def w724 : Cert := .win [5] [6, 15, 0, 11, 2] [] [10, 16, 1, 3, 13, 8, 9]
private def w725 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 14]
private def w726 : Cert := .win [5] [6, 7, 8, 9, 0, 11, 2] [] [10, 16, 1, 3, 15]
private def w727 : Cert := .win [] [5, 7, 13, 9, 1, 2, 3] [] [10, 0, 11, 12, 6, 8, 14]
private def w728 : Cert := .win [5] [6, 7, 8, 9, 2] [10] [0, 11, 1, 3, 15]
private def w729 : Cert := .win [] [5, 7, 13, 9, 3] [] [10, 0, 11, 1, 2, 4, 6, 8, 14]
private def w730 : Cert := .win [] [5, 6, 7, 8, 9, 4] [10] [0, 11, 1, 2, 3, 15]
private def w731 : Cert := .win [] [5, 6, 7, 8, 9] [10] [0, 11, 1, 2, 3, 15]
private def w732 : Cert := .win [5] [6, 7, 8, 9] [10] [0, 11, 1, 2, 3, 15]
private def w733 : Cert := .win [5, 6] [7, 8, 9] [10] [0, 11, 1, 2, 3, 15]
private def w734 : Cert := .win [5, 6, 7] [8, 9] [10] [0, 11, 1, 2, 3, 15]
private def w735 : Cert := .win [5] [6, 7, 8, 9, 11, 2] [10] [0, 12, 1, 3, 15]
private def w736 : Cert := .win [5] [6, 7, 8, 9, 12] [10] [0, 11, 1, 2, 3, 15]
private def w737 : Cert := .win [5, 6, 7] [8, 9, 13] [10] [0, 11, 1, 2, 3, 15]
private def w738 : Cert := .win [5, 6, 7, 8] [9, 14] [10] [0, 11, 1, 2, 3, 15]
private def w739 : Cert := .win [] [5, 7, 13, 9, 16, 1, 2, 3] [] [10, 0, 11, 12, 6, 8, 14]
private def w740 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 16]
private def w741 : Cert := .win [5, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 6]
private def w742 : Cert := .win [5] [6, 1, 2] [] [10, 0, 11, 12, 8, 9]
private def w743 : Cert := .win [5] [6, 2] [] [10, 0, 11, 12, 8, 9]
private def w744 : Cert := .win [] [5, 6, 3] [] [10, 0, 11, 12, 8, 9]
private def w745 : Cert := .win [] [5, 6, 4] [] [10, 0, 11, 12, 8, 9]
private def w746 : Cert := .win [] [5, 6] [] [10, 0, 11, 12, 8, 9]
private def w747 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 4]
private def w748 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 4]
private def w749 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11, 1] [2, 3, 4]
private def w750 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11, 1, 2] [3, 4]
private def w751 : Cert := .win [5] [6, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 7, 8, 14]
private def w752 : Cert := .win [5] [6, 7, 13, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 8, 14]
private def w753 : Cert := .win [] [5, 7, 8, 14, 4] [] [10, 0, 11, 1, 2, 6, 9]
private def w754 : Cert := .win [5, 6, 7] [8, 14, 12] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w755 : Cert := .win [5, 6, 7] [8, 14, 15] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w756 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4]
private def w757 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0] [11, 1, 2, 3, 4]
private def w758 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 12]
private def w759 : Cert := .win [5] [6, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 13, 8, 14]
private def w760 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 14]
private def w761 : Cert := .win [] [5, 6, 7, 13, 9, 4] [] [10, 0, 11, 12, 8, 14]
private def w762 : Cert := .win [5, 6, 7] [8, 9, 12] [10] [0, 11, 1, 2, 3, 4, 15]
private def w763 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 16]
private def w764 : Cert := .win [5] [6, 11, 1, 2] [] [10, 0, 12, 8, 9]
private def w765 : Cert := .win [5, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 6, 12]
private def w766 : Cert := .win [5, 7] [8, 9, 15] [10] [0, 11, 1, 2, 3, 4, 6, 13]
private def w767 : Cert := .win [5] [6, 7, 13, 1, 2] [] [10, 0, 11, 12, 8, 9]
private def w768 : Cert := .win [5] [6, 7, 13, 2] [] [10, 0, 11, 12, 8, 9]
private def w769 : Cert := .win [] [5, 6, 7, 13, 3] [] [10, 0, 11, 12, 8, 9]
private def w770 : Cert := .win [] [5, 6, 7, 13, 4] [] [10, 0, 11, 12, 8, 9]
private def w771 : Cert := .win [] [5, 6, 7, 13] [] [10, 0, 11, 12, 8, 9]
private def w772 : Cert := .win [5] [6, 7, 13] [] [10, 0, 11, 12, 8, 9]
private def w773 : Cert := .win [5, 6] [7, 13] [] [10, 0, 11, 12, 8, 9]
private def w774 : Cert := .win [5] [6, 7, 13, 11, 1, 2] [] [10, 0, 12, 8, 9]
private def w775 : Cert := .win [5, 7] [8, 9, 15] [10, 0, 11] [1, 2, 3, 4, 6, 13, 12]
private def w776 : Cert := .win [5, 7] [8, 9, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 13, 15]
private def w777 : Cert := .win [5] [6, 7, 13, 9, 1, 2] [] [10, 0, 11, 12, 8, 14]
private def w778 : Cert := .win [5] [6, 7, 13, 9, 2] [] [10, 0, 11, 12, 8, 14]
private def w779 : Cert := .win [] [5, 6, 7, 13, 9, 3] [] [10, 0, 11, 12, 8, 14]
private def w780 : Cert := .win [] [5, 6, 7, 13, 9] [] [10, 0, 11, 12, 8, 14]
private def w781 : Cert := .win [5] [6, 7, 13, 9] [] [10, 0, 11, 12, 8, 14]
private def w782 : Cert := .win [5, 6] [7, 13, 9] [] [10, 0, 11, 12, 8, 14]
private def w783 : Cert := .win [5, 7] [8, 9] [10] [0, 11, 1, 2, 3, 4, 6, 13, 15]
private def w784 : Cert := .win [5] [6, 7, 13, 9, 11, 1, 2] [] [10, 0, 12, 8, 14]
private def w785 : Cert := .win [5, 7] [8, 9, 12] [10] [0, 11, 1, 2, 3, 4, 6, 13, 15]
private def w786 : Cert := .win [5, 6, 7] [13, 9] [] [10, 0, 11, 12, 8, 14]
private def w787 : Cert := .win [5, 7, 8] [9, 14] [10] [0, 11, 1, 2, 3, 4, 6, 13, 15]
private def w788 : Cert := .win [5] [6, 7, 13, 9, 16, 1, 2] [] [10, 0, 11, 12, 8, 14]
private def w789 : Cert := .win [5] [6, 7, 13, 16, 1, 2] [] [10, 0, 11, 12, 8, 9]
private def w790 : Cert := .win [5, 7] [8, 9, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 15]
private def w791 : Cert := .win [5, 7] [8, 9] [10] [0, 11, 1, 2, 3, 4, 6, 15]
private def w792 : Cert := .win [5, 7] [8, 9, 12] [10] [0, 11, 1, 2, 3, 4, 6, 15]
private def w793 : Cert := .win [5, 7, 8] [9, 14] [10] [0, 11, 1, 2, 3, 4, 6, 15]
private def w794 : Cert := .win [5] [6, 16, 1, 2] [] [10, 0, 11, 12, 8, 9]
private def w795 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 12]
private def w796 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0] [11, 12]
private def w797 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 12, 14]
private def w798 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 12, 16]
private def w799 : Cert := .win [] [5, 6, 7, 13, 9, 15, 0, 11, 12, 3] [] [10, 16, 1, 2, 8, 14]
private def w800 : Cert := .win [] [5, 6, 7, 13, 9, 15, 0, 11, 12, 4] [] [10, 16, 1, 2, 8, 14]
private def w801 : Cert := .win [] [5, 6, 7, 13, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 8, 14]
private def w802 : Cert := .win [5] [6, 7, 13, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 8, 14]
private def w803 : Cert := .win [5, 6] [7, 13, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 8, 14]
private def w804 : Cert := .win [] [5, 6, 1, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w805 : Cert := .win [] [5, 6, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w806 : Cert := .win [] [5, 6, 3] [] [10, 0, 11, 1, 2, 8, 9]
private def w807 : Cert := .win [] [5, 6, 4] [] [10, 0, 11, 1, 2, 8, 9]
private def w808 : Cert := .win [] [5, 6] [] [10, 0, 11, 1, 2, 8, 9]
private def w809 : Cert := .win [] [5, 6, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 7, 8, 14]
private def w810 : Cert := .win [] [5, 6, 7, 13, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 8, 14]
private def w811 : Cert := .win [5, 6, 7] [8, 14, 0, 11, 2] [] [10, 16, 1, 3, 9]
private def w812 : Cert := .win [] [5, 7, 8, 14, 1, 3] [] [10, 0, 11, 2, 4, 6, 9]
private def w813 : Cert := .win [5, 6, 7] [8, 14, 2] [] [10, 0, 11, 1, 3, 9]
private def w814 : Cert := .win [5, 6, 7] [8, 14, 11, 2] [] [10, 0, 12, 1, 3, 9]
private def w815 : Cert := .win [5, 6, 7] [8, 14, 12] [] [10, 0, 11, 1, 2, 3, 9]
private def w816 : Cert := .win [] [5, 7, 8, 14, 16, 1, 3] [] [10, 0, 11, 2, 4, 6, 9]
private def w817 : Cert := .win [] [5, 6, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 13, 8, 14]
private def w818 : Cert := .win [5, 6, 7] [8, 9, 0, 11, 2] [] [10, 16, 1, 3, 15]
private def w819 : Cert := .win [] [5, 6, 7, 13, 9, 1, 2, 3] [] [10, 0, 11, 12, 8, 14]
private def w820 : Cert := .win [5, 6, 7] [8, 9, 2] [10] [0, 11, 1, 3, 15]
private def w821 : Cert := .win [] [5, 6, 7, 13, 9, 3] [] [10, 0, 11, 1, 2, 8, 14]
private def w822 : Cert := .win [5, 6, 7] [8, 9, 11, 2] [10] [0, 12, 1, 3, 15]
private def w823 : Cert := .win [5, 6, 7] [8, 9, 12] [10] [0, 11, 1, 2, 3, 15]
private def w824 : Cert := .win [] [5, 6, 7, 13, 9, 16, 1, 2, 3] [] [10, 0, 11, 12, 8, 14]
private def w825 : Cert := .win [] [5, 6, 11, 1, 2, 3] [] [10, 0, 12, 8, 9]
private def w826 : Cert := .win [] [5, 6, 12, 1, 3] [] [10, 0, 11, 2, 8, 9]
private def w827 : Cert := .win [] [5, 6, 7, 13, 1, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w828 : Cert := .win [] [5, 6, 7, 13, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w829 : Cert := .win [] [5, 6, 7, 13, 3] [] [10, 0, 11, 1, 2, 8, 9]
private def w830 : Cert := .win [] [5, 6, 7, 13, 4] [] [10, 0, 11, 1, 2, 8, 9]
private def w831 : Cert := .win [] [5, 6, 7, 13] [] [10, 0, 11, 1, 2, 8, 9]
private def w832 : Cert := .win [5] [6, 7, 13] [] [10, 0, 11, 1, 2, 8, 9]
private def w833 : Cert := .win [5, 6] [7, 13] [] [10, 0, 11, 1, 2, 8, 9]
private def w834 : Cert := .win [] [5, 6, 7, 13, 11, 1, 2, 3] [] [10, 0, 12, 8, 9]
private def w835 : Cert := .win [] [5, 6, 7, 13, 12, 1, 3] [] [10, 0, 11, 2, 8, 9]
private def w836 : Cert := .win [5, 7] [8, 9, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 13, 15]
private def w837 : Cert := .win [] [5, 6, 7, 13, 9, 2, 3] [] [10, 0, 11, 12, 8, 14]
private def w838 : Cert := .win [] [5, 6, 7, 13, 9, 4] [] [10, 0, 11, 1, 2, 8, 14]
private def w839 : Cert := .win [] [5, 6, 7, 13, 9] [] [10, 0, 11, 1, 2, 8, 14]
private def w840 : Cert := .win [5] [6, 7, 13, 9] [] [10, 0, 11, 1, 2, 8, 14]
private def w841 : Cert := .win [5, 6] [7, 13, 9] [] [10, 0, 11, 1, 2, 8, 14]
private def w842 : Cert := .win [] [5, 6, 7, 13, 9, 11, 1, 2, 3] [] [10, 0, 12, 8, 14]
private def w843 : Cert := .win [] [5, 6, 7, 13, 9, 12, 1, 3] [] [10, 0, 11, 2, 8, 14]
private def w844 : Cert := .win [5, 6, 7] [13, 9] [] [10, 0, 11, 1, 2, 8, 14]
private def w845 : Cert := .win [] [5, 6, 7, 13, 16, 1, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w846 : Cert := .win [5, 7] [8, 9, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 15]
private def w847 : Cert := .win [] [5, 6, 16, 1, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w848 : Cert := .win [5, 6, 7, 13] [9, 15, 0, 11, 12] [] [10, 16, 1, 2, 8, 14]
private def w849 : Cert := .win [5, 6, 7] [13, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 8, 14]
private def w850 : Cert := .win [5, 6, 7, 13, 9] [15, 0, 11, 12] [] [10, 16, 1, 2, 8, 14]
private def w851 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 1, 2]
private def w852 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0] [11, 1, 2]
private def w853 : Cert := .win [5, 6, 7] [8, 9, 15] [10, 0, 11] [1, 2, 12]
private def w854 : Cert := .win [5, 6, 7] [8, 9, 15] [] [10, 0, 11, 1, 2, 14]
private def w855 : Cert := .win [5, 6, 7] [8, 9, 15] [10] [0, 11, 1, 2, 16]
private def w856 : Cert := .win [5, 7, 13] [9, 15] [] [10, 0, 11, 1, 2, 3, 4, 6, 8, 14]
private def w857 : Cert := .win [] [5, 7, 13, 9, 15, 11, 1, 3] [] [10, 0, 12, 2, 4, 6, 8, 14]
private def w858 : Cert := .win [] [5, 7, 13, 9, 15, 12, 1, 3] [] [10, 0, 11, 2, 4, 6, 8, 14]
private def w859 : Cert := .win [5, 7] [13, 9, 15] [] [10, 0, 11, 1, 2, 3, 4, 6, 8, 14]
private def w860 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10] [0, 11, 1, 2]
private def w861 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10, 0, 11] [1, 2]
private def w862 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10] [0, 11, 12]
private def w863 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10] [0, 11, 1, 2, 3]
private def w864 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16] [1, 3]
private def w865 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 12] [10, 16, 1] [2, 3]
private def w866 : Cert := .win [5, 7, 8] [9, 15, 14] [10, 0, 11] [1, 2, 3, 4, 6]
private def w867 : Cert := .win [5, 7, 8] [9, 15, 14] [10, 0, 11, 1, 2] [3, 4, 6]
private def w868 : Cert := .win [5, 7, 8] [9, 15, 14] [] [10, 0, 11, 1, 2, 3, 4, 6]
private def w869 : Cert := .win [5] [6, 8, 0, 11, 2] [] [10, 16, 1, 3, 7, 13, 9]
private def w870 : Cert := .win [5, 6] [14, 9, 15] [10, 0, 11] [1, 2, 3, 7, 8]
private def w871 : Cert := .win [5] [6, 8, 2] [] [10, 0, 11, 1, 3, 7, 13, 9]
private def w872 : Cert := .win [5, 6] [14, 9, 15] [10, 0, 11, 1, 2] [3, 7, 8]
private def w873 : Cert := .win [] [5, 6, 8] [] [10, 0, 11, 1, 2, 3, 7, 13, 9]
private def w874 : Cert := .win [5] [6, 8] [] [10, 0, 11, 1, 2, 3, 7, 13, 9]
private def w875 : Cert := .win [5, 6] [14, 9, 15] [10, 0, 11, 1, 2, 3] [7, 8]
private def w876 : Cert := .win [5, 6] [14, 9, 15] [] [10, 0, 11, 1, 2, 3, 7, 8]
private def w877 : Cert := .win [5] [6, 8, 11, 2] [] [10, 0, 12, 1, 3, 7, 13, 9]
private def w878 : Cert := .win [5] [6, 8, 12] [] [10, 0, 11, 1, 2, 3, 7, 13, 9]
private def w879 : Cert := .win [5, 6] [14, 9, 15] [10, 0, 11, 1, 2, 3, 7] [8, 13]
private def w880 : Cert := .win [5] [6, 8, 15, 0, 11, 2] [] [10, 16, 1, 3, 7, 13, 9]
private def w881 : Cert := .win [5, 6] [14, 9, 15] [10] [0, 11, 1, 2, 3, 7, 8, 16]
private def w882 : Cert := .win [5, 7, 8] [9, 15, 14] [10] [0, 11, 1, 2, 3, 4, 6, 16]
private def w883 : Cert := .win [5] [6, 7, 8, 0, 11, 2] [] [10, 16, 1, 3, 9]
private def w884 : Cert := .win [5, 7, 13] [9, 15, 14] [10, 0, 11] [1, 2, 3, 4, 6, 8]
private def w885 : Cert := .win [5] [6, 7, 8, 2] [] [10, 0, 11, 1, 3, 9]
private def w886 : Cert := .win [5, 7, 13] [9, 15, 14] [10, 0, 11, 1, 2] [3, 4, 6, 8]
private def w887 : Cert := .win [] [5, 6, 7, 8, 4] [] [10, 0, 11, 1, 2, 3, 9]
private def w888 : Cert := .win [] [5, 6, 7, 8] [] [10, 0, 11, 1, 2, 3, 9]
private def w889 : Cert := .win [5] [6, 7, 8] [] [10, 0, 11, 1, 2, 3, 9]
private def w890 : Cert := .win [5, 6] [7, 8] [] [10, 0, 11, 1, 2, 3, 9]
private def w891 : Cert := .win [5, 7, 13] [9, 15, 14] [] [10, 0, 11, 1, 2, 3, 4, 6, 8]
private def w892 : Cert := .win [5] [6, 7, 8, 11, 2] [] [10, 0, 12, 1, 3, 9]
private def w893 : Cert := .win [5] [6, 7, 8, 12] [] [10, 0, 11, 1, 2, 3, 9]
private def w894 : Cert := .win [5, 6, 7] [8, 13] [] [10, 0, 11, 1, 2, 3, 9]
private def w895 : Cert := .win [5] [6, 7, 8, 15, 0, 11, 2] [] [10, 16, 1, 3, 9]
private def w896 : Cert := .win [5, 7, 13] [9, 15, 14] [10] [0, 11, 1, 2, 3, 4, 6, 8, 16]
private def w897 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3]
private def w898 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 12] [10, 16] [1, 2, 3, 11]
private def w899 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16] [1, 3, 12]
private def w900 : Cert := .win [5] [6, 7, 8, 0, 11, 2] [] [10, 16, 1, 3, 13, 9]
private def w901 : Cert := .win [5] [6, 7, 8, 2] [] [10, 0, 11, 1, 3, 13, 9]
private def w902 : Cert := .win [] [5, 6, 7, 8, 4] [] [10, 0, 11, 1, 2, 3, 13, 9]
private def w903 : Cert := .win [] [5, 6, 7, 8] [] [10, 0, 11, 1, 2, 3, 13, 9]
private def w904 : Cert := .win [5] [6, 7, 8] [] [10, 0, 11, 1, 2, 3, 13, 9]
private def w905 : Cert := .win [5, 6] [7, 8] [] [10, 0, 11, 1, 2, 3, 13, 9]
private def w906 : Cert := .win [5] [6, 7, 8, 11, 2] [] [10, 0, 12, 1, 3, 13, 9]
private def w907 : Cert := .win [5] [6, 7, 8, 12] [] [10, 0, 11, 1, 2, 3, 13, 9]
private def w908 : Cert := .win [5] [6, 9, 15, 0, 11, 2] [10, 16, 1, 3] [13, 8]
private def w909 : Cert := .win [] [5, 7, 1, 2, 3] [] [10, 0, 11, 12, 6, 8, 9]
private def w910 : Cert := .win [] [5, 7, 3] [] [10, 0, 11, 1, 2, 4, 6, 8, 9]
private def w911 : Cert := .win [5] [6, 7, 9, 15, 0, 11, 2] [10, 16, 1, 3] [13, 8]
private def w912 : Cert := .win [] [5, 0, 11, 2, 4] [] [10, 16, 1, 3, 13, 8, 9]
private def w913 : Cert := .win [] [5, 3] [] [10, 0, 11, 1, 2, 4, 6, 7, 8, 9]
private def w914 : Cert := .win [] [5, 4] [] [10, 0, 11, 1, 2, 3, 13, 8, 9]
private def w915 : Cert := .win [5, 8] [9, 15, 14] [] [10, 0, 11, 1, 2, 3, 4, 6, 7]
private def w916 : Cert := .win [] [5, 9, 15, 0, 11, 2, 4] [10, 16, 1, 3] [13, 8]
private def w917 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10] [0, 11, 1, 2, 3, 4]
private def w918 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16] [1, 3, 4]
private def w919 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 12] [10, 16, 1] [2, 3, 4]
private def w920 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16, 1] [3, 4]
private def w921 : Cert := .win [5] [6, 8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 7]
private def w922 : Cert := .win [5, 6, 7] [8, 13] [] [10, 0, 11, 1, 2, 3, 4, 9]
private def w923 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4]
private def w924 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 12] [10, 16] [1, 2, 3, 4, 11]
private def w925 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16] [1, 3, 4, 12]
private def w926 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10] [0, 11, 1, 2, 3, 4, 13]
private def w927 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16] [1, 3, 4, 13]
private def w928 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 12] [10, 16, 1] [2, 3, 4, 13]
private def w929 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16, 1] [3, 4, 13]
private def w930 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16, 1, 3] [4, 13]
private def w931 : Cert := .win [5] [6, 8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 13, 7]
private def w932 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 13]
private def w933 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 12] [10, 16] [1, 2, 3, 4, 13, 11]
private def w934 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10, 16] [1, 3, 4, 13, 12]
private def w935 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 13, 14]
private def w936 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10] [16, 1, 3, 4, 13]
private def w937 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 14]
private def w938 : Cert := .win [5, 6, 7] [8, 13] [10] [0, 11, 1, 2, 3, 4, 15]
private def w939 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10] [16, 1, 3, 4]
private def w940 : Cert := .win [5] [13, 8] [] [10, 0, 11, 1, 2, 3, 4, 6, 7]
private def w941 : Cert := .win [5] [14, 9, 15] [10, 0, 11, 1, 2, 3, 4, 6, 7] [8, 13]
private def w942 : Cert := .win [] [5, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 13, 8, 9]
private def w943 : Cert := .win [5, 6, 7] [14, 9, 15] [10, 0, 11, 1, 2, 3] [13, 8]
private def w944 : Cert := .win [5] [6, 7, 15, 0, 11, 2] [] [10, 16, 1, 3, 13, 8, 9]
private def w945 : Cert := .win [] [5, 7, 16, 1, 2, 3] [] [10, 0, 11, 12, 6, 8, 9]
private def w946 : Cert := .win [5, 6] [14, 9, 15] [10, 0, 11, 1, 2, 3] [13, 8]
private def w947 : Cert := .win [5] [6, 7, 8, 15, 0, 11, 2] [] [10, 16, 1, 3, 13, 9]
private def w948 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 14]
private def w949 : Cert := .win [5] [6, 7, 8, 9, 15, 0, 11, 2] [10] [16, 1, 3]
private def w950 : Cert := .win [5, 7, 8] [9, 15, 14] [10] [0, 11, 1, 2, 3, 4, 6]
private def w951 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10] [0, 11, 12, 8]
private def w952 : Cert := .win [] [5, 7, 8, 1, 3] [] [10, 0, 11, 2, 4, 6, 9]
private def w953 : Cert := .win [5, 7, 13] [9, 15, 14] [10, 0, 11, 1] [2, 3, 4, 6, 8]
private def w954 : Cert := .win [] [5, 7, 8, 3] [] [10, 0, 11, 1, 2, 4, 6, 9]
private def w955 : Cert := .win [] [5, 7, 8, 4] [] [10, 0, 11, 1, 2, 6, 9]
private def w956 : Cert := .win [] [5, 7, 8] [] [10, 0, 11, 1, 2, 3, 4, 6, 9]
private def w957 : Cert := .win [5, 7, 13] [9, 15, 14] [10, 0, 11, 1, 2, 3, 4] [6, 8]
private def w958 : Cert := .win [5, 6] [9, 15, 14] [10, 0, 11, 12] [8, 7]
private def w959 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [] [10, 0, 11, 12, 8]
private def w960 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10, 0] [11, 12, 8]
private def w961 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10, 0, 11] [12, 8]
private def w962 : Cert := .win [5, 6] [9, 15, 14] [10, 0, 11, 12] [8, 13]
private def w963 : Cert := .win [5, 7] [8, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 9]
private def w964 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10] [0, 11, 12, 8, 16]
private def w965 : Cert := .win [5, 7] [8, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6]
private def w966 : Cert := .win [5, 7, 8] [9, 15, 14] [10, 0, 11] [1, 2, 3, 4, 6, 12]
private def w967 : Cert := .win [] [5, 7, 8, 1, 3] [] [10, 0, 11, 2, 4, 6, 13, 9]
private def w968 : Cert := .win [] [5, 7, 8, 3] [] [10, 0, 11, 1, 2, 4, 6, 13, 9]
private def w969 : Cert := .win [] [5, 7, 8, 4] [] [10, 0, 11, 1, 2, 6, 13, 9]
private def w970 : Cert := .win [] [5, 7, 8] [] [10, 0, 11, 1, 2, 3, 4, 6, 13, 9]
private def w971 : Cert := .win [5, 6, 13] [9, 15, 14] [10, 0, 11, 12] [8, 7]
private def w972 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 12] [10, 16, 1] [2, 3]
private def w973 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 12] [10, 16] [1, 2, 3, 11]
private def w974 : Cert := .win [5] [6, 7, 1, 2] [] [10, 0, 11, 12, 8, 9]
private def w975 : Cert := .win [] [5, 6, 7, 3] [] [10, 0, 11, 12, 8, 9]
private def w976 : Cert := .win [] [5, 1, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w977 : Cert := .win [] [5, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w978 : Cert := .win [5] [8, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 7]
private def w979 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 12] [10, 16, 1] [2, 3, 4]
private def w980 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 12] [10, 16] [1, 2, 3, 4, 11]
private def w981 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 12] [10, 16, 1] [2, 3, 4, 13]
private def w982 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 12] [10, 16] [1, 2, 3, 4, 13, 11]
private def w983 : Cert := .win [5, 6, 7] [8, 9, 12] [10] [0, 11, 1, 2, 3, 4, 13, 15]
private def w984 : Cert := .win [] [5, 11, 1, 2, 3] [] [10, 0, 12, 8, 9]
private def w985 : Cert := .win [] [5, 16, 1, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w986 : Cert := .win [5] [6, 7, 11, 1, 2] [] [10, 0, 12, 8, 9]
private def w987 : Cert := .win [5] [6, 7, 12, 2] [] [10, 0, 11, 1, 3, 13, 8, 9]
private def w988 : Cert := .win [5] [6, 7, 16, 1, 2] [] [10, 0, 11, 12, 8, 9]
private def w989 : Cert := .win [5, 6, 7] [8, 13] [10] [0, 11, 1, 2, 3, 15]
private def w990 : Cert := .win [5, 7] [8, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 13, 9]
private def w991 : Cert := .win [5, 7] [8, 9, 15, 0, 11, 12] [] [10, 16, 1, 2, 3, 4, 6, 14]
private def w992 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [] [10, 0, 11, 12]
private def w993 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10, 0] [11, 12]
private def w994 : Cert := .win [5, 7, 13] [9, 15, 14] [10] [0, 11, 1, 2, 3, 4, 6, 8]
private def w995 : Cert := .win [5] [6, 7, 8, 1, 2] [] [10, 0, 11, 12, 14, 9]
private def w996 : Cert := .win [5] [6, 7, 8, 2] [] [10, 0, 11, 12, 14, 9]
private def w997 : Cert := .win [] [5, 6, 7, 8, 3] [] [10, 0, 11, 12, 14, 9]
private def w998 : Cert := .win [] [5, 6, 7, 8, 4] [] [10, 0, 11, 12, 14, 9]
private def w999 : Cert := .win [] [5, 6, 7, 8] [] [10, 0, 11, 12, 14, 9]
private def w1000 : Cert := .win [5] [6, 7, 8] [] [10, 0, 11, 12, 14, 9]
private def w1001 : Cert := .win [5, 6] [7, 8] [] [10, 0, 11, 12, 14, 9]
private def w1002 : Cert := .win [5, 7, 13] [9, 15, 0, 11, 12, 14] [] [10, 16, 1, 2, 3, 4, 6, 8]
private def w1003 : Cert := .win [5] [6, 7, 8, 11, 1, 2] [] [10, 0, 12, 14, 9]
private def w1004 : Cert := .win [5, 7, 13] [9, 15, 14] [10, 0, 11] [1, 2, 3, 4, 6, 8, 12]
private def w1005 : Cert := .win [5, 6, 7] [8, 13] [] [10, 0, 11, 12, 14, 9]
private def w1006 : Cert := .win [5, 7, 13] [9, 0, 11, 12, 14] [] [10, 16, 1, 2, 3, 4, 6, 8, 15]
private def w1007 : Cert := .win [5] [6, 7, 8, 9, 1, 2] [] [10, 0, 11, 12, 14]
private def w1008 : Cert := .win [5] [6, 7, 8, 9, 2] [] [10, 0, 11, 12, 14]
private def w1009 : Cert := .win [] [5, 6, 7, 8, 9, 3] [] [10, 0, 11, 12, 14]
private def w1010 : Cert := .win [] [5, 6, 7, 8, 9, 4] [] [10, 0, 11, 12, 14]
private def w1011 : Cert := .win [] [5, 6, 7, 8, 9] [] [10, 0, 11, 12, 14]
private def w1012 : Cert := .win [5] [6, 7, 8, 9] [] [10, 0, 11, 12, 14]
private def w1013 : Cert := .win [5, 6] [7, 8, 9] [] [10, 0, 11, 12, 14]
private def w1014 : Cert := .win [5, 6, 7] [8, 9] [] [10, 0, 11, 12, 14]
private def w1015 : Cert := .win [5] [6, 7, 8, 9, 11, 1, 2] [] [10, 0, 12, 14]
private def w1016 : Cert := .win [] [5, 7, 13, 9, 12, 1, 3] [] [10, 0, 11, 2, 4, 6, 8, 14]
private def w1017 : Cert := .win [5, 6, 7] [8, 9, 13] [] [10, 0, 11, 12, 14]
private def w1018 : Cert := .win [5, 7, 13] [9, 14] [10] [0, 11, 1, 2, 3, 4, 6, 8, 15]
private def w1019 : Cert := .win [5] [6, 7, 8, 9, 16, 1, 2] [] [10, 0, 11, 12, 14]
private def w1020 : Cert := .win [5] [6, 7, 8, 16, 1, 2] [] [10, 0, 11, 12, 14, 9]
private def w1021 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10] [0, 11, 12, 16]
private def w1022 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10] [0, 11, 1, 2, 8]
private def w1023 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10, 0, 11] [1, 2, 8]
private def w1024 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10, 0, 11, 1] [2, 8]
private def w1025 : Cert := .win [5, 7, 13] [9, 15, 14] [10, 0, 11, 1, 2, 3] [4, 6, 8]
private def w1026 : Cert := .win [5, 6] [9, 15, 14] [10, 0, 11, 1, 2] [8, 7]
private def w1027 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [] [10, 0, 11, 1, 2, 8]
private def w1028 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10, 0] [11, 1, 2, 8]
private def w1029 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10, 0, 11] [1, 2, 8, 12]
private def w1030 : Cert := .win [5, 6] [9, 15, 14] [10, 0, 11, 1, 2] [8, 13]
private def w1031 : Cert := .win [5, 7] [8, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 9]
private def w1032 : Cert := .win [5, 6, 7, 13] [9, 15, 14] [10] [0, 11, 1, 2, 8, 16]
private def w1033 : Cert := .win [5, 7] [8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6]
private def w1034 : Cert := .win [5, 6, 13] [9, 15, 14] [10, 0, 11, 1, 2] [8, 7]
private def w1035 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [10, 16] [1, 3]
private def w1036 : Cert := .win [] [5, 6, 13, 9, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 7, 8, 14]
private def w1037 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3]
private def w1038 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [10, 16] [1, 3, 12]
private def w1039 : Cert := .win [] [5, 6, 7, 0, 11, 2, 4] [] [10, 16, 1, 3, 13, 8, 9]
private def w1040 : Cert := .win [] [5, 6, 7, 1, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w1041 : Cert := .win [] [5, 6, 7, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w1042 : Cert := .win [] [5, 6, 7, 3] [] [10, 0, 11, 1, 2, 8, 9]
private def w1043 : Cert := .win [] [5, 6, 7, 9, 15, 0, 11, 2, 4] [10, 16, 1, 3] [13, 8]
private def w1044 : Cert := .win [5] [8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 7]
private def w1045 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10] [0, 11, 1, 2, 3, 13]
private def w1046 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [10, 16] [1, 3, 13]
private def w1047 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 12] [10, 16, 1] [2, 3, 13]
private def w1048 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [10, 16, 1] [3, 13]
private def w1049 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 13]
private def w1050 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 12] [10, 16] [1, 2, 3, 13, 11]
private def w1051 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [10, 16] [1, 3, 13, 12]
private def w1052 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 13, 14]
private def w1053 : Cert := .win [5, 6, 7] [8, 9, 0, 11, 2] [] [10, 16, 1, 3, 13, 15]
private def w1054 : Cert := .win [5, 6, 7] [8, 9, 2] [10] [0, 11, 1, 3, 13, 15]
private def w1055 : Cert := .win [5, 6, 7] [8, 9, 11, 2] [10] [0, 12, 1, 3, 13, 15]
private def w1056 : Cert := .win [5, 6, 7] [8, 9, 12] [10] [0, 11, 1, 2, 3, 13, 15]
private def w1057 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [10] [16, 1, 3, 13]
private def w1058 : Cert := .win [] [5, 6, 7, 11, 1, 2, 3] [] [10, 0, 12, 8, 9]
private def w1059 : Cert := .win [] [5, 6, 7, 12, 1, 3] [] [10, 0, 11, 2, 8, 9]
private def w1060 : Cert := .win [] [5, 6, 7, 15, 0, 11, 2, 4] [] [10, 16, 1, 3, 13, 8, 9]
private def w1061 : Cert := .win [] [5, 6, 7, 16, 1, 2, 3] [] [10, 0, 11, 12, 8, 9]
private def w1062 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 14]
private def w1063 : Cert := .win [5, 6, 7] [8, 9, 15, 0, 11, 2] [10] [16, 1, 3]
private def w1064 : Cert := .win [5, 7] [8, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 13, 9]
private def w1065 : Cert := .win [5, 7] [8, 9, 15, 0, 11, 2] [] [10, 16, 1, 3, 4, 6, 14]
private def w1066 : Cert := .win [5, 6, 7] [8, 1, 2] [] [10, 0, 11, 12, 14, 9]
private def w1067 : Cert := .win [5, 6, 7] [8, 2] [] [10, 0, 11, 12, 14, 9]
private def w1068 : Cert := .win [5, 6, 7, 13] [9, 15, 0, 11, 12, 14] [] [10, 16, 1, 2, 8]
private def w1069 : Cert := .win [5, 6, 7] [8, 11, 1, 2] [] [10, 0, 12, 14, 9]
private def w1070 : Cert := .win [5, 6, 7, 13] [9, 0, 11, 12, 14] [] [10, 16, 1, 2, 8, 15]
private def w1071 : Cert := .win [5, 6, 7] [8, 9, 1, 2] [] [10, 0, 11, 12, 14]
private def w1072 : Cert := .win [5, 6, 7] [8, 9, 2] [] [10, 0, 11, 12, 14]
private def w1073 : Cert := .win [5, 6, 7] [8, 9, 11, 1, 2] [] [10, 0, 12, 14]
private def w1074 : Cert := .win [5, 6, 7, 13] [9, 14] [10] [0, 11, 1, 2, 8, 15]
private def w1075 : Cert := .win [5, 6, 7] [8, 9, 16, 1, 2] [] [10, 0, 11, 12, 14]
private def w1076 : Cert := .win [5, 6, 7] [8, 16, 1, 2] [] [10, 0, 11, 12, 14, 9]
private def w1077 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [] [10, 0, 11, 1, 2]
private def w1078 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10, 0] [11, 1, 2]
private def w1079 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10, 0, 11] [1, 2, 12]
private def w1080 : Cert := .win [] [5, 6, 7, 8, 1, 3] [] [10, 0, 11, 2, 14, 9]
private def w1081 : Cert := .win [] [5, 6, 7, 8, 3] [] [10, 0, 11, 1, 2, 14, 9]
private def w1082 : Cert := .win [] [5, 6, 7, 8, 4] [] [10, 0, 11, 1, 2, 14, 9]
private def w1083 : Cert := .win [] [5, 6, 7, 8] [] [10, 0, 11, 1, 2, 14, 9]
private def w1084 : Cert := .win [5] [6, 7, 8] [] [10, 0, 11, 1, 2, 14, 9]
private def w1085 : Cert := .win [5, 6] [7, 8] [] [10, 0, 11, 1, 2, 14, 9]
private def w1086 : Cert := .win [5, 7, 13] [9, 15, 0, 11, 2, 14] [] [10, 16, 1, 3, 4, 6, 8]
private def w1087 : Cert := .win [] [5, 6, 7, 8, 11, 1, 3] [] [10, 0, 12, 2, 14, 9]
private def w1088 : Cert := .win [] [5, 6, 7, 8, 12, 1, 3] [] [10, 0, 11, 2, 14, 9]
private def w1089 : Cert := .win [5, 6, 7] [8, 13] [] [10, 0, 11, 1, 2, 14, 9]
private def w1090 : Cert := .win [5, 7, 13] [9, 0, 11, 2, 14] [] [10, 16, 1, 3, 4, 6, 8, 15]
private def w1091 : Cert := .win [] [5, 6, 7, 8, 9, 1, 3] [] [10, 0, 11, 2, 14]
private def w1092 : Cert := .win [5, 7, 13] [9, 2, 14] [10] [0, 11, 1, 3, 4, 6, 8, 15]
private def w1093 : Cert := .win [] [5, 6, 7, 8, 9, 3] [] [10, 0, 11, 1, 2, 14]
private def w1094 : Cert := .win [] [5, 6, 7, 8, 9, 4] [] [10, 0, 11, 1, 2, 14]
private def w1095 : Cert := .win [] [5, 6, 7, 8, 9] [] [10, 0, 11, 1, 2, 14]
private def w1096 : Cert := .win [5] [6, 7, 8, 9] [] [10, 0, 11, 1, 2, 14]
private def w1097 : Cert := .win [5, 6] [7, 8, 9] [] [10, 0, 11, 1, 2, 14]
private def w1098 : Cert := .win [5, 6, 7] [8, 9] [] [10, 0, 11, 1, 2, 14]
private def w1099 : Cert := .win [] [5, 6, 7, 8, 9, 11, 1, 3] [] [10, 0, 12, 2, 14]
private def w1100 : Cert := .win [] [5, 6, 7, 8, 9, 12, 1, 3] [] [10, 0, 11, 2, 14]
private def w1101 : Cert := .win [5, 6, 7] [8, 9, 13] [] [10, 0, 11, 1, 2, 14]
private def w1102 : Cert := .win [] [5, 6, 7, 8, 9, 16, 1, 3] [] [10, 0, 11, 2, 14]
private def w1103 : Cert := .win [] [5, 6, 7, 8, 16, 1, 3] [] [10, 0, 11, 2, 14, 9]
private def w1104 : Cert := .win [5, 6, 7, 8] [9, 15, 14] [10] [0, 11, 1, 2, 16]
private def w1105 : Cert := .win [] [5, 7, 13, 9, 15, 16, 1, 3] [] [10, 0, 11, 2, 4, 6, 8, 14]
private def b2 : Cert := .branch 12 [(0, w1), (3, w2), (4, w3), (5, w4), (6, w5), (7, w6), (8, w7), (9, w8), (10, w9), (11, w10), (13, w11), (14, w12), (15, w13), (16, w14)]
private def b18 : Cert := .branch 2 [(0, w16), (1, w17), (5, w18), (6, w19), (7, w20), (8, w21), (9, w22), (10, w23), (11, w24), (12, w25), (13, w26), (14, w27), (15, w28), (16, w29)]
private def b89 : Cert := .branch 8 [(0, w74), (1, w75), (2, w76), (3, w77), (4, w78), (5, w79), (6, w80), (7, w81), (10, w82), (11, w83), (12, w84), (13, w85), (15, w86), (16, w87)]
private def b77 : Cert := .branch 6 [(0, w63), (1, w64), (2, w65), (3, w66), (4, w67), (5, w68), (9, w69), (10, w70), (11, w71), (12, w72), (13, w73), (14, b89), (15, w88), (16, w89)]
private def b109 : Cert := .branch 6 [(0, w63), (1, w64), (2, w65), (3, w66), (4, w67), (5, w68), (9, w93), (10, w94), (11, w71), (12, w72), (13, w73), (14, w95), (15, w88), (16, w89)]
private def b69 : Cert := .branch 14 [(0, w56), (1, w57), (2, w58), (3, w59), (4, w60), (5, w61), (6, w62), (7, b77), (8, w90), (11, w91), (12, w92), (13, b109), (15, w96), (16, w97)]
private def b61 : Cert := .branch 5 [(0, w49), (1, w50), (2, w51), (3, w52), (4, w53), (8, w54), (9, w55), (10, b69), (11, w98), (12, w99), (13, w100), (14, w101), (15, w102), (16, w103)]
private def b137 : Cert := .branch 7 [(0, w109), (1, w110), (2, w111), (3, w112), (4, w113), (5, w114), (6, w115), (9, w116), (10, w117), (11, w118), (12, w119), (14, w120), (15, w121), (16, w122)]
private def b56 : Cert := .branch 3 [(0, w45), (1, w46), (2, w47), (6, w48), (7, b61), (8, w104), (9, w105), (10, w106), (11, w107), (12, w108), (13, b137), (14, w123), (15, w124), (16, w125)]
private def b160 : Cert := .branch 9 [(0, w131), (1, w132), (2, w133), (3, w134), (4, w135), (5, w136), (6, w137), (7, w138), (8, w139), (11, w140), (12, w141), (13, w142), (14, w143), (16, w144)]
private def b49 : Cert := .branch 13 [(0, w39), (1, w40), (2, w41), (3, w42), (4, w43), (5, w44), (6, b56), (7, w126), (10, w127), (11, w128), (12, w129), (14, w130), (15, b160), (16, w145)]
private def b182 : Cert := .branch 3 [(0, w45), (1, w46), (2, w47), (6, w48), (7, w60), (8, w151), (9, w152), (10, w106), (11, w107), (12, w108), (13, w153), (14, w123), (15, w154), (16, w125)]
private def b177 : Cert := .branch 14 [(0, w147), (1, w148), (2, w149), (3, w150), (4, b182), (5, w155), (6, w156), (7, w157), (8, w158), (11, w159), (12, w160), (13, w161), (15, w162), (16, w163)]
private def b236 : Cert := .branch 6 [(0, w181), (1, w182), (2, w183), (3, w184), (4, w185), (5, w186), (9, w187), (10, w188), (11, w189), (12, w190), (13, w191), (14, w192), (15, w193), (16, w194)]
private def b225 : Cert := .branch 3 [(0, w45), (1, w46), (2, w47), (6, w48), (7, w180), (8, w104), (9, w105), (10, w106), (11, w107), (12, w108), (13, b236), (14, w123), (15, w124), (16, w125)]
private def b259 : Cert := .branch 9 [(0, w200), (1, w201), (2, w202), (3, w203), (4, w135), (5, w204), (6, w205), (7, w206), (8, w207), (11, w208), (12, w209), (13, w142), (14, w210), (16, w211)]
private def b218 : Cert := .branch 13 [(0, w175), (1, w176), (2, w177), (3, w178), (4, w179), (5, w44), (6, b225), (7, w195), (10, w196), (11, w197), (12, w198), (14, w199), (15, b259), (16, w212)]
private def b277 : Cert := .branch 8 [(0, w215), (1, w216), (2, w217), (3, w218), (4, w219), (5, w220), (6, w221), (7, w222), (10, w223), (11, w224), (12, w225), (13, w226), (15, w227), (16, w228)]
private def b209 : Cert := .branch 7 [(0, w167), (1, w168), (2, w169), (3, w170), (4, w171), (5, w172), (6, w173), (9, w174), (10, b218), (11, w213), (12, w214), (14, b277), (15, w229), (16, w230)]
private def b295 : Cert := .branch 9 [(0, w232), (1, w233), (2, w234), (3, w235), (4, w135), (5, w236), (6, w237), (7, w238), (8, w239), (11, w240), (12, w241), (13, w242), (14, w243), (16, w244)]
private def b44 : Cert := .branch 4 [(0, w35), (1, w36), (2, w37), (3, w38), (7, b49), (8, w146), (9, b177), (10, w164), (11, w165), (12, w166), (13, b209), (14, w231), (15, b295), (16, w245)]
private def b356 : Cert := .branch 8 [(0, w283), (1, w284), (2, w285), (3, w286), (4, w287), (5, w288), (6, w289), (7, w290), (10, w291), (11, w292), (12, w293), (13, w294), (15, w295), (16, w296)]
private def b344 : Cert := .branch 6 [(0, w272), (1, w273), (2, w274), (3, w275), (4, w276), (5, w277), (9, w278), (10, w279), (11, w280), (12, w281), (13, w282), (14, b356), (15, w297), (16, w298)]
private def b376 : Cert := .branch 6 [(0, w272), (1, w273), (2, w274), (3, w275), (4, w276), (5, w277), (9, w302), (10, w303), (11, w280), (12, w281), (13, w282), (14, w304), (15, w297), (16, w298)]
private def b336 : Cert := .branch 14 [(0, w265), (1, w266), (2, w267), (3, w268), (4, w269), (5, w270), (6, w271), (7, b344), (8, w299), (11, w300), (12, w301), (13, b376), (15, w305), (16, w306)]
private def b328 : Cert := .branch 5 [(0, w260), (1, w50), (2, w51), (3, w261), (4, w262), (8, w263), (9, w264), (10, b336), (11, w98), (12, w307), (13, w308), (14, w309), (15, w310), (16, w103)]
private def b404 : Cert := .branch 7 [(0, w316), (1, w317), (2, w318), (3, w319), (4, w320), (5, w321), (6, w322), (9, w323), (10, w324), (11, w325), (12, w326), (14, w327), (15, w328), (16, w329)]
private def b323 : Cert := .branch 3 [(0, w256), (1, w257), (2, w258), (6, w259), (7, b328), (8, w311), (9, w312), (10, w313), (11, w314), (12, w315), (13, b404), (14, w330), (15, w331), (16, w332)]
private def b427 : Cert := .branch 9 [(0, w338), (1, w339), (2, w340), (3, w341), (4, w342), (5, w343), (6, w344), (7, w345), (8, w346), (11, w347), (12, w348), (13, w349), (14, w350), (16, w351)]
private def b316 : Cert := .branch 13 [(0, w250), (1, w251), (2, w252), (3, w253), (4, w254), (5, w255), (6, b323), (7, w333), (10, w334), (11, w335), (12, w336), (14, w337), (15, b427), (16, w352)]
private def b449 : Cert := .branch 3 [(0, w256), (1, w257), (2, w258), (6, w259), (7, w269), (8, w358), (9, w359), (10, w313), (11, w314), (12, w315), (13, w360), (14, w330), (15, w361), (16, w332)]
private def b444 : Cert := .branch 14 [(0, w354), (1, w355), (2, w356), (3, w357), (4, b449), (5, w362), (6, w363), (7, w364), (8, w365), (11, w366), (12, w367), (13, w368), (15, w369), (16, w370)]
private def b503 : Cert := .branch 6 [(0, w388), (1, w389), (2, w390), (3, w391), (4, w392), (5, w393), (9, w394), (10, w395), (11, w396), (12, w397), (13, w398), (14, w399), (15, w400), (16, w401)]
private def b492 : Cert := .branch 3 [(0, w256), (1, w257), (2, w258), (6, w259), (7, w387), (8, w311), (9, w312), (10, w313), (11, w314), (12, w315), (13, b503), (14, w330), (15, w331), (16, w332)]
private def b526 : Cert := .branch 9 [(0, w407), (1, w408), (2, w409), (3, w410), (4, w342), (5, w411), (6, w412), (7, w413), (8, w414), (11, w415), (12, w416), (13, w349), (14, w417), (16, w418)]
private def b485 : Cert := .branch 13 [(0, w382), (1, w383), (2, w384), (3, w385), (4, w386), (5, w255), (6, b492), (7, w402), (10, w403), (11, w404), (12, w405), (14, w406), (15, b526), (16, w419)]
private def b544 : Cert := .branch 8 [(0, w422), (1, w423), (2, w424), (3, w425), (4, w426), (5, w427), (6, w428), (7, w429), (10, w430), (11, w431), (12, w432), (13, w433), (15, w434), (16, w435)]
private def b476 : Cert := .branch 7 [(0, w374), (1, w375), (2, w376), (3, w377), (4, w378), (5, w379), (6, w380), (9, w381), (10, b485), (11, w420), (12, w421), (14, b544), (15, w436), (16, w437)]
private def b562 : Cert := .branch 9 [(0, w439), (1, w440), (2, w441), (3, w442), (4, w342), (5, w443), (6, w444), (7, w445), (8, w446), (11, w447), (12, w448), (13, w449), (14, w450), (16, w451)]
private def b311 : Cert := .branch 4 [(0, w246), (1, w247), (2, w248), (3, w249), (7, b316), (8, w353), (9, b444), (10, w371), (11, w372), (12, w373), (13, b476), (14, w438), (15, b562), (16, w452)]
private def b626 : Cert := .branch 8 [(0, w486), (1, w75), (2, w285), (3, w487), (4, w488), (5, w489), (6, w490), (7, w491), (10, w492), (11, w83), (12, w493), (13, w494), (15, w495), (16, w87)]
private def b614 : Cert := .branch 6 [(0, w478), (1, w64), (2, w274), (3, w479), (4, w480), (5, w481), (9, w482), (10, w483), (11, w71), (12, w484), (13, w485), (14, b626), (15, w496), (16, w89)]
private def b646 : Cert := .branch 6 [(0, w478), (1, w64), (2, w274), (3, w479), (4, w480), (5, w481), (9, w499), (10, w500), (11, w71), (12, w484), (13, w485), (14, w501), (15, w496), (16, w89)]
private def b606 : Cert := .branch 14 [(0, w473), (1, w57), (2, w267), (3, w474), (4, w475), (5, w476), (6, w477), (7, b614), (8, w497), (11, w91), (12, w498), (13, b646), (15, w502), (16, w97)]
private def b598 : Cert := .branch 5 [(0, w49), (1, w469), (2, w470), (3, w471), (4, w472), (8, w54), (9, w55), (10, b606), (11, w503), (12, w504), (13, w100), (14, w101), (15, w102), (16, w505)]
private def b674 : Cert := .branch 7 [(0, w511), (1, w512), (2, w318), (3, w513), (4, w514), (5, w515), (6, w516), (9, w517), (10, w518), (11, w325), (12, w519), (14, w520), (15, w521), (16, w522)]
private def b593 : Cert := .branch 3 [(0, w466), (1, w467), (2, w468), (6, w48), (7, b598), (8, w506), (9, w507), (10, w508), (11, w509), (12, w510), (13, b674), (14, w523), (15, w524), (16, w525)]
private def b697 : Cert := .branch 9 [(0, w531), (1, w132), (2, w340), (3, w532), (4, w533), (5, w534), (6, w535), (7, w536), (8, w537), (11, w140), (12, w538), (13, w539), (14, w540), (16, w144)]
private def b586 : Cert := .branch 13 [(0, w460), (1, w461), (2, w462), (3, w463), (4, w464), (5, w465), (6, b593), (7, w526), (10, w527), (11, w528), (12, w529), (14, w530), (15, b697), (16, w541)]
private def b719 : Cert := .branch 3 [(0, w466), (1, w467), (2, w468), (6, w48), (7, w475), (8, w545), (9, w546), (10, w508), (11, w509), (12, w510), (13, w547), (14, w523), (15, w548), (16, w525)]
private def b714 : Cert := .branch 14 [(0, w543), (1, w148), (2, w356), (3, w544), (4, b719), (5, w549), (6, w550), (7, w551), (8, w552), (11, w159), (12, w553), (13, w554), (15, w555), (16, w163)]
private def b773 : Cert := .branch 6 [(0, w571), (1, w182), (2, w390), (3, w572), (4, w573), (5, w574), (9, w575), (10, w188), (11, w189), (12, w576), (13, w191), (14, w192), (15, w577), (16, w194)]
private def b762 : Cert := .branch 3 [(0, w466), (1, w467), (2, w468), (6, w48), (7, w570), (8, w506), (9, w507), (10, w508), (11, w509), (12, w510), (13, b773), (14, w523), (15, w524), (16, w525)]
private def b796 : Cert := .branch 9 [(0, w583), (1, w201), (2, w409), (3, w584), (4, w533), (5, w585), (6, w586), (7, w587), (8, w588), (11, w208), (12, w589), (13, w539), (14, w590), (16, w211)]
private def b755 : Cert := .branch 13 [(0, w565), (1, w566), (2, w567), (3, w568), (4, w569), (5, w465), (6, b762), (7, w578), (10, w579), (11, w580), (12, w581), (14, w582), (15, b796), (16, w591)]
private def b814 : Cert := .branch 8 [(0, w593), (1, w216), (2, w424), (3, w594), (4, w595), (5, w596), (6, w597), (7, w598), (10, w599), (11, w224), (12, w600), (13, w601), (15, w602), (16, w228)]
private def b746 : Cert := .branch 7 [(0, w559), (1, w168), (2, w376), (3, w560), (4, w561), (5, w562), (6, w563), (9, w564), (10, b755), (11, w213), (12, w592), (14, b814), (15, w603), (16, w230)]
private def b832 : Cert := .branch 9 [(0, w605), (1, w233), (2, w441), (3, w606), (4, w533), (5, w607), (6, w608), (7, w609), (8, w610), (11, w240), (12, w611), (13, w612), (14, w613), (16, w244)]
private def b581 : Cert := .branch 4 [(0, w456), (1, w457), (2, w458), (3, w459), (7, b586), (8, w542), (9, b714), (10, w556), (11, w557), (12, w558), (13, b746), (14, w604), (15, b832), (16, w614)]
private def b43 : Cert := .branch 0 [(1, b44), (2, b311), (3, w453), (4, w454), (5, w455), (6, b581), (7, w615), (8, w616), (9, w617), (10, w618), (13, w619), (14, w620), (15, w621), (16, w622)]
private def b38 : Cert := .branch 12 [(0, w33), (3, w2), (4, w34), (5, w4), (6, b43), (7, w6), (8, w623), (9, w8), (10, w624), (11, w625), (13, w11), (14, w626), (15, w13), (16, w627)]
private def b34 : Cert := .branch 2 [(0, w31), (1, w32), (5, w18), (6, b38), (7, w20), (8, w628), (9, w22), (10, w629), (11, w630), (12, w631), (13, w26), (14, w632), (15, w28), (16, w633)]
private def b890 : Cert := .branch 6 [(0, w641), (1, w642), (2, w643), (3, w644), (4, w480), (5, w645), (9, w646), (10, w647), (11, w648), (12, w649), (13, w650), (14, w651), (15, w652), (16, w653)]
private def b913 : Cert := .branch 14 [(0, w659), (1, w660), (2, w661), (3, w662), (4, w546), (5, w663), (6, w664), (7, w665), (8, w666), (11, w667), (12, w668), (13, w669), (15, w670), (16, w671)]
private def b931 : Cert := .branch 13 [(0, w674), (1, w675), (2, w676), (3, w677), (4, w678), (5, w679), (6, w507), (7, w680), (10, w681), (11, w682), (12, w683), (14, w684), (15, w685), (16, w686)]
private def b906 : Cert := .branch 6 [(0, w655), (1, w642), (2, w656), (3, w644), (4, w657), (5, w658), (9, b913), (10, w647), (11, w672), (12, w673), (13, b931), (14, w651), (15, w687), (16, w653)]
private def b976 : Cert := .branch 9 [(0, w709), (1, w710), (2, w711), (3, w712), (4, w713), (5, w714), (6, w715), (7, w716), (8, w717), (11, w718), (12, w719), (13, w720), (14, w721), (16, w722)]
private def b963 : Cert := .branch 13 [(0, w697), (1, w698), (2, w699), (3, w700), (4, w701), (5, w702), (6, w703), (7, w704), (10, w705), (11, w706), (12, w707), (14, w708), (15, b976), (16, w723)]
private def b952 : Cert := .branch 6 [(0, w691), (1, w642), (2, w692), (3, w644), (4, w573), (5, w693), (9, w694), (10, w647), (11, w695), (12, w696), (13, b963), (14, w651), (15, w724), (16, w653)]
private def b996 : Cert := .branch 9 [(0, w726), (1, w727), (2, w728), (3, w729), (4, w730), (5, w731), (6, w732), (7, w733), (8, w734), (11, w735), (12, w736), (13, w737), (14, w738), (16, w739)]
private def b885 : Cert := .branch 3 [(0, w638), (1, w639), (2, w640), (6, w48), (7, b890), (8, w654), (9, b906), (10, w688), (11, w689), (12, w690), (13, b952), (14, w725), (15, b996), (16, w740)]
private def b1027 : Cert := .branch 14 [(0, w147), (1, w148), (2, w356), (3, w544), (4, w753), (5, w549), (6, w550), (7, w551), (8, w552), (11, w159), (12, w754), (13, w554), (15, w755), (16, w163)]
private def b1047 : Cert := .branch 9 [(0, w232), (1, w233), (2, w441), (3, w606), (4, w761), (5, w607), (6, w608), (7, w609), (8, w610), (11, w240), (12, w762), (13, w612), (14, w613), (16, w244)]
private def b1020 : Cert := .branch 4 [(0, w747), (1, w748), (2, w749), (3, w750), (7, w751), (8, w752), (9, b1027), (10, w756), (11, w757), (12, w758), (13, w759), (14, w760), (15, b1047), (16, w763)]
private def b1079 : Cert := .branch 9 [(0, w776), (1, w777), (2, w778), (3, w779), (4, w761), (5, w780), (6, w781), (7, w782), (8, w783), (11, w784), (12, w785), (13, w786), (14, w787), (16, w788)]
private def b1066 : Cert := .branch 13 [(0, w766), (1, w767), (2, w768), (3, w769), (4, w770), (5, w771), (6, w772), (7, w773), (10, w681), (11, w774), (12, w775), (14, w684), (15, b1079), (16, w789)]
private def b1096 : Cert := .branch 9 [(0, w790), (1, w777), (2, w778), (3, w779), (4, w761), (5, w780), (6, w781), (7, w782), (8, w791), (11, w784), (12, w792), (13, w786), (14, w793), (16, w788)]
private def b1013 : Cert := .branch 6 [(0, w741), (1, w742), (2, w743), (3, w744), (4, w745), (5, w746), (9, b1020), (10, w647), (11, w764), (12, w765), (13, b1066), (14, w651), (15, b1096), (16, w794)]
private def b880 : Cert := .branch 12 [(0, w637), (3, w2), (4, w34), (5, w4), (6, b885), (7, w6), (8, b1013), (9, w8), (10, w795), (11, w796), (13, w11), (14, w797), (15, w13), (16, w798)]
private def b1141 : Cert := .branch 14 [(0, w811), (1, w812), (2, w813), (3, w662), (4, w546), (5, w663), (6, w664), (7, w665), (8, w666), (11, w814), (12, w815), (13, w669), (15, w670), (16, w816)]
private def b1161 : Cert := .branch 9 [(0, w818), (1, w819), (2, w820), (3, w821), (4, w730), (5, w731), (6, w732), (7, w733), (8, w734), (11, w822), (12, w823), (13, w737), (14, w738), (16, w824)]
private def b1134 : Cert := .branch 3 [(0, w638), (1, w639), (2, w640), (6, w48), (7, w809), (8, w810), (9, b1141), (10, w688), (11, w689), (12, w690), (13, w817), (14, w725), (15, b1161), (16, w740)]
private def b1193 : Cert := .branch 9 [(0, w836), (1, w819), (2, w837), (3, w821), (4, w838), (5, w839), (6, w840), (7, w841), (8, w783), (11, w842), (12, w843), (13, w844), (14, w787), (16, w824)]
private def b1180 : Cert := .branch 13 [(0, w766), (1, w827), (2, w828), (3, w829), (4, w830), (5, w831), (6, w832), (7, w833), (10, w681), (11, w834), (12, w835), (14, w684), (15, b1193), (16, w845)]
private def b1210 : Cert := .branch 9 [(0, w846), (1, w819), (2, w837), (3, w821), (4, w838), (5, w839), (6, w840), (7, w841), (8, w791), (11, w842), (12, w843), (13, w844), (14, w793), (16, w824)]
private def b1127 : Cert := .branch 6 [(0, w741), (1, w804), (2, w805), (3, w806), (4, w807), (5, w808), (9, b1134), (10, w647), (11, w825), (12, w826), (13, b1180), (14, w651), (15, b1210), (16, w847)]
private def b1120 : Cert := .branch 12 [(0, w637), (3, w799), (4, w800), (5, w801), (6, w802), (7, w803), (8, b1127), (9, w848), (10, w795), (11, w796), (13, w849), (14, w797), (15, w850), (16, w798)]
private def b876 : Cert := .branch 2 [(0, w635), (1, w636), (5, w18), (6, b880), (7, w20), (8, b1120), (9, w22), (10, w851), (11, w852), (12, w853), (13, w26), (14, w854), (15, w28), (16, w855)]
private def b1271 : Cert := .branch 8 [(0, w869), (1, w870), (2, w871), (3, w872), (4, w488), (5, w873), (6, w874), (7, w875), (10, w876), (11, w877), (12, w878), (13, w879), (15, w880), (16, w881)]
private def b1259 : Cert := .branch 6 [(0, w641), (1, w866), (2, w643), (3, w867), (4, w480), (5, w645), (9, w646), (10, w868), (11, w648), (12, w649), (13, w650), (14, b1271), (15, w652), (16, w882)]
private def b1289 : Cert := .branch 8 [(0, w883), (1, w884), (2, w885), (3, w886), (4, w887), (5, w888), (6, w889), (7, w890), (10, w891), (11, w892), (12, w893), (13, w894), (15, w895), (16, w896)]
private def b1371 : Cert := .branch 9 [(0, w200), (1, w201), (2, w409), (3, w584), (4, w713), (5, w585), (6, w586), (7, w587), (8, w588), (11, w208), (12, w589), (13, w720), (14, w590), (16, w211)]
private def b1358 : Cert := .branch 13 [(0, w926), (1, w927), (2, w928), (3, w929), (4, w930), (5, w702), (6, w191), (7, w931), (10, w932), (11, w933), (12, w934), (14, w935), (15, b1371), (16, w936)]
private def b1347 : Cert := .branch 4 [(0, w917), (1, w918), (2, w919), (3, w920), (7, w921), (8, w752), (9, w922), (10, w923), (11, w924), (12, w925), (13, b1358), (14, w937), (15, w938), (16, w939)]
private def b1339 : Cert := .branch 5 [(0, w912), (1, w50), (2, w51), (3, w913), (4, w914), (8, w915), (9, w916), (10, b1347), (11, w98), (12, w99), (13, w940), (14, w941), (15, w942), (16, w103)]
private def b1330 : Cert := .branch 7 [(0, w109), (1, w909), (2, w318), (3, w910), (4, w514), (5, w515), (6, w516), (9, w911), (10, b1339), (11, w325), (12, w519), (14, w943), (15, w944), (16, w945)]
private def b1319 : Cert := .branch 6 [(0, w691), (1, w866), (2, w692), (3, w867), (4, w573), (5, w693), (9, w908), (10, w868), (11, w695), (12, w696), (13, b1330), (14, w946), (15, w724), (16, w882)]
private def b1307 : Cert := .branch 8 [(0, w900), (1, w884), (2, w901), (3, w886), (4, w902), (5, w903), (6, w904), (7, w905), (10, w891), (11, w906), (12, w907), (13, b1319), (15, w947), (16, w896)]
private def b1407 : Cert := .branch 9 [(0, w726), (1, w727), (2, w728), (3, w729), (4, w730), (5, w731), (6, w732), (7, w733), (8, w734), (11, w735), (12, w736), (13, w737), (14, w738), (16, w739)]
private def b1254 : Cert := .branch 3 [(0, w863), (1, w864), (2, w865), (6, w48), (7, b1259), (8, w654), (9, b1289), (10, w897), (11, w898), (12, w899), (13, b1307), (14, w948), (15, b1407), (16, w949)]
private def b1431 : Cert := .branch 8 [(0, w951), (1, w952), (2, w953), (3, w954), (4, w955), (5, w956), (6, w957), (7, w958), (10, w959), (11, w960), (12, w961), (13, w962), (15, w963), (16, w964)]
private def b1513 : Cert := .branch 9 [(0, w200), (1, w201), (2, w409), (3, w584), (4, w713), (5, w585), (6, w586), (7, w587), (8, w588), (11, w208), (12, w983), (13, w786), (14, w590), (16, w211)]
private def b1500 : Cert := .branch 13 [(0, w926), (1, w927), (2, w981), (3, w929), (4, w930), (5, w771), (6, w772), (7, w773), (10, w932), (11, w982), (12, w934), (14, w935), (15, b1513), (16, w936)]
private def b1489 : Cert := .branch 4 [(0, w917), (1, w918), (2, w979), (3, w920), (7, w921), (8, w752), (9, w922), (10, w923), (11, w980), (12, w925), (13, b1500), (14, w937), (15, w938), (16, w939)]
private def b1481 : Cert := .branch 5 [(0, w912), (1, w976), (2, w977), (3, w913), (4, w914), (8, w978), (9, w916), (10, b1489), (11, w984), (12, w99), (13, w940), (14, w941), (15, w942), (16, w985)]
private def b1472 : Cert := .branch 7 [(0, w109), (1, w974), (2, w318), (3, w975), (4, w514), (5, w515), (6, w516), (9, w911), (10, b1481), (11, w986), (12, w987), (14, w943), (15, w944), (16, w988)]
private def b1461 : Cert := .branch 3 [(0, w863), (1, w864), (2, w972), (6, w48), (7, w650), (8, w654), (9, w894), (10, w897), (11, w973), (12, w899), (13, b1472), (14, w948), (15, w989), (16, w949)]
private def b1449 : Cert := .branch 8 [(0, w951), (1, w967), (2, w953), (3, w968), (4, w969), (5, w970), (6, w957), (7, w971), (10, w959), (11, w960), (12, w961), (13, b1461), (15, w990), (16, w964)]
private def b1549 : Cert := .branch 9 [(0, w790), (1, w777), (2, w778), (3, w779), (4, w761), (5, w780), (6, w781), (7, w782), (8, w791), (11, w784), (12, w792), (13, w786), (14, w793), (16, w788)]
private def b1424 : Cert := .branch 6 [(0, w950), (1, w742), (2, w743), (3, w744), (4, w745), (5, w746), (9, b1431), (10, w965), (11, w764), (12, w966), (13, b1449), (14, w991), (15, b1549), (16, w794)]
private def b1582 : Cert := .branch 9 [(0, w1006), (1, w1007), (2, w1008), (3, w1009), (4, w1010), (5, w1011), (6, w1012), (7, w1013), (8, w1014), (11, w1015), (12, w1016), (13, w1017), (14, w1018), (16, w1019)]
private def b1569 : Cert := .branch 8 [(0, w994), (1, w995), (2, w996), (3, w997), (4, w998), (5, w999), (6, w1000), (7, w1001), (10, w1002), (11, w1003), (12, w1004), (13, w1005), (15, b1582), (16, w1020)]
private def b1249 : Cert := .branch 12 [(0, w862), (3, w2), (4, w34), (5, w4), (6, b1254), (7, w6), (8, b1424), (9, w8), (10, w992), (11, w993), (13, w11), (14, b1569), (15, w13), (16, w1021)]
private def b1615 : Cert := .branch 8 [(0, w1022), (1, w1023), (2, w1024), (3, w954), (4, w1025), (5, w956), (6, w957), (7, w1026), (10, w1027), (11, w1028), (12, w1029), (13, w1030), (15, w1031), (16, w1032)]
private def b1686 : Cert := .branch 9 [(0, w1053), (1, w819), (2, w1054), (3, w821), (4, w713), (5, w714), (6, w715), (7, w716), (8, w717), (11, w1055), (12, w1056), (13, w844), (14, w721), (16, w824)]
private def b1673 : Cert := .branch 13 [(0, w1045), (1, w1046), (2, w1047), (3, w1048), (4, w830), (5, w831), (6, w832), (7, w833), (10, w1049), (11, w1050), (12, w1051), (14, w1052), (15, b1686), (16, w1057)]
private def b1665 : Cert := .branch 5 [(0, w912), (1, w976), (2, w977), (3, w913), (4, w914), (8, w1044), (9, w916), (10, b1673), (11, w984), (12, w99), (13, w940), (14, w941), (15, w942), (16, w985)]
private def b1656 : Cert := .branch 7 [(0, w1039), (1, w1040), (2, w1041), (3, w1042), (4, w514), (5, w515), (6, w516), (9, w1043), (10, b1665), (11, w1058), (12, w1059), (14, w943), (15, w1060), (16, w1061)]
private def b1645 : Cert := .branch 3 [(0, w863), (1, w1035), (2, w972), (6, w48), (7, w1036), (8, w810), (9, w894), (10, w1037), (11, w973), (12, w1038), (13, b1656), (14, w1062), (15, w989), (16, w1063)]
private def b1633 : Cert := .branch 8 [(0, w1022), (1, w1023), (2, w1024), (3, w968), (4, w1025), (5, w970), (6, w957), (7, w1034), (10, w1027), (11, w1028), (12, w1029), (13, b1645), (15, w1064), (16, w1032)]
private def b1719 : Cert := .branch 9 [(0, w846), (1, w819), (2, w837), (3, w821), (4, w838), (5, w839), (6, w840), (7, w841), (8, w791), (11, w842), (12, w843), (13, w844), (14, w793), (16, w824)]
private def b1608 : Cert := .branch 6 [(0, w950), (1, w804), (2, w805), (3, w806), (4, w807), (5, w808), (9, b1615), (10, w1033), (11, w825), (12, w826), (13, b1633), (14, w1065), (15, b1719), (16, w847)]
private def b1752 : Cert := .branch 9 [(0, w1070), (1, w1071), (2, w1072), (3, w1009), (4, w1010), (5, w1011), (6, w1012), (7, w1013), (8, w1014), (11, w1073), (12, w843), (13, w1017), (14, w1074), (16, w1075)]
private def b1739 : Cert := .branch 8 [(0, w1022), (1, w1066), (2, w1067), (3, w997), (4, w998), (5, w999), (6, w1000), (7, w1001), (10, w1068), (11, w1069), (12, w1029), (13, w1005), (15, b1752), (16, w1076)]
private def b1601 : Cert := .branch 12 [(0, w862), (3, w799), (4, w800), (5, w801), (6, w802), (7, w803), (8, b1608), (9, w848), (10, w992), (11, w993), (13, w849), (14, b1739), (15, w850), (16, w1021)]
private def b1788 : Cert := .branch 9 [(0, w1090), (1, w1091), (2, w1092), (3, w1093), (4, w1094), (5, w1095), (6, w1096), (7, w1097), (8, w1098), (11, w1099), (12, w1100), (13, w1101), (14, w1018), (16, w1102)]
private def b1775 : Cert := .branch 8 [(0, w994), (1, w1080), (2, w953), (3, w1081), (4, w1082), (5, w1083), (6, w1084), (7, w1085), (10, w1086), (11, w1087), (12, w1088), (13, w1089), (15, b1788), (16, w1103)]
private def b1245 : Cert := .branch 2 [(0, w860), (1, w861), (5, w18), (6, b1249), (7, w20), (8, b1601), (9, w22), (10, w1077), (11, w1078), (12, w1079), (13, w26), (14, b1775), (15, w28), (16, w1104)]
private def b0 : Cert := .branch 15 [(1, w0), (2, b2), (3, w15), (4, b18), (5, w30), (6, b34), (7, w634), (8, b876), (9, w856), (11, w857), (12, w858), (13, w859), (14, b1245), (16, w1105)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private lemma cert_ok : checkCert 18 [] b0 = true := rfl

private lemma main_proof :
    ∀ M : List (List ℕ), M.length = 17 →
      (∀ v : ℕ, v < 17 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  exact checkCert_sound hM (fun _ h => by cases h) cert_ok

end PEqualNP.Outside.L_lib_29323_aux

theorem PEqualNP.Outside.L_lib_29323 : (
  let N : List (List ℕ) := [[11, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 13], [9, 14], [10, 15], [0, 16], [1, 2, 12], [1, 2], [8, 9], [9, 10], [0, 10], [0, 1]]
  ∀ M : List (List ℕ), M.length = 17 →
    (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) :=
  PEqualNP.Outside.L_lib_29323_aux.main_proof
