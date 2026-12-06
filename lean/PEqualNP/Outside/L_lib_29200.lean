import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29200_aux

private def baseN : List (List ℕ) :=
  [[8, 9], [0, 3], [4, 5], [2, 4], [5, 10], [6, 11], [7, 12],
   [0, 1], [3, 4, 9], [3, 4], [5, 6], [6, 7], [1, 7]]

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
    lassoOk added 1 p1 p2 && lassoOk added 2 q1 q2 && disjLists (p1 ++ p2) (q1 ++ q2)
  | fuel + 1, added, .branch v cases =>
    Nat.ble (v + 1) 13 && Nat.ble (baseN.getD v []).length 2 &&
      checkAllW added v cases (checkCert fuel) 13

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
    (hM : ∀ v : ℕ, v < 13 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    {fuel : ℕ} {added : List (ℕ × ℕ)} (hadd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    {c : Cert} (hchk : checkCert fuel added c = true) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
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
    have hedge : ∀ u v : ℕ, u < 13 → edgeOk added u v = true → v ∈ M.getD u [] := by
      intro u v hu he
      unfold edgeOk at he
      simp only [Bool.or_eq_true, memN_iff, memPair_iff] at he
      rcases he with hbase | hmem
      · exact (hM u hu).1 v hbase
      · exact hadd (u, v) hmem
    have hlt : ∀ u v : ℕ, u < 13 → edgeOk added u v = true → v < 13 := by
      intro u v hu he
      exact ((hM u hu).2.1 v (hedge u v hu he)).1
    have hp_lt : ∀ i : ℕ, evalLasso p1 p2 i < 13 := by
      intro i
      induction i with
      | zero => rw [hp0]; omega
      | succ k ih => exact hlt _ _ ih (hpedge k)
    have hq_lt : ∀ i : ℕ, evalLasso q1 q2 i < 13 := by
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
    have hv : v < 13 := by have := Nat.le_of_ble_eq_true hvlt; omega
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

private def w0 : Cert := .win [1] [0, 8, 3] [] [2, 4, 5, 6, 7]
private def w1 : Cert := .win [] [1, 0, 8, 4, 10, 6, 12] [] [2, 5, 11, 7, 3]
private def w2 : Cert := .win [1] [0, 8, 3] [2] [4, 5, 6, 7]
private def w3 : Cert := .win [1] [0, 8, 3] [2, 4] [5, 6, 7]
private def w4 : Cert := .win [1] [0, 8, 3] [2, 4, 5] [6, 7]
private def w5 : Cert := .win [1] [0, 9, 3] [2] [4, 5, 6, 7, 8]
private def w6 : Cert := .win [1] [0, 8, 3] [2] [4, 5, 6, 7, 9]
private def w7 : Cert := .win [1] [0, 8, 3] [2, 4] [5, 6, 7, 10]
private def w8 : Cert := .win [1] [0, 8, 3] [2, 4, 5] [6, 7, 11]
private def w9 : Cert := .win [1] [0, 8, 3] [2, 4, 5, 6] [7, 12]
private def w10 : Cert := .win [] [1, 3] [2] [4, 5, 6, 7, 0, 8]
private def w11 : Cert := .win [] [1, 3, 5, 6, 7] [2] [4, 10, 0, 8]
private def w12 : Cert := .win [] [1, 3, 5, 11, 7] [2] [4, 10, 6, 12, 0, 8]
private def w13 : Cert := .win [] [1, 0, 8, 3, 4, 10] [] [2, 5, 6, 12]
private def w14 : Cert := .win [] [1, 0, 8, 4, 10] [] [2, 5, 6, 12, 3]
private def w15 : Cert := .win [1] [0, 8, 3, 5, 11, 7] [2] [4, 10, 6, 12]
private def w16 : Cert := .win [] [1, 0, 8, 3, 4, 10] [2] [5, 6, 12]
private def w17 : Cert := .win [] [1, 0, 8, 3, 4, 10] [2, 5] [6, 12]
private def w18 : Cert := .win [1] [0, 9, 3, 5, 11, 7] [2] [4, 10, 6, 12, 8]
private def w19 : Cert := .win [1] [0, 8, 3, 5, 11, 7] [2] [4, 10, 6, 12, 9]
private def w20 : Cert := .win [1] [0, 8, 3, 5, 11, 7] [2, 4] [10, 6, 12]
private def w21 : Cert := .win [] [1, 0, 8, 3, 4, 10] [2, 5] [6, 12, 11]
private def w22 : Cert := .win [1] [0, 8, 3, 5, 6, 7] [] [2, 4, 10]
private def w23 : Cert := .win [1] [0, 8, 9] [] [2, 4, 10, 3]
private def w24 : Cert := .win [] [1, 0, 8, 9] [] [2, 4, 10, 3]
private def w25 : Cert := .win [1] [3, 4, 10] [] [2, 5, 6, 7, 0, 8, 9]
private def w26 : Cert := .win [1] [0, 8, 9, 5, 6, 7] [] [2, 4, 10, 3]
private def w27 : Cert := .win [1] [0, 8, 9, 6, 7] [] [2, 4, 10, 3]
private def w28 : Cert := .win [1] [0, 8, 9, 7] [] [2, 4, 10, 3]
private def w29 : Cert := .win [1, 0] [8, 9] [] [2, 4, 10, 3]
private def w30 : Cert := .win [] [1, 3, 5, 6, 7] [2] [4, 0, 8]
private def w31 : Cert := .win [] [1, 3, 4] [2] [5, 6, 7, 0, 8, 9, 10]
private def w32 : Cert := .win [1] [0, 8, 3, 5, 6, 7] [] [2, 4]
private def w33 : Cert := .win [1] [0, 8, 9, 10, 5, 6, 7] [] [2, 4, 3]
private def w34 : Cert := .win [] [1, 3, 4, 6, 12] [2] [5, 11, 7, 0, 8, 9, 10]
private def w35 : Cert := .win [] [1, 3, 5, 6, 12] [2] [4, 7, 0, 8]
private def w36 : Cert := .win [1] [0, 9, 3, 5, 6, 7] [2] [4, 8]
private def w37 : Cert := .win [1] [0, 8, 3, 5, 6, 7] [2] [4, 9]
private def w38 : Cert := .win [] [1, 3, 5, 6, 12] [2] [4, 11, 7, 0, 8]
private def w39 : Cert := .win [] [1, 3, 4, 12] [2] [5, 6, 7, 0, 8, 9, 10]
private def w40 : Cert := .win [1] [0, 8, 9, 11, 6, 7] [] [2, 4, 10, 3]
private def w41 : Cert := .win [] [1, 0, 8, 9, 12] [] [2, 4, 10, 3]
private def w42 : Cert := .win [1] [0, 8, 3, 5, 6, 7] [2] [4, 10]
private def w43 : Cert := .win [] [1, 3, 5, 6, 12] [2] [4, 10, 7, 0, 8]
private def w44 : Cert := .win [1] [0, 9, 3, 5, 6, 7] [2] [4, 10, 8]
private def w45 : Cert := .win [1] [0, 8, 3, 5, 6, 7] [2] [4, 10, 9]
private def w46 : Cert := .win [] [1, 3, 5, 6, 12] [2] [4, 10, 11, 7, 0, 8]
private def w47 : Cert := .win [] [1, 3, 5, 11, 7] [2] [4, 10, 6, 0, 8]
private def w48 : Cert := .win [] [1, 3, 5, 6] [2] [4, 10, 12, 7, 0, 8]
private def w49 : Cert := .win [] [1, 0, 8, 3, 4, 10, 12] [] [2, 5, 6]
private def w50 : Cert := .win [] [1, 0, 8, 4, 10, 12] [] [2, 5, 6, 3]
private def w51 : Cert := .win [1] [0, 8, 3, 5, 11, 7] [2] [4, 10, 6]
private def w52 : Cert := .win [] [1, 0, 8, 3, 4, 10, 12] [2] [5, 6]
private def w53 : Cert := .win [1] [0, 9, 3, 5, 11, 7] [2] [4, 10, 6, 8]
private def w54 : Cert := .win [1] [0, 8, 3, 5, 11, 7] [2] [4, 10, 6, 9]
private def w55 : Cert := .win [1] [0, 8, 3, 5, 11, 7] [2, 4] [10, 6]
private def w56 : Cert := .win [] [1, 0, 8, 3, 4, 10, 12] [2, 5] [6, 11]
private def w57 : Cert := .win [] [1, 3, 6, 12] [2] [4, 5, 11, 7, 0, 8]
private def w58 : Cert := .win [] [1, 3, 7] [2] [4, 5, 6, 12, 0, 8]
private def w59 : Cert := .win [1] [0, 8, 3, 7] [] [2, 4, 5, 6, 12]
private def w60 : Cert := .win [] [1, 3, 7] [2] [4, 5, 11, 0, 8]
private def w61 : Cert := .win [] [1, 3, 7] [2] [4, 5, 0, 8]
private def w62 : Cert := .win [] [1, 3, 7] [2] [4, 5, 6, 0, 8]
private def w63 : Cert := .win [1] [0, 8, 9] [] [2, 4, 5, 6, 12, 3]
private def w64 : Cert := .win [] [1, 0, 8, 9] [] [2, 4, 5, 6, 12, 3]
private def w65 : Cert := .win [] [1, 3, 4, 10, 6] [] [2, 5, 11, 7, 0, 8, 9]
private def w66 : Cert := .win [] [1, 0, 8, 9, 5] [] [2, 4, 10, 6, 12, 3]
private def w67 : Cert := .win [1] [0, 8, 4, 10] [] [2, 5, 6, 12, 3]
private def w68 : Cert := .win [1] [0, 8, 3, 7] [] [2, 4, 10]
private def w69 : Cert := .win [] [1, 0, 8, 9, 6] [] [2, 4, 10, 3]
private def w70 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 10]
private def w71 : Cert := .win [1] [0, 8, 4, 10, 7] [] [2, 5, 6, 12, 3]
private def w72 : Cert := .win [1, 0] [8, 4, 10] [] [2, 5, 6, 12, 3]
private def w73 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 10, 9]
private def w74 : Cert := .win [] [1, 0, 8, 4, 10, 11] [] [2, 5, 6, 12, 3]
private def w75 : Cert := .win [] [1, 0, 8, 9, 6] [] [2, 4, 10, 12, 3]
private def w76 : Cert := .win [1] [0, 8, 9, 7] [] [2, 4, 5, 6, 12, 3]
private def w77 : Cert := .win [1, 0] [8, 9] [] [2, 4, 5, 6, 12, 3]
private def w78 : Cert := .win [1] [0, 8, 4] [] [2, 5, 6, 12, 3]
private def w79 : Cert := .win [] [1, 0, 8, 4] [] [2, 5, 6, 12, 3]
private def w80 : Cert := .win [1] [0, 8, 3, 7] [] [2, 4]
private def w81 : Cert := .win [] [1, 0, 8, 9, 10, 5] [] [2, 4, 3]
private def w82 : Cert := .win [] [1, 0, 8, 9, 10, 5] [] [2, 4, 6, 12, 3]
private def w83 : Cert := .win [1] [0, 8, 4, 7] [] [2, 5, 6, 12, 3]
private def w84 : Cert := .win [1, 0] [8, 4] [] [2, 5, 6, 12, 3]
private def w85 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 9]
private def w86 : Cert := .win [] [1, 0, 8, 4, 11] [] [2, 5, 6, 12, 3]
private def w87 : Cert := .win [] [1, 0, 8, 9, 10, 5] [] [2, 4, 12, 3]
private def w88 : Cert := .win [] [1, 0, 8, 9, 11] [] [2, 4, 5, 6, 12, 3]
private def w89 : Cert := .win [] [1, 3, 4, 10, 6] [2, 5, 11] [7, 0, 8, 9, 12]
private def w90 : Cert := .win [1] [0, 8, 3, 7] [] [2, 4, 5, 6]
private def w91 : Cert := .win [1] [0, 8, 4, 10] [] [2, 5, 6, 3]
private def w92 : Cert := .win [] [1, 0, 8, 4, 10] [] [2, 5, 6, 3]
private def w93 : Cert := .win [1] [0, 8, 9] [] [2, 4, 5, 6, 3]
private def w94 : Cert := .win [] [1, 0, 8, 9] [] [2, 4, 5, 6, 3]
private def w95 : Cert := .win [] [1, 0, 8, 9, 5] [] [2, 4, 10, 3]
private def w96 : Cert := .win [1] [0, 8, 9, 7] [] [2, 4, 5, 6, 3]
private def w97 : Cert := .win [1, 0] [8, 9] [] [2, 4, 5, 6, 3]
private def w98 : Cert := .win [1] [0, 8, 4] [] [2, 5, 6, 3]
private def w99 : Cert := .win [] [1, 0, 8, 4] [] [2, 5, 6, 3]
private def w100 : Cert := .win [] [1, 0, 8, 9, 10, 5] [] [2, 4, 6, 3]
private def w101 : Cert := .win [1] [0, 8, 4, 7] [] [2, 5, 6, 3]
private def w102 : Cert := .win [1, 0] [8, 4] [] [2, 5, 6, 3]
private def w103 : Cert := .win [] [1, 0, 8, 4, 11] [] [2, 5, 6, 3]
private def w104 : Cert := .win [] [1, 0, 8, 4, 12] [] [2, 5, 6, 3]
private def w105 : Cert := .win [] [1, 0, 8, 9, 11] [] [2, 4, 5, 6, 3]
private def w106 : Cert := .win [] [1, 0, 8, 9, 12] [] [2, 4, 5, 6, 3]
private def w107 : Cert := .win [1] [0, 8, 4, 10, 7] [] [2, 5, 6, 3]
private def w108 : Cert := .win [1, 0] [8, 4, 10] [] [2, 5, 6, 3]
private def w109 : Cert := .win [] [1, 0, 8, 4, 10, 11] [] [2, 5, 6, 3]
private def w110 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 5, 6]
private def w111 : Cert := .win [1] [0, 8, 3, 7] [2, 4] [5, 6]
private def w112 : Cert := .win [1] [0, 9, 3, 7] [2] [4, 5, 6, 8]
private def w113 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 5, 6, 9]
private def w114 : Cert := .win [1] [0, 8, 3, 7] [2, 4] [5, 6, 10]
private def w115 : Cert := .win [1] [0, 8, 3, 7] [2, 4, 5] [6, 11]
private def w116 : Cert := .win [1] [0, 8, 3, 4, 10, 6, 7] [] [2, 5]
private def w117 : Cert := .win [1] [0, 8, 4, 10, 6, 7] [] [2, 5, 3]
private def w118 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 5]
private def w119 : Cert := .win [] [1, 3, 4, 10, 6] [] [2, 5, 7, 0, 8, 9]
private def w120 : Cert := .win [1] [0, 8, 9, 5, 7] [] [2, 4, 10, 6, 12, 3]
private def w121 : Cert := .win [] [1, 0, 8, 9, 10, 5, 6] [] [2, 4, 3]
private def w122 : Cert := .win [1] [0, 8, 9, 10, 5, 7] [] [2, 4, 6, 12, 3]
private def w123 : Cert := .win [] [1, 0, 8, 9, 10, 5, 6] [] [2, 4, 12, 3]
private def w124 : Cert := .win [] [1, 3, 4, 10, 6] [2, 5] [7, 0, 8, 9, 12]
private def w125 : Cert := .win [1] [0, 8, 9, 10, 5, 7] [] [2, 4, 6, 3]
private def w126 : Cert := .win [1] [0, 9, 3, 7] [2] [4, 5, 8]
private def w127 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 5, 9]
private def w128 : Cert := .win [1] [0, 8, 3, 7] [2, 4] [5, 10]
private def w129 : Cert := .win [1] [0, 8, 4, 10, 6, 7] [] [2, 5, 12, 3]
private def w130 : Cert := .win [1] [0, 8, 3, 4, 10, 6, 7] [] [2, 5, 11]
private def w131 : Cert := .win [1] [0, 8, 4, 10, 6, 7] [] [2, 5, 11, 3]
private def w132 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 5, 11]
private def w133 : Cert := .win [1] [0, 8, 3, 4, 10, 6, 7] [2] [5, 11]
private def w134 : Cert := .win [1] [0, 9, 3, 7] [2] [4, 5, 11, 8]
private def w135 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 5, 11, 9]
private def w136 : Cert := .win [1] [0, 8, 3, 7] [2, 4] [5, 11, 10]
private def w137 : Cert := .win [1] [0, 8, 4, 10, 6, 7] [] [2, 5, 11, 12, 3]
private def w138 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 5, 6, 12]
private def w139 : Cert := .win [1] [0, 8, 3, 7] [2, 4] [5, 6, 12]
private def w140 : Cert := .win [1] [0, 8, 3, 7] [2, 4, 5] [6, 12]
private def w141 : Cert := .win [1] [0, 9, 3, 7] [2] [4, 5, 6, 12, 8]
private def w142 : Cert := .win [1] [0, 8, 3, 7] [2] [4, 5, 6, 12, 9]
private def w143 : Cert := .win [1] [0, 8, 3, 7] [2, 4] [5, 6, 12, 10]
private def w144 : Cert := .win [1] [0, 8, 3, 7] [2, 4, 5] [6, 12, 11]
private def w145 : Cert := .win [1] [3, 8] [2] [4, 5, 6, 7, 0, 9]
private def w146 : Cert := .win [1] [3, 9] [2] [4, 5, 6, 7, 0, 8]
private def w147 : Cert := .win [] [1, 3, 10, 6, 12] [2] [4, 5, 11, 7, 0, 8]
private def w148 : Cert := .win [] [1, 3, 11, 6, 7] [2] [4, 5, 0, 8]
private def w149 : Cert := .win [] [1, 3, 11, 7] [2] [4, 5, 6, 12, 0, 8]
private def w150 : Cert := .win [1] [0, 8, 3, 11, 7] [] [2, 4, 5, 6, 12]
private def w151 : Cert := .win [1] [0, 8, 3, 11, 6, 7] [] [2, 4, 10]
private def w152 : Cert := .win [1] [0, 8, 3, 11, 6, 7] [] [2, 4]
private def w153 : Cert := .win [1] [0, 8, 3, 11, 6, 7] [2] [4, 9]
private def w154 : Cert := .win [1] [0, 8, 4, 11, 7] [] [2, 5, 6, 12, 3]
private def w155 : Cert := .win [1] [0, 8, 3, 11, 6, 7] [2] [4, 10]
private def w156 : Cert := .win [1] [0, 8, 3, 11, 6, 7] [2] [4, 10, 9]
private def w157 : Cert := .win [1] [0, 8, 4, 10, 11, 7] [] [2, 5, 6, 12, 3]
private def w158 : Cert := .win [] [1, 3, 11, 7] [2] [4, 5, 6, 0, 8]
private def w159 : Cert := .win [] [1, 3, 11, 6] [2] [4, 10, 12, 7, 0, 8]
private def w160 : Cert := .win [1] [0, 8, 3, 11, 7] [2] [4, 5, 6]
private def w161 : Cert := .win [1] [0, 9, 3, 11, 7] [2] [4, 5, 6, 8]
private def w162 : Cert := .win [1] [0, 8, 3, 11, 7] [2] [4, 5, 6, 9]
private def w163 : Cert := .win [1] [0, 8, 3, 11, 7] [2, 4] [5, 6, 10]
private def w164 : Cert := .win [1] [0, 8, 3, 11, 7] [2] [4, 5, 6, 12]
private def w165 : Cert := .win [1] [0, 8, 3, 11, 7] [2, 4] [5, 6, 12]
private def w166 : Cert := .win [1] [0, 8, 3, 11, 7] [2, 4, 5] [6, 12]
private def w167 : Cert := .win [1] [0, 9, 3, 11, 7] [2] [4, 5, 6, 12, 8]
private def w168 : Cert := .win [1] [0, 8, 3, 11, 7] [2] [4, 5, 6, 12, 9]
private def w169 : Cert := .win [1] [0, 8, 3, 11, 7] [2, 4] [5, 6, 12, 10]
private def w170 : Cert := .win [1] [0, 8, 3, 4, 10] [2, 5] [6, 12, 11]
private def w171 : Cert := .win [1, 0, 8] [3, 4, 10] [2, 5] [6, 12, 11]
private def w172 : Cert := .win [1, 0, 8, 3] [4, 10] [2, 5] [6, 12, 11]
private def w173 : Cert := .win [1] [0, 8, 3, 4, 10, 7] [2, 5] [6, 12, 11]
private def w174 : Cert := .win [1, 0] [8, 3, 4, 10] [2, 5] [6, 12, 11]
private def w175 : Cert := .win [1, 0, 8] [3, 4, 10, 9] [2, 5] [6, 12, 11]
private def w176 : Cert := .win [1] [0, 8, 9] [2, 4, 5] [6, 12, 11]
private def w177 : Cert := .win [] [1, 0, 8, 9] [2, 4, 5] [6, 12, 11]
private def w178 : Cert := .win [] [1, 0, 8, 9, 5] [2, 4, 10] [6, 12, 11]
private def w179 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6] [] [2, 5, 11, 7]
private def w180 : Cert := .win [] [1, 0, 8, 4, 10, 6] [] [2, 5, 11, 7, 3]
private def w181 : Cert := .win [] [1, 0, 8, 9, 6] [2] [4, 5, 11, 7]
private def w182 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6] [2] [5, 11, 7]
private def w183 : Cert := .win [1] [0, 8, 3, 4, 10, 11] [2, 5] [6, 7]
private def w184 : Cert := .win [] [1, 0, 8, 3, 4, 10, 11] [2, 5] [6, 7]
private def w185 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6] [] [2, 5, 11]
private def w186 : Cert := .win [1, 0, 8] [3, 4, 10, 11] [2, 5] [6, 7]
private def w187 : Cert := .win [1, 0, 8, 3] [4, 10, 11] [2, 5] [6, 7]
private def w188 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6] [2] [5, 11]
private def w189 : Cert := .win [1, 0] [8, 3, 4, 10, 11] [2, 5] [6, 7]
private def w190 : Cert := .win [1, 0, 8] [3, 4, 10, 11, 9] [2, 5] [6, 7]
private def w191 : Cert := .win [1, 0, 8, 3, 4] [10, 11] [2, 5] [6, 7]
private def w192 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6] [2, 5] [11, 12]
private def w193 : Cert := .win [] [1, 0, 9, 4, 10, 6] [] [2, 5, 11, 7, 8, 3]
private def w194 : Cert := .win [] [1, 0, 8, 4, 10, 6] [] [2, 5, 11, 7, 9, 3]
private def w195 : Cert := .win [] [1, 0, 8, 9, 6] [2, 4] [5, 11, 7, 10]
private def w196 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6] [2, 5] [11, 7]
private def w197 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6] [2, 5, 11] [7, 12]
private def w198 : Cert := .win [1] [0, 8, 9, 7] [2, 4, 5] [6, 12, 11]
private def w199 : Cert := .win [1, 0] [8, 9] [2, 4, 5] [6, 12, 11]
private def w200 : Cert := .win [1] [0, 8, 3, 4] [2, 5] [6, 12, 11]
private def w201 : Cert := .win [] [1, 0, 8, 3, 4] [2, 5] [6, 12, 11]
private def w202 : Cert := .win [] [1, 0, 8, 3, 11, 6] [] [2, 4]
private def w203 : Cert := .win [1, 0, 8] [3, 4] [2, 5] [6, 12, 11]
private def w204 : Cert := .win [] [1, 0, 8, 9, 10, 5] [2, 4] [6, 12, 11]
private def w205 : Cert := .win [1] [0, 8, 3, 4, 7] [2, 5] [6, 12, 11]
private def w206 : Cert := .win [1, 0] [8, 3, 4] [2, 5] [6, 12, 11]
private def w207 : Cert := .win [1, 0, 8] [3, 4, 9] [2, 5] [6, 12, 11]
private def w208 : Cert := .win [] [1, 0, 8, 9, 10, 5] [2, 4] [11, 6, 12]
private def w209 : Cert := .win [] [1, 0, 8, 9, 10, 5] [2, 4] [12, 11, 6]
private def w210 : Cert := .win [] [1, 3, 4, 10, 6] [2, 5] [11, 7, 0, 8, 9]
private def w211 : Cert := .win [1] [0, 8, 3, 4, 10, 11, 7] [] [2, 5, 6]
private def w212 : Cert := .win [1] [0, 8, 4, 10, 11, 7] [] [2, 5, 6, 3]
private def w213 : Cert := .win [1] [0, 8, 3, 4, 10, 11, 7] [2] [5, 6]
private def w214 : Cert := .win [1] [0, 8, 9] [2, 4, 5] [6, 11]
private def w215 : Cert := .win [] [1, 0, 8, 9] [2, 4, 5] [6, 11]
private def w216 : Cert := .win [] [1, 3, 4, 10, 6, 12] [] [2, 5, 11, 7, 0, 8, 9]
private def w217 : Cert := .win [] [1, 0, 8, 9, 5] [2, 4, 10] [6, 11]
private def w218 : Cert := .win [] [1, 3, 4, 5] [2] [0, 8, 9, 6, 7]
private def w219 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6, 12] [] [2, 5, 11, 7]
private def w220 : Cert := .win [1] [0, 8, 3, 11] [2] [4, 5, 6, 7]
private def w221 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6, 12] [2] [5, 11, 7]
private def w222 : Cert := .win [1] [0, 9, 3, 11] [2] [4, 5, 6, 7, 8]
private def w223 : Cert := .win [1] [0, 8, 3, 4, 10, 11] [2, 5] [6, 7, 9]
private def w224 : Cert := .win [1] [0, 8, 3, 11] [2, 4] [5, 6, 7, 10]
private def w225 : Cert := .win [] [1, 0, 8, 3, 4, 10, 6, 12] [2, 5] [11, 7]
private def w226 : Cert := .win [1] [0, 8, 3, 4, 10, 11] [2, 5, 6] [7, 12]
private def w227 : Cert := .win [] [1, 3, 4, 10, 11] [2, 5] [6, 7, 0, 8, 9]
private def w228 : Cert := .win [1] [0, 8, 9, 6, 7] [2] [4, 5, 11]
private def w229 : Cert := .win [1] [0, 9, 4, 10, 6, 7] [] [2, 5, 11, 8, 3]
private def w230 : Cert := .win [1] [0, 8, 4, 10, 6, 7] [] [2, 5, 11, 9, 3]
private def w231 : Cert := .win [1] [0, 8, 9, 6, 7] [2, 4] [5, 11, 10]
private def w232 : Cert := .win [1] [0, 8, 3, 4, 10, 6, 7] [2, 5] [11, 12]
private def w233 : Cert := .win [] [1, 0, 8, 4, 5] [] [2, 3]
private def w234 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2] [6, 11]
private def w235 : Cert := .win [] [1, 3, 4, 5] [2] [7, 0, 8, 9, 6]
private def w236 : Cert := .win [] [1, 0, 9, 4, 5] [] [2, 8, 3]
private def w237 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2, 9] [6, 11]
private def w238 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2, 10] [6, 11]
private def w239 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2] [11, 6]
private def w240 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2, 12] [11, 6]
private def w241 : Cert := .win [1] [0, 8, 9, 7] [2, 4, 5] [6, 11]
private def w242 : Cert := .win [1, 0] [8, 9] [2, 4, 5] [6, 11]
private def w243 : Cert := .win [1] [0, 8, 3, 4] [2, 5] [6, 11]
private def w244 : Cert := .win [] [1, 0, 8, 3, 4] [2, 5] [6, 11]
private def w245 : Cert := .win [1, 0, 8, 3] [11, 6] [] [2, 4]
private def w246 : Cert := .win [1, 0, 8] [3, 4] [2, 5] [6, 11]
private def w247 : Cert := .win [] [1, 0, 8, 9, 10, 5] [2, 4] [6, 11]
private def w248 : Cert := .win [1] [0, 8, 3, 4, 7] [2, 5] [6, 11]
private def w249 : Cert := .win [1, 0] [8, 3, 4] [2, 5] [6, 11]
private def w250 : Cert := .win [1, 0, 8] [3, 4, 9] [2, 5] [6, 11]
private def w251 : Cert := .win [] [1, 0, 8, 9, 10, 5] [2, 4] [11, 6]
private def w252 : Cert := .win [] [1, 0, 8, 3, 4, 12] [2, 5] [6, 11]
private def w253 : Cert := .win [] [1, 3, 4, 10, 6, 12] [2, 5] [11, 7, 0, 8, 9]
private def w254 : Cert := .win [] [1, 0, 8, 9, 12] [2, 4, 5] [6, 11]
private def w255 : Cert := .win [1] [0, 8, 3, 11, 6, 7] [2] [4, 5]
private def w256 : Cert := .win [] [1, 3, 11, 6, 12] [2] [4, 5, 7, 0, 8]
private def w257 : Cert := .win [1] [0, 9, 3, 11, 6, 7] [2] [4, 5, 8]
private def w258 : Cert := .win [1] [0, 8, 3, 11, 6, 7] [2] [4, 5, 9]
private def w259 : Cert := .win [1] [0, 8, 3, 11, 6, 7] [2, 4] [5, 10]
private def w260 : Cert := .win [] [1, 3, 11, 6] [2] [4, 5, 12, 7, 0, 8]
private def w261 : Cert := .win [1] [0, 8, 3, 11, 7] [] [2, 4, 5, 6]
private def w262 : Cert := .win [1] [3, 11, 6] [2] [4, 5, 12, 7, 0, 8]
private def w263 : Cert := .win [1] [0, 8, 3, 11, 7] [2, 4] [5, 6]
private def w264 : Cert := .win [1, 3] [11, 6] [2] [4, 5, 12, 7, 0, 8]
private def w265 : Cert := .win [] [1, 3, 12] [2] [4, 5, 6, 7, 0, 8]
private def w266 : Cert := .win [] [1, 4, 10, 6, 12] [] [2, 5, 11, 7, 0, 8, 3]
private def w267 : Cert := .win [] [1, 5, 6, 7] [] [2, 4, 10, 0, 8, 3]
private def w268 : Cert := .win [] [1, 5, 11, 7] [] [2, 4, 10, 6, 12, 0, 8, 3]
private def w269 : Cert := .win [] [1, 5, 11, 7] [2] [4, 10, 6, 12]
private def w270 : Cert := .win [] [1, 0, 9, 4, 10] [] [2, 5, 6, 12, 8, 3]
private def w271 : Cert := .win [] [1, 0, 8, 4, 10] [] [2, 5, 6, 12, 9, 3]
private def w272 : Cert := .win [] [1, 5, 11, 7] [2, 4] [10, 6, 12]
private def w273 : Cert := .win [] [1, 5, 6, 7] [] [2, 4, 10]
private def w274 : Cert := .win [] [1, 5, 6, 7] [] [2, 4, 10, 3]
private def w275 : Cert := .win [] [1, 5, 6, 7] [2] [4, 10]
private def w276 : Cert := .win [] [1, 5, 6, 12] [] [2, 4, 10, 7, 0, 8, 3]
private def w277 : Cert := .win [] [1, 5, 6, 7] [] [2, 4, 10, 8, 3]
private def w278 : Cert := .win [] [1, 5, 6, 7] [] [2, 4, 10, 9, 3]
private def w279 : Cert := .win [] [1, 5, 6, 12] [] [2, 4, 10, 11, 7, 0, 8, 3]
private def w280 : Cert := .win [] [1, 5, 11, 7] [] [2, 4, 10, 6, 0, 8, 3]
private def w281 : Cert := .win [] [1, 5, 6] [] [2, 4, 10, 12, 7, 0, 8, 3]
private def w282 : Cert := .win [] [1, 5, 11, 7] [2] [4, 10, 6]
private def w283 : Cert := .win [] [1, 0, 9, 4, 10, 12] [] [2, 5, 6, 8, 3]
private def w284 : Cert := .win [] [1, 0, 8, 4, 10, 12] [] [2, 5, 6, 9, 3]
private def w285 : Cert := .win [] [1, 5, 11, 7] [2, 4] [10, 6]
private def w286 : Cert := .win [] [1, 6, 12] [] [2, 4, 5, 11, 7, 0, 8, 3]
private def w287 : Cert := .win [] [1, 7] [] [2, 4, 5, 6, 12, 0, 8, 3]
private def w288 : Cert := .win [] [1, 7] [] [2, 4, 5, 6, 12]
private def w289 : Cert := .win [] [1, 7] [] [2, 4, 5, 6, 12, 3]
private def w290 : Cert := .win [] [1, 7] [2] [4, 5, 6, 12]
private def w291 : Cert := .win [] [1, 7] [2, 4] [5, 6, 12]
private def w292 : Cert := .win [] [1, 7] [2, 4, 5] [6, 12]
private def w293 : Cert := .win [] [1, 7] [] [2, 4, 5, 6, 12, 8, 3]
private def w294 : Cert := .win [] [1, 7] [] [2, 4, 5, 6, 12, 9, 3]
private def w295 : Cert := .win [] [1, 7] [2, 4] [5, 6, 12, 10]
private def w296 : Cert := .win [] [1, 7] [2, 4, 5] [6, 12, 11]
private def w297 : Cert := .win [] [1, 8, 4, 10, 6, 12] [] [2, 5, 11, 7, 0, 9, 3]
private def w298 : Cert := .win [] [1, 9, 4, 10, 6, 12] [] [2, 5, 11, 7, 0, 8, 3]
private def w299 : Cert := .win [] [1, 10, 6, 12] [] [2, 4, 5, 11, 7, 0, 8, 3]
private def w300 : Cert := .win [] [1, 11, 7] [] [2, 4, 5, 6, 12, 0, 8, 3]
private def w301 : Cert := .win [] [1, 11, 7] [] [2, 4, 5, 6, 12]
private def w302 : Cert := .win [] [1, 11, 7] [] [2, 4, 5, 6, 12, 3]
private def w303 : Cert := .win [] [1, 11, 7] [2] [4, 5, 6, 12]
private def w304 : Cert := .win [] [1, 11, 7] [2, 4] [5, 6, 12]
private def w305 : Cert := .win [] [1, 11, 7] [2, 4, 5] [6, 12]
private def w306 : Cert := .win [] [1, 11, 7] [] [2, 4, 5, 6, 12, 8, 3]
private def w307 : Cert := .win [] [1, 11, 7] [] [2, 4, 5, 6, 12, 9, 3]
private def w308 : Cert := .win [] [1, 11, 7] [2, 4] [5, 6, 12, 10]
private def w309 : Cert := .win [1] [0, 8, 3] [2, 4, 5] [6, 12, 11]
private def w310 : Cert := .win [] [1, 0, 8, 3] [2, 4, 5] [6, 12, 11]
private def w311 : Cert := .win [1] [0, 8, 3, 5] [2, 4, 10] [6, 12, 11]
private def w312 : Cert := .win [] [1, 0, 8, 3, 5] [2, 4, 10] [6, 12, 11]
private def w313 : Cert := .win [1, 0, 8] [3, 5] [2, 4, 10] [6, 12, 11]
private def w314 : Cert := .win [] [1, 11, 6, 7] [2] [4, 5]
private def w315 : Cert := .win [1] [0, 8, 3, 5, 7] [2, 4, 10] [6, 12, 11]
private def w316 : Cert := .win [1, 0] [8, 3, 5] [2, 4, 10] [6, 12, 11]
private def w317 : Cert := .win [1, 0, 8] [3, 5, 9] [2, 4, 10] [6, 12, 11]
private def w318 : Cert := .win [] [1, 11, 6, 7] [2, 4] [5, 10]
private def w319 : Cert := .win [] [1, 3, 5, 12] [2] [4, 10, 6, 7, 0, 8]
private def w320 : Cert := .win [1, 0] [8, 3] [2, 4, 5] [6, 12, 11]
private def w321 : Cert := .win [1, 0, 8] [3, 9] [2, 4, 5] [6, 12, 11]
private def w322 : Cert := .win [] [1, 11, 6, 7] [] [2, 0, 8, 3]
private def w323 : Cert := .win [] [1, 0, 8, 3, 11, 6] [] [2, 4, 10]
private def w324 : Cert := .win [1] [0, 8, 3, 11] [2] [4, 5, 6, 7, 9]
private def w325 : Cert := .win [] [1, 3, 11] [2] [4, 5, 6, 7, 0, 8]
private def w326 : Cert := .win [] [1, 0, 8, 4, 10, 6] [] [2, 5, 11, 3]
private def w327 : Cert := .win [1] [11, 4, 10] [] [2, 5, 6, 7, 0, 8, 3]
private def w328 : Cert := .win [] [1, 0, 9, 4, 10, 6] [] [2, 5, 11, 8, 3]
private def w329 : Cert := .win [] [1, 0, 8, 4, 10, 6] [] [2, 5, 11, 9, 3]
private def w330 : Cert := .win [1, 3] [11, 10] [2] [4, 5, 6, 7, 0, 8]
private def w331 : Cert := .win [] [1, 11, 7] [] [2, 4, 5, 6, 3]
private def w332 : Cert := .win [1] [0, 8, 3, 4, 10] [2, 5] [6, 11]
private def w333 : Cert := .win [] [1, 0, 8, 3, 4, 10] [2, 5] [6, 11]
private def w334 : Cert := .win [1, 0, 8, 3] [11, 6] [] [2, 4, 10]
private def w335 : Cert := .win [1, 0, 8] [3, 4, 10] [2, 5] [6, 11]
private def w336 : Cert := .win [1, 0, 8, 3] [4, 10] [2, 5] [6, 11]
private def w337 : Cert := .win [1] [0, 8, 3, 4, 10, 7] [2, 5] [6, 11]
private def w338 : Cert := .win [1, 0] [8, 3, 4, 10] [2, 5] [6, 11]
private def w339 : Cert := .win [1, 0, 8] [3, 4, 10, 9] [2, 5] [6, 11]
private def w340 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2] [6, 12, 11]
private def w341 : Cert := .win [] [1, 11, 6, 12] [] [2, 7, 0, 8, 3]
private def w342 : Cert := .win [] [1, 0, 8, 4, 5] [] [2, 9, 3]
private def w343 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2, 10] [6, 12, 11]
private def w344 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2] [11, 6, 12]
private def w345 : Cert := .win [] [1, 0, 8, 3, 4, 5] [2] [12, 11, 6]
private def w346 : Cert := .win [] [1, 12] [] [2, 4, 5, 6, 7, 0, 8, 3]
private def b2 : Cert := .branch 7 [(2, w0), (3, w1), (4, w2), (5, w3), (6, w4), (8, w5), (9, w6), (10, w7), (11, w8), (12, w9)]
private def b16 : Cert := .branch 12 [(0, w12), (2, w13), (3, w14), (4, w15), (5, w16), (6, w17), (8, w18), (9, w19), (10, w20), (11, w21)]
private def b36 : Cert := .branch 4 [(0, w30), (1, w31), (2, w32), (3, w33), (6, w34), (7, w35), (8, w36), (9, w37), (11, w38), (12, w39)]
private def b28 : Cert := .branch 9 [(0, w23), (1, w24), (2, w25), (5, w26), (6, w27), (7, w28), (8, w29), (10, b36), (11, w40), (12, w41)]
private def b54 : Cert := .branch 6 [(0, w47), (1, w48), (2, w49), (3, w50), (4, w51), (5, w52), (8, w53), (9, w54), (10, w55), (11, w56)]
private def b14 : Cert := .branch 10 [(0, w11), (1, b16), (2, w22), (3, b28), (4, w42), (7, w43), (8, w44), (9, w45), (11, w46), (12, b54)]
private def b80 : Cert := .branch 10 [(0, w67), (1, w14), (2, w68), (3, w69), (4, w70), (7, w71), (8, w72), (9, w73), (11, w74), (12, w75)]
private def b93 : Cert := .branch 4 [(0, w78), (1, w79), (2, w80), (3, w81), (6, w82), (7, w83), (8, w84), (9, w85), (11, w86), (12, w87)]
private def b75 : Cert := .branch 9 [(0, w63), (1, w64), (2, w65), (5, w66), (6, b80), (7, w76), (8, w77), (10, b93), (11, w88), (12, w89)]
private def b119 : Cert := .branch 4 [(0, w98), (1, w99), (2, w80), (3, w81), (6, w100), (7, w101), (8, w102), (9, w85), (11, w103), (12, w104)]
private def b111 : Cert := .branch 9 [(0, w93), (1, w94), (2, w25), (5, w95), (6, w27), (7, w96), (8, w97), (10, b119), (11, w105), (12, w106)]
private def b107 : Cert := .branch 10 [(0, w91), (1, w92), (2, w68), (3, b111), (4, w70), (7, w107), (8, w108), (9, w73), (11, w109), (12, w50)]
private def b73 : Cert := .branch 6 [(0, w62), (1, b75), (2, w90), (3, b107), (4, w110), (5, w111), (8, w112), (9, w113), (10, w114), (11, w115)]
private def b154 : Cert := .branch 10 [(0, w67), (1, w14), (2, w68), (3, w69), (4, w70), (7, w71), (8, w72), (9, w73), (11, w74), (12, w75)]
private def b167 : Cert := .branch 4 [(0, w78), (1, w79), (2, w80), (3, w121), (6, w122), (7, w83), (8, w84), (9, w85), (11, w86), (12, w123)]
private def b149 : Cert := .branch 9 [(0, w63), (1, w64), (2, w119), (5, w120), (6, b154), (7, w76), (8, w77), (10, b167), (11, w88), (12, w124)]
private def b193 : Cert := .branch 4 [(0, w98), (1, w99), (2, w80), (3, w33), (6, w125), (7, w101), (8, w102), (9, w85), (11, w103), (12, w104)]
private def b185 : Cert := .branch 9 [(0, w93), (1, w94), (2, w25), (5, w26), (6, w27), (7, w96), (8, w97), (10, b193), (11, w105), (12, w106)]
private def b181 : Cert := .branch 10 [(0, w91), (1, w92), (2, w68), (3, b185), (4, w70), (7, w107), (8, w108), (9, w73), (11, w109), (12, w50)]
private def b147 : Cert := .branch 6 [(0, w62), (1, b149), (2, w90), (3, b181), (4, w110), (5, w111), (8, w112), (9, w113), (10, w114), (11, w115)]
private def b71 : Cert := .branch 5 [(0, w61), (1, b73), (2, w116), (3, w117), (4, w118), (7, b147), (8, w126), (9, w127), (10, w128), (12, w129)]
private def b69 : Cert := .branch 11 [(0, w60), (1, b71), (2, w130), (3, w131), (4, w132), (5, w133), (8, w134), (9, w135), (10, w136), (12, w137)]
private def b66 : Cert := .branch 12 [(0, w58), (2, w59), (3, b69), (4, w138), (5, w139), (6, w140), (8, w141), (9, w142), (10, w143), (11, w144)]
private def b257 : Cert := .branch 4 [(0, w78), (1, w79), (2, w152), (3, w81), (6, w82), (7, w83), (8, w84), (9, w153), (11, w154), (12, w87)]
private def b249 : Cert := .branch 9 [(0, w63), (1, w64), (2, w25), (5, w95), (6, w27), (7, w76), (8, w77), (10, b257), (11, w40), (12, w41)]
private def b275 : Cert := .branch 6 [(0, w158), (1, w159), (2, w49), (3, w50), (4, w160), (5, w52), (8, w161), (9, w162), (10, w163), (11, w56)]
private def b245 : Cert := .branch 10 [(0, w67), (1, w14), (2, w151), (3, b249), (4, w155), (7, w71), (8, w72), (9, w156), (11, w157), (12, b275)]
private def b313 : Cert := .branch 11 [(0, w183), (1, w184), (2, w185), (3, w186), (4, w187), (5, w188), (8, w189), (9, w190), (10, w191), (12, w192)]
private def b308 : Cert := .branch 7 [(2, w179), (3, w180), (4, w181), (5, w182), (6, b313), (8, w193), (9, w194), (10, w195), (11, w196), (12, w197)]
private def b331 : Cert := .branch 4 [(0, w200), (1, w201), (2, w202), (3, w203), (6, w204), (7, w205), (8, w206), (9, w207), (11, w208), (12, w209)]
private def b303 : Cert := .branch 9 [(0, w176), (1, w177), (2, w65), (5, w178), (6, b308), (7, w198), (8, w199), (10, b331), (11, w210), (12, w89)]
private def b359 : Cert := .branch 7 [(2, w219), (3, w1), (4, w220), (5, w221), (6, w183), (8, w222), (9, w223), (10, w224), (11, w225), (12, w226)]
private def b358 : Cert := .branch 11 [(0, b359), (1, w227), (2, w130), (3, w131), (4, w228), (5, w133), (8, w229), (9, w230), (10, w231), (12, w232)]
private def b356 : Cert := .branch 2 [(0, w218), (1, b358), (3, w233), (6, w234), (7, w235), (8, w236), (9, w237), (10, w238), (11, w239), (12, w240)]
private def b389 : Cert := .branch 4 [(0, w243), (1, w244), (2, w245), (3, w246), (6, w247), (7, w248), (8, w249), (9, w250), (11, w251), (12, w252)]
private def b351 : Cert := .branch 9 [(0, w214), (1, w215), (2, w216), (5, w217), (6, b356), (7, w241), (8, w242), (10, b389), (11, w253), (12, w254)]
private def b301 : Cert := .branch 6 [(0, w158), (1, b303), (2, w211), (3, w212), (4, w160), (5, w213), (8, w161), (9, w162), (10, w163), (11, b351)]
private def b402 : Cert := .branch 6 [(0, w158), (1, w159), (2, w49), (3, w50), (4, w160), (5, w52), (8, w161), (9, w162), (10, w163), (11, w56)]
private def b292 : Cert := .branch 10 [(0, w170), (1, w21), (2, w151), (3, w171), (4, w172), (7, w173), (8, w174), (9, w175), (11, b301), (12, b402)]
private def b242 : Cert := .branch 12 [(0, w149), (2, w150), (3, b245), (4, w164), (5, w165), (6, w166), (8, w167), (9, w168), (10, w169), (11, b292)]
private def b420 : Cert := .branch 6 [(0, w158), (1, w260), (2, w261), (3, w262), (4, w160), (5, w263), (8, w161), (9, w162), (10, w163), (11, w264)]
private def b240 : Cert := .branch 5 [(0, w148), (1, b242), (2, w116), (3, w117), (4, w255), (7, w256), (8, w257), (9, w258), (10, w259), (12, b420)]
private def b1 : Cert := .branch 3 [(0, b2), (1, w10), (5, b14), (6, w57), (7, b66), (8, w145), (9, w146), (10, w147), (11, b240), (12, w265)]
private def b435 : Cert := .branch 12 [(0, w268), (2, w13), (3, w14), (4, w269), (5, w16), (6, w17), (8, w270), (9, w271), (10, w272), (11, w21)]
private def b453 : Cert := .branch 6 [(0, w280), (1, w281), (2, w49), (3, w50), (4, w282), (5, w52), (8, w283), (9, w284), (10, w285), (11, w56)]
private def b433 : Cert := .branch 10 [(0, w267), (1, b435), (2, w273), (3, w274), (4, w275), (7, w276), (8, w277), (9, w278), (11, w279), (12, b453)]
private def b465 : Cert := .branch 12 [(0, w287), (2, w288), (3, w289), (4, w290), (5, w291), (6, w292), (8, w293), (9, w294), (10, w295), (11, w296)]
private def b492 : Cert := .branch 5 [(0, w311), (1, w312), (2, w116), (3, w313), (4, w314), (7, w315), (8, w316), (9, w317), (10, w318), (12, w319)]
private def b524 : Cert := .branch 7 [(2, w179), (3, w180), (4, w220), (5, w182), (6, w183), (8, w222), (9, w324), (10, w224), (11, w196), (12, w197)]
private def b523 : Cert := .branch 11 [(0, b524), (1, w325), (2, w185), (3, w326), (4, w327), (5, w188), (8, w328), (9, w329), (10, w330), (12, w192)]
private def b514 : Cert := .branch 10 [(0, w170), (1, w21), (2, w323), (3, w171), (4, w172), (7, w173), (8, w174), (9, w175), (11, b523), (12, w159)]
private def b562 : Cert := .branch 7 [(2, w219), (3, w1), (4, w220), (5, w221), (6, w183), (8, w222), (9, w324), (10, w224), (11, w225), (12, w226)]
private def b561 : Cert := .branch 11 [(0, b562), (1, w325), (2, w130), (3, w131), (4, w327), (5, w133), (8, w229), (9, w230), (10, w330), (12, w232)]
private def b552 : Cert := .branch 10 [(0, w332), (1, w333), (2, w334), (3, w335), (4, w336), (7, w337), (8, w338), (9, w339), (11, b561), (12, w56)]
private def b512 : Cert := .branch 6 [(0, w158), (1, b514), (2, w261), (3, w331), (4, w160), (5, w263), (8, w161), (9, w162), (10, w163), (11, b552)]
private def b510 : Cert := .branch 2 [(0, w322), (1, b512), (3, w233), (6, w340), (7, w341), (8, w236), (9, w342), (10, w343), (11, w344), (12, w345)]
private def b598 : Cert := .branch 6 [(0, w158), (1, w260), (2, w261), (3, w262), (4, w160), (5, w263), (8, w161), (9, w162), (10, w163), (11, w264)]
private def b508 : Cert := .branch 5 [(0, w148), (1, b510), (2, w116), (3, w117), (4, w255), (7, w256), (8, w257), (9, w258), (10, w259), (12, b598)]
private def b489 : Cert := .branch 3 [(0, w309), (1, w310), (5, b492), (6, w57), (7, w144), (8, w320), (9, w321), (10, w147), (11, b508), (12, w265)]
private def b479 : Cert := .branch 12 [(0, w300), (2, w301), (3, w302), (4, w303), (5, w304), (6, w305), (8, w306), (9, w307), (10, w308), (11, b489)]
private def b0 : Cert := .branch 1 [(2, b1), (4, w266), (5, b433), (6, w286), (7, b465), (8, w297), (9, w298), (10, w299), (11, b479), (12, w346)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private lemma cert_ok : checkCert 15 [] b0 = true := rfl

private lemma main_proof :
    ∀ M : List (List ℕ), M.length = 13 →
      (∀ v : ℕ, v < 13 → (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  exact checkCert_sound hM (fun _ h => by cases h) cert_ok

end PEqualNP.Outside.L_lib_29200_aux

theorem PEqualNP.Outside.L_lib_29200 : (
  let N : List (List ℕ) := [[8, 9], [0, 3], [4, 5], [2, 4], [5, 10], [6, 11], [7, 12], [0, 1], [3, 4, 9], [3, 4], [5, 6], [6, 7], [1, 7]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) :=
  PEqualNP.Outside.L_lib_29200_aux.main_proof
