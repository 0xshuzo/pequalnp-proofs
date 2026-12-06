import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30105_aux

def N : List (List ℕ) :=
  [[1, 5], [5, 11], [3, 8], [4, 10], [0, 5], [6, 7], [7, 12],
   [2, 13], [3, 9], [3, 4], [0, 4], [5, 6], [2, 7], [2, 3]]

def nx (len back : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if nx len back i + 1 < len then nx len back i + 1 else back

theorem nx_lt (len back : ℕ) (h : back < len) : ∀ i, nx len back i < len := by
  intro i
  induction i with
  | zero => simp [nx]; omega
  | succ i ih => simp only [nx]; split_ifs <;> omega

theorem getD_mem_of_lt {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, getElem?_pos l i hi]
  simp

def isBaseArc (u v : ℕ) : Bool :=
  decide (u < 14) && (N.getD u []).contains v

def hasArc (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  isBaseArc u v || E.contains (u, v)

def checkLasso (E : List (ℕ × ℕ)) (w : List ℕ) (back start : ℕ) : Bool :=
  decide (0 < w.length) && decide (back < w.length) && (w.getD 0 0 == start) &&
  (List.range w.length).all fun k =>
    hasArc E (w.getD k 0) (w.getD (if k + 1 < w.length then k + 1 else back) 0)

def checkPair (E : List (ℕ × ℕ)) (w1 : List ℕ) (b1 : ℕ) (w2 : List ℕ) (b2 : ℕ) : Bool :=
  checkLasso E w1 b1 0 && checkLasso E w2 b2 1 &&
  w1.all fun x => !w2.contains x

theorem mem_of_hasArc {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    {E : List (ℕ × ℕ)} (hE : ∀ p ∈ E, p.2 ∈ M.getD p.1 [])
    {u v : ℕ} (h : hasArc E u v = true) : v ∈ M.getD u [] := by
  simp only [hasArc, Bool.or_eq_true, isBaseArc, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_eq_mem] at h
  rcases h with ⟨hu, hv⟩ | hmem
  · exact (hM u hu).1 v hv
  · exact hE (u, v) hmem

theorem n {M : List (List ℕ)} : ∀ p ∈ ([] : List (ℕ × ℕ)), p.2 ∈ M.getD p.1 [] := by
  intro p hp
  simp at hp

theorem c {M : List (List ℕ)} {u v : ℕ} {E : List (ℕ × ℕ)}
    (h : v ∈ M.getD u []) (hE : ∀ p ∈ E, p.2 ∈ M.getD p.1 []) :
    ∀ p ∈ (u, v) :: E, p.2 ∈ M.getD p.1 [] := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact hE p hp

theorem ok {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    {E : List (ℕ × ℕ)} (hE : ∀ p ∈ E, p.2 ∈ M.getD p.1 [])
    (w1 : List ℕ) (b1 : ℕ) (w2 : List ℕ) (b2 : ℕ)
    (hok : checkPair E w1 b1 w2 b2 = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [checkPair, checkLasso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.contains_eq_mem, decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨⟨⟨hl1, hb1⟩, hs1⟩, ha1⟩, ⟨⟨⟨hl2, hb2⟩, hs2⟩, ha2⟩⟩, hdisj⟩
  refine ⟨fun i => w1.getD (nx w1.length b1 i) 0, fun i => w2.getD (nx w2.length b2 i) 0,
    hs1, hs2, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · exact mem_of_hasArc hM hE (ha1 _ (nx_lt w1.length b1 hb1 i))
  · exact mem_of_hasArc hM hE (ha2 _ (nx_lt w2.length b2 hb2 i))
  · intro heq
    beta_reduce at heq
    have h1 : w1.getD (nx w1.length b1 i) 0 ∈ w1 := getD_mem_of_lt w1 0 _ (nx_lt w1.length b1 hb1 i)
    have h2 : w2.getD (nx w2.length b2 j) 0 ∈ w2 := getD_mem_of_lt w2 0 _ (nx_lt w2.length b2 hb2 j)
    rw [heq] at h1
    exact hdisj _ h1 h2

theorem extra (M : List (List ℕ)) (v : ℕ) (hv : (N.getD v []).length ≤ 2)
    (_hsub : ∀ w ∈ N.getD v [], w ∈ M.getD v []) (hbd : ∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v)
    (hc : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w ∈ M.getD v [], w ∉ N.getD v [] ∧ w < 14 ∧ w ≠ v := by
  by_contra hno
  push Not at hno
  have hs : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    exact (hbd w hw).2 (hno w hw hn (hbd w hw).1)
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le (N.getD v [])
  omega

theorem opts0 : ∀ w, w < 14 → w ∉ N.getD 0 [] → w ≠ 0 → w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 0 [] → (x : ℕ) ≠ 0 → (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts1 : ∀ w, w < 14 → w ∉ N.getD 1 [] → w ≠ 1 → w = 0 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 1 [] → (x : ℕ) ≠ 1 → (x : ℕ) = 0 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts2 : ∀ w, w < 14 → w ∉ N.getD 2 [] → w ≠ 2 → w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 2 [] → (x : ℕ) ≠ 2 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts3 : ∀ w, w < 14 → w ∉ N.getD 3 [] → w ≠ 3 → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 3 [] → (x : ℕ) ≠ 3 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts4 : ∀ w, w < 14 → w ∉ N.getD 4 [] → w ≠ 4 → w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 4 [] → (x : ℕ) ≠ 4 → (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts5 : ∀ w, w < 14 → w ∉ N.getD 5 [] → w ≠ 5 → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 5 [] → (x : ℕ) ≠ 5 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts6 : ∀ w, w < 14 → w ∉ N.getD 6 [] → w ≠ 6 → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 6 [] → (x : ℕ) ≠ 6 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts7 : ∀ w, w < 14 → w ∉ N.getD 7 [] → w ≠ 7 → w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 7 [] → (x : ℕ) ≠ 7 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 := by decide
  exact key ⟨w, hw⟩

theorem opts8 : ∀ w, w < 14 → w ∉ N.getD 8 [] → w ≠ 8 → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 8 [] → (x : ℕ) ≠ 8 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts9 : ∀ w, w < 14 → w ∉ N.getD 9 [] → w ≠ 9 → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 9 [] → (x : ℕ) ≠ 9 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts10 : ∀ w, w < 14 → w ∉ N.getD 10 [] → w ≠ 10 → w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 10 [] → (x : ℕ) ≠ 10 → (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts11 : ∀ w, w < 14 → w ∉ N.getD 11 [] → w ≠ 11 → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 12 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 11 [] → (x : ℕ) ≠ 11 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 12 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts12 : ∀ w, w < 14 → w ∉ N.getD 12 [] → w ≠ 12 → w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 13 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 12 [] → (x : ℕ) ≠ 12 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 13 := by decide
  exact key ⟨w, hw⟩

theorem opts13 : ∀ w, w < 14 → w ∉ N.getD 13 [] → w ≠ 13 → w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 := by
  intro w hw
  have key : ∀ x : Fin 14, (x : ℕ) ∉ N.getD 13 [] → (x : ℕ) ≠ 13 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 ∨ (x : ℕ) = 10 ∨ (x : ℕ) = 11 ∨ (x : ℕ) = 12 := by decide
  exact key ⟨w, hw⟩

set_option maxHeartbeats 2000000 in
theorem sub_19 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 7 ∈ M.getD 4 [])
    (h9 : 7 ∈ M.getD 9 [])
    (h0 : 2 ∈ M.getD 0 [])
    (h12 : 0 ∈ M.getD 12 [])
    (h5 : 2 ∈ M.getD 5 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
  rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
    rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     ·
      obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
      rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 10] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 10, 8] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 10, 9] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
     ·
      obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
      rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3, 5] 1 [1, 11, 6, 7, 13, 10, 4] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3, 6] 0 [1, 5, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3, 8] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3, 9] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 2, 3, 4, 7] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 3, 4, 7, 2] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 4, 7, 2, 3] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     ·
      obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
      rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 5, 7, 13] 0 [1, 6, 12, 2, 3, 10] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 5, 7, 13] 0 [1, 6, 12, 2, 3, 10, 8] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 5, 7, 13] 0 [1, 6, 12, 2, 3, 10, 9] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h10 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
     ·
      obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
      rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3, 5] 1 [1, 6, 7, 13, 10, 4] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3, 6] 0 [1, 5, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3, 8] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 3, 9] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 (c h3 n)))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 (c h13 n))))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 8, 3, 4, 7, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 9, 3, 4, 7, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 10, 4, 7, 2, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 12, 2, 3, 4, 7] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 13, 2, 3, 4, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 2, 3, 4, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 3, 4, 7, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 4, 7, 2, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 7, 2, 3, 4] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 8, 3, 4, 7, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 9, 3, 4, 7, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 10, 4, 7, 2, 3] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 13, 2, 3, 4, 7] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 3, 4] 0 [1, 5, 6] 0 (by decide)
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
    rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
     rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 2, 3, 10] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 2, 3, 10, 8] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 2, 3, 10, 9] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10, 12] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
    ·
     obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
     rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3, 5] 1 [1, 11, 6, 7, 13, 10, 4] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3, 6] 1 [1, 5, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3, 8] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3, 9] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 12] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6, 12] 0 [1, 11, 3, 4, 7, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6, 12] 0 [1, 11, 4, 7, 2, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6, 12] 0 [1, 11, 7, 2, 3, 4] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6, 12] 0 [1, 11, 8, 3, 4, 7, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6, 12] 0 [1, 11, 9, 3, 4, 7, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6, 12] 0 [1, 11, 10, 4, 7, 2, 3] 3 (by decide)
   ·
    obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
    rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
     rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 2, 3, 10] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 2, 3, 10, 8] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 5, 7, 13] 0 [1, 11, 6, 2, 3, 10, 9] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10, 12] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h10 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
    ·
     obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
     rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3, 5] 1 [1, 11, 6, 7, 13, 10, 4] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3, 6] 1 [1, 5, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3, 8] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 3, 9] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 12] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 (c h11 n))))))) [0, 5, 6, 12] 0 [1, 11, 13, 2, 3, 4, 7] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 3, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 3, 4] 0 [1, 5, 6] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 10, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 11] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 (c h6 n)))))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 13, 3, 4] 1 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_18 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 10 ∈ M.getD 4 [])
    (h9 : 5 ∈ M.getD 9 [])
    (h12 : 5 ∈ M.getD 12 [])
    (h11 : 0 ∈ M.getD 11 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
  rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
  ·
   obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
   rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
    rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 5, 2, 8, 9] 1 [1, 11, 6, 7, 13, 3, 4, 10] 6 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 7, 13, 10] 0 [1, 5, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 9] 1 (by decide)
    ·
     obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
     rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3] 0 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3] 3 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 12, 2, 8, 9, 4] 0 [1, 5, 7, 13, 3] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3] 1 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3] 2 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3, 8] 4 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3, 9] 4 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 12] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 3, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7, 8, 9] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7, 9] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 10] 0 [1, 5, 13, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 11] 0 [1, 5, 13, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 12] 2 [1, 5, 13, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 n)))))) [0, 5, 6, 12] 1 [1, 2, 3, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 3, 4, 10] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 4, 10] 1 (by decide)
   ·
    obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
    rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 5] 0 [1, 6, 7, 2, 3, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 5, 2, 8, 9] 1 [1, 6, 7, 13, 3, 4, 10] 5 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 7, 13] 0 [1, 6, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 6, 7, 13, 10] 0 [1, 5, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h13 n)))))))) [0, 5, 3, 4] 0 [1, 6, 7, 13, 12] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 9] 1 (by decide)
    ·
     obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
     rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3] 0 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 5, 10] 0 [1, 6, 7, 2, 3] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3] 3 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 12, 2, 8, 9, 4] 0 [1, 5, 7, 13, 3] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3] 1 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3] 2 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3, 8] 4 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 6, 7, 2, 3, 9] 4 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 5, 10] 0 [1, 6, 7, 2, 3, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 5, 10] 0 [1, 6, 7, 2, 3, 12] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h3 n)))))))) [0, 5, 10] 0 [1, 6, 7, 2, 3, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 n))))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7] 0 [1, 6, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 3, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7] 1 [1, 6, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7, 8, 9] 1 [1, 6, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7, 9] 1 [1, 6, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 10] 0 [1, 5, 13, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 5, 7, 11] 0 [1, 6, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h5 (c h7 n)))))))) [0, 6, 7, 12] 2 [1, 5, 13, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 n)))))) [0, 5, 6, 12] 1 [1, 7, 2, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 n)))))) [0, 5, 6, 12] 1 [1, 8, 3, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 n)))))) [0, 5, 6, 12] 1 [1, 9, 3, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 10, 4] 1 (by decide)
   ·
    obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
    rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 6] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 5, 6, 2, 8, 9] 1 [1, 12, 7, 13, 3, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 6, 3, 4] 0 [1, 5, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 6, 4] 0 [1, 5, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 5, 6] 1 [1, 12, 2, 3, 4, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 5, 6, 8, 9] 1 [1, 12, 2, 3, 4, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 5, 6, 9] 1 [1, 12, 2, 3, 4, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 (c h6 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h1 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 13, 3, 4, 10] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
  ·
   obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
   rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
    rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 1 (by decide)
     ·
      obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
      rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3, 6] 0 [1, 5, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3, 8] 3 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3, 9] 3 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     ·
      obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
      rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 2, 3, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 8, 3, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 9] 1 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 10] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 13, 12] 1 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 2, 3, 4, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 3, 4, 10] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 4, 10] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 5, 7, 13] 0 [1, 6, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 1 (by decide)
     ·
      obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
      rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3, 6] 0 [1, 5, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3, 8] 3 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3, 9] 3 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h3 n))))))))) [0, 12, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     ·
      obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
      rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5] 0 [1, 6, 7, 2, 3, 4, 10] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 2, 3, 4] 0 [1, 6, 7, 13, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 3, 4] 0 [1, 6, 7, 13, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 4] 0 [1, 6, 7, 13, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 8, 3, 4] 0 [1, 6, 7, 13, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 9] 1 [1, 6, 7, 2, 3, 4, 10] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 10] 0 [1, 6, 7, 13, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 11] 0 [1, 6, 7, 2, 3, 4, 10] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 12] 1 [1, 6, 7, 2, 3, 4, 10] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 (c h13 (c h5 n))))))))) [0, 5, 13, 12] 1 [1, 6, 7, 2, 3, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 7, 2, 3, 4, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 8, 3, 4, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 9, 3, 4, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 10, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 12, 2, 3, 4, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h1 n))))))) [0, 5, 6] 0 [1, 13, 2, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 12, 7, 13, 3, 4] 0 [1, 5, 6, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 6] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4, 10] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_17 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 7 ∈ M.getD 4 [])
    (h9 : 7 ∈ M.getD 9 [])
    (h0 : 2 ∈ M.getD 0 [])
    (h12 : 0 ∈ M.getD 12 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
  rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 2, 3, 4] 0 [1, 5] 0 (by decide)
  · exact sub_19 M hM h4 h9 h0 h12 h5
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 2, 8, 9, 7] 1 [1, 5, 10, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 5, 12] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 (c h5 n))))) [0, 2, 8, 9, 7] 1 [1, 5, 13, 3, 4] 1 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_16 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 10 ∈ M.getD 4 [])
    (h9 : 5 ∈ M.getD 9 [])
    (h12 : 5 ∈ M.getD 12 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
  rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sub_18 M hM h4 h9 h12 h11
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 2, 3, 4, 10] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 3, 4, 10] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 4, 10] 2 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 7, 2, 3, 4, 10] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 8, 3, 4, 10] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 9, 3, 4, 10] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 10, 4] 2 (by decide)
  ·
   obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
   rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 2, 8, 9] 1 [1, 11, 12, 7, 13, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 8, 9] 1 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 9] 1 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4, 10] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 13, 3, 4, 10] 4 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_15 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 7 ∈ M.getD 4 [])
    (h9 : 7 ∈ M.getD 9 [])
    (h0 : 2 ∈ M.getD 0 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
  rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sub_17 M hM h4 h9 h0 h12
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 12, 3, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 12, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 2 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 12, 10, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 12, 11] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 (c h12 n)))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 12, 13, 3, 4] 1 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_14 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 13 ∈ M.getD 4 [])
    (h9 : 13 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
  rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
   rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 12, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
    rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 6, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 6, 7, 11] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 6, 7, 12] 2 [1, 5, 13, 2, 3, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
  ·
   obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
   rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 13] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 13, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
  ·
   obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
   rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 13] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 13, 8] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 13, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
   ·
    obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
    rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 11, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     ·
      obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
      rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 2, 3, 4, 13] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 3, 4, 13, 2] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 4, 13, 2, 3] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 8, 3, 4, 13, 2] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 9, 3, 4, 13, 2] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 10, 4, 13, 2, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 13, 2, 3, 4] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     ·
      obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
      rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 n))))))) [0, 11, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 n))))))) [0, 11, 6, 12, 3, 4] 0 [1, 5, 7, 2, 8, 9, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 n))))))) [0, 11, 6, 12, 4] 0 [1, 5, 7, 2, 8, 9, 13] 3 (by decide)
      ·
       obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
       rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 7] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       ·
        obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
        rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 2, 3, 4] 0 [1, 11, 12, 7] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 8, 3, 4] 0 [1, 11, 12, 7] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 9, 4] 0 [1, 11, 12, 7] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 10] 0 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 11, 12, 7] 1 [1, 5, 6, 13, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 5, 6, 12] 1 [1, 11, 13, 2, 3, 4] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
      ·
       obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
       rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 2] 2 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 9, 13] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 2] 1 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 2] 3 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 13] 3 (by decide)
      ·
       obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
       rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 2, 8] 2 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 2, 8] 1 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 2, 8] 3 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 n))))))) [0, 11, 6, 12, 10] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h12 n))))))) [0, 11, 6, 12, 13, 3, 10] 0 [1, 5, 7, 2, 8, 9, 4] 1 (by decide)
     ·
      obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
      rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 2, 3, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 3, 4] 0 [1, 5, 7, 2, 8, 9, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 4] 0 [1, 5, 7, 2, 8, 9, 13] 3 (by decide)
      ·
       obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
       rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 11] 0 [1, 5, 6] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 2, 3, 4, 13] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 3, 4, 13, 2] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 4, 13, 2, 3] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 7, 2, 3, 4, 13] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 8, 3, 4, 13, 2] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 9, 3, 4, 13, 2] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 10, 4, 13, 2, 3] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 13, 2, 3, 4] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 8, 3, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 9, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 10] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 12] 2 [1, 11, 6, 13, 2, 3, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 2, 3, 4, 13] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 3, 4, 13, 2] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 4, 13, 2, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 6, 7, 2, 3, 4, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 7, 2, 3, 4, 13] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 8, 3, 4, 13, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 9, 3, 4, 13, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 10, 4, 13, 2, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 12, 2, 3, 4, 13] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 13, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 13, 3, 10] 0 [1, 5, 12, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
    rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 11, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 11, 6, 7] 2 [1, 5, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 11, 6, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 11, 6, 7, 12] 3 [1, 5, 13, 2, 3, 4] 1 (by decide)
  ·
   obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
   rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
   ·
    obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
    rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 5, 2, 3, 4] 0 [1, 11, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 5, 8, 3, 4] 0 [1, 11, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 5, 9, 4] 0 [1, 11, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
    ·
     obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
     rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     ·
      obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
      rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
       obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
       rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       ·
        obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
        rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
        ·
         obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
         rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 0 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 9, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 11] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
        ·
         obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
         rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 0 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 11] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 2, 3, 4, 13] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 3, 4, 13, 2] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 4, 13, 2, 3] 1 (by decide)
       ·
        obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
        rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 12] 1 [1, 6, 7, 2, 3, 4, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12] 1 (by decide)
        ·
         obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
         rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2] 0 [1, 6, 12, 8, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 0 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2] 1 [1, 6, 12, 8, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2] 2 [1, 6, 12, 8, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 9, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2, 10] 0 [1, 6, 12, 8, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 7, 2, 11] 0 [1, 6, 12, 8, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
        ·
         obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
         rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8] 0 [1, 6, 12, 9, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 0 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8] 3 [1, 6, 12, 9, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8] 1 [1, 6, 12, 9, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8] 2 [1, 6, 12, 9, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8, 10] 0 [1, 6, 12, 9, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 7, 2, 8, 11] 0 [1, 6, 12, 9, 3, 4, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12, 11] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 7, 2, 3, 4, 13] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 8, 3, 4, 13, 2] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 9, 3, 4, 13, 2] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 10, 4, 13, 2, 3] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 12, 2, 3, 4, 13] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 13, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 2, 3, 4, 13] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 3, 4, 13, 2] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 4, 13, 2, 3] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 7, 2, 3, 4, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 8, 3, 4, 13, 2] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 9, 3, 4, 13, 2] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 10, 4, 13, 2, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 13, 2, 3, 4] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 8, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 9, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h7 (c h5 n))))) [0, 12, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_13 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 13 ∈ M.getD 4 [])
    (h9 : 7 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
  rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 9, 7] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 4] 0 [1, 5, 6, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 7, 8] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 7] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 3, 4, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 4, 13, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 7, 2, 3, 4, 13] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 8, 3, 4, 13, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 9, 3, 4, 13, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 10, 4, 13, 3] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 6, 7] 2 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 9, 7] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 6, 7] 2 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 7, 8] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 7] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 13, 3, 4] 2 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 3, 4, 13] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 4, 13, 3] 4 (by decide)
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 2, 3, 4, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 3, 4, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 4, 13, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 7, 2, 3, 4, 13] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 8, 3, 4, 13, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 9, 3, 4, 13, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 10, 4, 13, 3] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    ·
     obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
     rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 7, 13, 3, 10] 0 [1, 5, 6, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 10, 4, 13, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 13, 3, 4] 3 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 13, 3, 4] 2 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
  ·
   obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
   rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 9] 2 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 13, 2] 1 [1, 5, 6, 12, 8, 3, 4] 1 (by decide)
  ·
   obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
   rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 8, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 10, 4, 13, 3] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 13, 3, 4] 4 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_12 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 13 ∈ M.getD 4 [])
    (h9 : 5 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
  rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 8, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 9, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 10] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 11, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 13, 3, 4] 0 [1, 5] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 2, 8, 9] 1 [1, 11, 6, 7, 13, 3, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 3, 10] 0 [1, 11, 6, 7, 2, 8, 9, 4, 13] 4 (by decide)
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 8, 3, 10] 0 [1, 5, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 9, 3, 10] 0 [1, 5, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 10] 0 [1, 5, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 11, 6, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 12, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 8, 9] 1 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 9] 1 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4, 13] 4 (by decide)
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 8, 3, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 9, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   ·
    obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
    rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 n)))))) [0, 11, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 n)))))) [0, 5, 7, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 n)))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 n)))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     ·
      obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
      rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 2, 3, 4, 13] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 3, 4, 13, 2] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 4, 13, 2, 3] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 12, 2, 8, 9] 1 [1, 11, 7, 13, 3, 4] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 8, 3, 4, 13, 2] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 9, 3, 4, 13, 2] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 10, 4, 13, 2, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 13, 2, 3, 4] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 n)))))) [0, 5, 7, 8, 9] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 n)))))) [0, 5, 7, 9] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
     ·
      obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
      rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 n))))))) [0, 11, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 3, 4, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 4, 13, 3] 4 (by decide)
      ·
       obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
       rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 3, 4, 13] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 4, 13, 3] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 7] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 11, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 10, 4, 13, 3] 3 (by decide)
       ·
        obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
        rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 2, 3, 4] 0 [1, 11, 12, 7] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 7] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 4] 0 [1, 11, 12, 7] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 8, 3, 4] 0 [1, 11, 12, 7] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 6, 9] 1 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4, 13, 3] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 (c h6 n))))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h11 n)))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 13, 3, 4] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
      ·
       obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
       rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 2] 2 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2, 9] 1 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 2] 1 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 2] 3 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h2 n)))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 13] 3 (by decide)
      ·
       obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
       rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 2, 8] 2 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 4, 13] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 2, 8] 1 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 2, 8] 3 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 (c h8 n)))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 10, 4, 13, 3] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h12 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 13, 3, 4] 4 (by decide)
     ·
      obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
      rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 11, 6] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 2, 3, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 3, 4, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 4, 13, 3] 3 (by decide)
      ·
       obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
       rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 11] 0 [1, 5, 6] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 2, 3, 4, 13] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 3, 4, 13, 2] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 4, 13, 2, 3] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 7, 2, 3, 4, 13] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 8, 3, 4, 13, 2] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 9, 3, 4, 13, 2] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 10, 4, 13, 2, 3] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 13] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 13, 2, 3, 4] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 8, 3, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 9, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4, 13, 3] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 2, 3, 4, 13] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 3, 4, 13] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 4, 13, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 6, 7, 2, 3, 4, 13] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 7, 2, 3, 4, 13] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 8, 3, 4, 13, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 9, 3, 4, 13, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 10, 4, 13, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 12, 2, 3, 4, 13] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 12, 2, 8, 9] 1 [1, 11, 6, 7, 13, 3, 4] 4 (by decide)
  ·
   obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
   rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 13, 3, 4] 0 [1, 11, 6, 7] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 7, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4, 13] 4 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 6, 7, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 7, 4] 0 [1, 5, 6, 12, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 11, 6, 7, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 12, 7, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h7 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 13, 3, 4] 0 [1, 11, 6, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 7, 8, 9] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 7, 9] 1 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 13, 3, 4] 0 [1, 11, 6, 7] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 (c h7 n)))) [0, 5, 13, 3, 4] 0 [1, 11, 6, 7, 12] 3 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_11 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 10 ∈ M.getD 4 [])
    (h9 : 13 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
  rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 13, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13, 8] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 3, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 4, 10] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 7, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 8, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 9, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 10, 4] 2 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 13, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13, 8] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 13, 2, 3, 4, 10] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9, 13] 3 [1, 11, 6, 12, 3, 4, 10] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9, 13] 3 [1, 11, 6, 12, 4, 10] 4 (by decide)
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 11] 0 [1, 5, 13, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 12] 2 [1, 5, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 2, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 3, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 4, 10] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 7, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 8, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 9, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 10, 4] 2 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 11] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 12] 2 [1, 5, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    ·
     obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
     rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 7, 13, 3, 10] 0 [1, 5, 6, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 10] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 6, 13, 3, 10] 0 [1, 5, 7, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 6, 7] 2 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 7] 1 [1, 5, 13, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 13, 2, 3, 4, 10] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
  ·
   obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
   rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 9, 13] 3 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 0 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 3 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 1 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 2 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 13] 3 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
  ·
   obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
   rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 0 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 3 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 1 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 2 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3, 8] 4 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 13] 3 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9, 13] 3 [1, 11, 6, 12, 10, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
  ·
   obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
   rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 13] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 13] 2 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13, 8, 9] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13, 9] 4 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 3] 0 [1, 11, 6, 12, 13, 10, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 8, 9, 4] 0 [1, 11, 6, 12, 13, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 3] 3 [1, 11, 6, 12, 13, 10, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 3] 1 [1, 11, 6, 12, 13, 10, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 8, 9, 4] 0 [1, 11, 6, 12, 13, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 3] 2 [1, 11, 6, 12, 13, 10, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 3, 8] 4 [1, 11, 6, 12, 13, 10, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 3, 9] 4 [1, 11, 6, 12, 13, 10, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 8, 9, 4] 0 [1, 11, 6, 12, 13, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 8, 9, 4] 0 [1, 11, 6, 12, 13, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h3 n))))) [0, 5, 7, 2, 8, 9, 4] 0 [1, 11, 6, 12, 13, 3] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13] 3 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_10 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 10 ∈ M.getD 4 [])
    (h9 : 7 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
  rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 3, 4] 0 [1, 5] 0 (by decide)
     ·
      obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
      rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
      ·
       obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
       rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 3, 5] 1 [1, 11, 6, 7, 13, 10, 4] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 3, 8] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 3, 9] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 12] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 (c h3 n)))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 8, 9, 7] 1 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 8, 9, 7] 1 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 7, 13, 10] 0 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13, 8] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13, 10] 0 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 3, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 4, 10] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 7, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 8, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 9, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 10, 4] 2 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 3, 4] 0 [1, 5] 0 (by decide)
     ·
      obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
      rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 2, 3, 4] 0 [1, 5, 6] 0 (by decide)
      ·
       obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
       rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 5, 7, 13] 0 [1, 11, 6, 2, 3, 4, 10] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
       ·
        obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
        rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 3, 5] 1 [1, 11, 6, 7, 13, 10, 4] 5 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 3, 6] 1 [1, 5, 7, 13, 10, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 3, 8] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 3, 9] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 12] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 (c h3 n))))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 (c h13 n)))))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 2, 3, 4] 0 [1, 5, 6] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 2, 3, 4] 0 [1, 5, 6, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h6 n))))))) [0, 2, 8, 9, 7] 1 [1, 5, 6, 13, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 8, 9, 7] 1 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 2, 8, 9, 7] 1 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 7, 13, 10] 0 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13, 8] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13, 10] 0 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 13, 3, 4, 10] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 3, 4, 10] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 4, 10] 4 (by decide)
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 2, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 3, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 4, 10] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 7, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 8, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 9, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 10, 4] 2 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    ·
     obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
     rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 7, 13, 3, 10] 0 [1, 5, 6, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 10, 4] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 13, 3, 4, 10] 5 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 13, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 13, 3, 4, 10] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
  ·
   obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
   rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 9] 2 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 0 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 3 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 1 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 2 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 13] 3 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
  ·
   obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
   rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 0 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 3 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 1 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 2 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3, 8] 4 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 13] 3 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 10, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 13, 3, 4, 10] 6 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_9 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 10 ∈ M.getD 4 [])
    (h9 : 5 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
  rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 1 (by decide)
     ·
      obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
      rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 3, 8] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 3, 9] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3, 12] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 2, 8, 9, 4] 0 [1, 5, 6, 7, 13, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 4] 0 [1, 5, 6, 12, 2, 8, 9] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 8, 9] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 1 (by decide)
     ·
      obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
      rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 3] 0 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 9, 4] 0 [1, 5, 6, 7, 2, 3] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 3, 2] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 9, 4] 0 [1, 5, 6, 7, 2, 3] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 9, 4] 0 [1, 5, 6, 7, 2, 3] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 9, 4] 0 [1, 5, 6, 7, 2, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 3, 9] 2 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 9, 4] 0 [1, 5, 6, 7, 2, 3, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 9, 4] 0 [1, 5, 6, 7, 2, 3, 12] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 (c h3 n))))))) [0, 8, 9, 4] 0 [1, 5, 6, 7, 2, 3, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
     rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 5, 7, 13, 3] 0 [1, 11, 6, 12, 2, 8, 9, 4, 10] 7 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3, 8] 5 (by decide)
     ·
      obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
      rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 9, 3] 1 [1, 5, 6, 7, 13] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 9, 3] 1 [1, 5, 6, 7, 13, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 9, 3] 1 [1, 5, 6, 7, 13] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 9, 3] 1 [1, 5, 6, 7, 13] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 9, 3] 1 [1, 5, 6, 7, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 5, 7, 13, 8, 9] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 5, 7, 13, 9] 1 [1, 11, 6, 12, 2, 3, 4, 10] 6 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 9, 3] 1 [1, 5, 6, 7, 13, 10, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 9, 3] 1 [1, 5, 6, 7, 13, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 (c h13 n))))))) [0, 9, 3] 1 [1, 5, 6, 7, 13, 12] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3, 12] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h3 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 2, 3, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 3, 4, 10] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 4, 10] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 7, 2, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 8, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 9, 3, 4, 10] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 10, 4] 2 (by decide)
   ·
    obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
    rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 2, 8, 9] 1 [1, 11, 12, 7, 13, 3, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 3, 4, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 4, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 8, 9] 1 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 9] 1 [1, 11, 12, 2, 3, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4, 10] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 13, 3, 4, 10] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 3, 4, 10] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 4, 10] 4 (by decide)
  · exact sub_16 M hM h4 h9 h12
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
  ·
   obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
   rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 2, 4] 0 [1, 5, 6, 12, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 7, 2, 4] 0 [1, 5, 6, 12, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 13, 2, 4] 0 [1, 5, 6, 12, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 9] 1 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 0 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 3 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 1 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 3] 2 [1, 11, 6, 12, 8, 9, 4, 10] 6 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h3 n))))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 13] 3 [1, 11, 6, 12, 8, 3, 4, 10] 6 (by decide)
  ·
   obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
   rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 8, 4] 0 [1, 5, 6, 12, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 0 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 3 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 1 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3] 2 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 3, 8] 4 [1, 11, 6, 12, 9, 4, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h3 n))))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 13] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 13] 3 [1, 11, 6, 12, 9, 3, 4, 10] 6 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 10, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 13, 3, 4, 10] 6 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_8 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 7 ∈ M.getD 4 [])
    (h9 : 13 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
  rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
   rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h7 n)))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 13, 3, 10] 0 [1, 11, 6, 7, 2, 8, 9, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
  ·
   obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
   rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 13] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 13, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
  ·
   obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
   rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 13] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 13, 8] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 13, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   ·
    obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
    rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 11, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     ·
      obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
      rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 2, 8, 9, 13] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 8, 9, 13, 2] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 9, 13, 2, 8] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 7] 2 [1, 11, 13, 2, 8, 9] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     ·
      obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
      rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
      ·
       obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
       rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4, 7] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 5, 6, 12, 3, 4] 0 [1, 11, 2, 8, 9, 13] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 11, 2, 3, 10] 0 [1, 5, 6, 12, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 11, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 11, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 11, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 5, 6, 12, 10] 0 [1, 11, 2, 3, 4, 7] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h12 n)))))))) [0, 5, 6, 12, 13, 3, 10] 0 [1, 11, 2, 8, 9, 4, 7] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 7] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 12, 2, 3, 10] 0 [1, 11, 8, 9, 4, 7] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 5, 6, 12, 2, 3, 10] 0 [1, 11, 9, 4, 7] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
      ·
       obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
       rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 6, 2, 3, 4] 0 [1, 11, 12, 7] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 6, 8, 3, 4] 0 [1, 11, 12, 7] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 6, 9, 4] 0 [1, 11, 12, 7] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 6, 10] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 (c h6 n)))))))) [0, 11, 12, 7] 1 [1, 5, 6, 13, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h11 n))))))) [0, 11, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
     ·
      obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
      rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 2, 3, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 3, 4] 0 [1, 5, 7, 2, 8, 9, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 4] 0 [1, 5, 7, 2, 8, 9, 13] 3 (by decide)
      ·
       obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
       rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 11] 0 [1, 5, 6] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 2, 3, 4, 7] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 3, 4, 7, 2] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 4, 7, 2, 3] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 7, 2, 3, 4] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 8, 3, 4, 7, 2] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 9, 3, 4, 7, 2] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 10, 4, 7, 2, 3] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 (c h11 n)))))))) [0, 5, 6] 1 [1, 11, 13, 2, 3, 4, 7] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 8, 3, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 9, 4] 0 [1, 5, 7, 12] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 11, 6, 10] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h7 (c h6 n))))))) [0, 5, 7, 12] 2 [1, 11, 6, 13, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 2, 3, 4, 7] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 3, 4, 7, 2] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 4, 7, 2, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 6, 7, 2, 3, 4] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 8, 3, 4, 7, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 9, 3, 4, 7, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 10, 4, 7, 2, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 12, 2, 3, 4, 7] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 13, 2, 3, 4, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 13, 3, 10] 0 [1, 5, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 13, 3, 10] 0 [1, 11, 6, 7, 2, 8, 9, 4] 3 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   ·
    obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
    rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 n))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
    ·
     obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
     rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     ·
      obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
      rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
       obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
       rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       ·
        obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
        rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
        ·
         obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
         rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 0 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 12, 2] 1 [1, 11, 6, 7, 13, 3, 4] 3 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 3 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 9, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 11] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
        ·
         obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
         rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 0 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8] 2 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 12, 2, 8] 1 [1, 11, 6, 7, 13, 3, 4] 3 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 3 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 11] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 2, 3, 4, 7] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 3, 4, 7, 2] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 4, 7, 2, 3] 1 (by decide)
       ·
        obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
        rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 12] 1 [1, 6, 7, 2, 3, 4] 2 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12] 1 (by decide)
        ·
         obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
         rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 0 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 5, 12, 2] 1 [1, 6, 7, 13, 3, 4] 2 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 3 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 9, 13] 4 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 11] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 2] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h2 n)))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
        ·
         obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
         rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 0 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8] 2 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 5, 12, 2, 8] 1 [1, 6, 7, 13, 3, 4] 2 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 3 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 11] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 2, 8] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
         · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 (c h8 n)))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 13] 4 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12, 11] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 (c h12 n))))))))) [0, 12, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 7, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 8, 3, 4, 7, 2] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 9, 3, 4, 7, 2] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 10, 4, 7, 2, 3] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 12, 2, 3, 4, 7] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 (c h1 n)))))))) [0, 5, 6] 0 [1, 13, 2, 3, 4, 7] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 2, 3, 4, 7] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 3, 4, 7, 2] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 4, 7, 2, 3] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 7, 2, 3, 4] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 8, 3, 4, 7, 2] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 9, 3, 4, 7, 2] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 10, 4, 7, 2, 3] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 (c h11 n))))))) [0, 5, 6] 0 [1, 11, 13, 2, 3, 4, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 8, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 9, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 10, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h7 (c h6 n)))))) [0, 12, 7] 1 [1, 5, 6, 13, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 13, 3, 10] 0 [1, 11, 6, 7, 2, 8, 9, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_7 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 7 ∈ M.getD 4 [])
    (h9 : 7 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
  rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sub_15 M hM h4 h9 h0
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 10, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 13, 3, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
  ·
   obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
   rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 7, 13] 0 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 9, 7, 13, 10] 0 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
  ·
   obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
   rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 7, 13] 0 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 7, 13, 8] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 7, 13, 10] 0 [1, 5, 6, 12, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h13 n)))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   ·
    obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
    rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
     rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 n)))))) [0, 11, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 n)))))) [0, 11, 6, 12, 3, 4] 0 [1, 5, 7, 2, 8, 9] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 n)))))) [0, 11, 6, 12, 4] 0 [1, 5, 7, 2, 8, 9] 2 (by decide)
     ·
      obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
      rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 11, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 11, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 11, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 11, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 11, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 11, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 11, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
      ·
       obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
       rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 11, 12, 7, 13, 3, 10] 0 [1, 5, 6, 2, 8, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 10] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 11, 12, 2, 8, 9, 7] 3 [1, 5, 6, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h11 n))))))) [0, 5, 6, 12] 1 [1, 11, 13, 2, 3, 4, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
     ·
      obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
      rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2] 2 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 9] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2] 1 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2] 3 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 13] 3 (by decide)
     ·
      obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
      rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 4 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 2 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 1 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 3 [1, 5, 7, 13, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 n)))))) [0, 11, 6, 12, 10] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 (c h12 n)))))) [0, 11, 6, 12, 13, 3, 4] 0 [1, 5, 7, 2, 8, 9] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 2, 3, 4, 7] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 3, 4, 7, 2] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 4, 7, 2, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 6, 7, 2, 3, 4] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 7, 2, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 8, 3, 4, 7, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 9, 3, 4, 7, 2] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 10, 4, 7, 2, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 12, 2, 3, 4, 7] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h1 n))))) [0, 5, 11] 1 [1, 13, 2, 3, 4, 7] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 13, 3, 10] 0 [1, 5, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 11, 6, 7, 2, 8, 9] 3 [1, 5, 13, 3, 4] 1 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
   ·
    obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
    rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
     rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     ·
      obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
      rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
       obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
       rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
       ·
        obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
        rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 2] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 5, 12, 2] 1 [1, 11, 6, 7, 13, 3, 4] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 2, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 9] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 2, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 11] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 2] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
       ·
        obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
        rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8] 2 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 5, 12, 2, 8] 1 [1, 11, 6, 7, 13, 3, 4] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 11] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 13] 4 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 2, 3, 4, 7] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 3, 4, 7, 2] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 4, 7, 2, 3] 1 (by decide)
      ·
       obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
       rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 5, 12] 1 [1, 6, 7, 2, 3, 4] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12] 1 (by decide)
       ·
        obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
        rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 2] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 5, 12, 2] 1 [1, 6, 7, 13, 3, 4] 2 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 2, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 9] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 2, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 11] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 2] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h2 n))))))))) [0, 12, 8, 3, 4] 0 [1, 5, 6, 7, 2, 13] 4 (by decide)
       ·
        obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
        rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8] 2 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 5, 12, 2, 8] 1 [1, 6, 7, 13, 3, 4] 2 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8, 6] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 11] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 2, 8] 1 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 (c h8 n))))))))) [0, 12, 9, 4] 0 [1, 5, 6, 7, 2, 8, 13] 4 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 6, 12, 11] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 (c h12 n)))))))) [0, 12, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 8, 3, 4, 7, 2] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 9, 3, 4, 7, 2] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 10, 4, 7, 2, 3] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 12, 2, 3, 4, 7] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 (c h1 n))))))) [0, 5, 6] 0 [1, 13, 2, 3, 4, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 2, 3, 4, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 3, 4, 7, 2] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 4, 7, 2, 3] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 7, 2, 3, 4] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 8, 3, 4, 7, 2] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 9, 3, 4, 7, 2] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 10, 4, 7, 2, 3] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 (c h11 n)))))) [0, 5, 6] 0 [1, 11, 13, 2, 3, 4, 7] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 6, 2, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 6, 3, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 6, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 12, 2, 3, 4] 0 [1, 5, 6] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 6, 10, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h5 (c h6 n))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 6, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 (c h5 n)))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 13, 3, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_6 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 3 ∈ M.getD 4 [])
    (h9 : 13 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
  rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13, 8] 1 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 3, 4] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 4, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 7, 2, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 8, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 9, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 10, 4, 3] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
     rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h7 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13, 8] 1 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 13] 1 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11, 12] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 13, 2, 3, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9, 13] 3 [1, 11, 6, 12, 3, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9, 13] 3 [1, 11, 6, 12, 4, 3] 4 (by decide)
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7] 1 [1, 5, 13, 2, 3, 4] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 11] 0 [1, 5, 13, 2, 3, 4] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 12] 2 [1, 5, 13, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 7] 1 [1, 5, 13, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 3, 4] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 4, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 7, 2, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 8, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 9, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 10, 4, 3] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7] 1 [1, 5, 13, 2, 3, 4] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 11] 1 [1, 5, 13, 2, 3, 4] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 12] 2 [1, 5, 13, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    ·
     obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
     rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 7, 13, 3, 10] 0 [1, 5, 6, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 10] 0 [1, 11, 12, 2, 3, 4] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 6, 13, 3, 10] 0 [1, 5, 7, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9, 13] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 4] 0 [1, 11, 6, 12, 2, 8, 9, 13] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 6, 7] 2 [1, 11, 12, 2, 3, 4] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 8, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 9, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 11] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 12, 7] 1 [1, 5, 13, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 13, 2, 3, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
  ·
   obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
   rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 9, 13] 3 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 13] 3 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
  ·
   obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
   rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 13] 3 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9, 13] 3 [1, 11, 6, 12, 10, 4, 3] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
  ·
   obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
   rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9, 13] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 11, 6, 12, 2, 3, 10] 0 [1, 5, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h13 (c h0 n))))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 13] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 13] 2 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13, 8, 9] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13, 9] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h13 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12, 13] 3 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_5 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 3 ∈ M.getD 4 [])
    (h9 : 7 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
  rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13, 8] 1 [1, 5, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 3, 4] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 4, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 7, 2, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 8, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 9, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 10, 4, 3] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13, 8] 1 [1, 5, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 7, 13] 1 [1, 5, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11, 12] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 13, 3, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 3, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 4, 3] 4 (by decide)
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 10, 4, 3] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 13, 3, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 13, 3, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 3, 4] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 4, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 7, 2, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 8, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 9, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 10, 4, 3] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 10, 4, 3] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 8, 9] 2 [1, 5, 13, 3, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    ·
     obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
     rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 7, 13, 3, 10] 0 [1, 5, 6, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 3, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6, 4] 0 [1, 11, 12, 2, 8, 9, 7] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 11, 12, 2, 3, 10] 0 [1, 5, 6, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 10, 4, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 13, 3, 4] 4 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 7, 13, 3, 10] 0 [1, 5, 2, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 4] 0 [1, 11, 6, 7, 2, 8, 9] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 8, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 10] 0 [1, 5, 9, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 12, 2, 8, 9, 7] 2 [1, 5, 13, 3, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 13, 3, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
  ·
   obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
   rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 8, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 9] 2 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 13] 3 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
  ·
   obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
   rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 7, 2, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 12, 9, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 13] 3 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 10, 4, 3] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 2 [1, 11, 6, 12, 13, 3, 4] 5 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_4 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 3 ∈ M.getD 4 [])
    (h9 : 5 ∈ M.getD 9 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
  rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 2, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 6, 12] 0 [1, 5, 7, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 13, 3, 4] 0 [1, 5, 6, 12, 2, 8, 9] 1 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 8, 9] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 8, 3, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    ·
     obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
     rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 8, 9] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 9] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h13 n)))))) [0, 9, 4] 0 [1, 5, 6, 7, 13, 12] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 12] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 3, 4] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 4, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 7, 2, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 8, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 0 [1, 11, 9, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 10, 4, 3] 3 (by decide)
   ·
    obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
    rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 2, 8, 9] 1 [1, 11, 12, 7, 13, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 3, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 4, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 8, 9] 1 [1, 11, 12, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 9] 1 [1, 11, 12, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 13, 3, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 3, 4] 4 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 4, 3] 4 (by decide)
  ·
   obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
   rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    ·
     obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
     rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 2, 8, 9] 1 [1, 11, 6, 7, 13, 3, 4] 5 (by decide)
     ·
      obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
      rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 6, 12, 2, 3, 10] 0 [1, 5, 7, 13, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13, 8, 9] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7, 13, 9] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h13 n))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 n)))))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 12] 1 (by decide)
     ·
      obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 12, 2, 3, 4] 0 [1, 5, 7] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 3, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 4] 0 [1, 5, 13, 2, 8, 9] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7] 1 [1, 5, 13, 2, 3, 4] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 8, 9] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 9] 1 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 5, 7, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 11] 0 [1, 5, 13, 2, 3, 4] 4 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h5 (c h7 n))))))) [0, 6, 7, 12] 2 [1, 5, 13, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    ·
     obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
     rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     ·
      obtain ⟨w13, h13, hn13, hl13, he13⟩ := extra M 13 (by decide) (hM 13 (by norm_num)).1 (hM 13 (by norm_num)).2.1 (hM 13 (by norm_num)).2.2
      rcases opts13 w13 hl13 hn13 he13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 5, 7, 13] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 12, 2, 3, 10] 0 [1, 5, 6, 7, 13, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 2 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 8, 9] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 9] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 5, 7, 13, 10] 0 [1, 11, 6, 12, 2, 3, 4] 5 (by decide)
      · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 n))))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 7, 13, 11] 1 (by decide)
      ·
       obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
       rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5, 2, 3, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5, 3, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5, 8, 3, 4] 0 [1, 11, 6, 7, 13, 12] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5, 9] 1 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5, 12] 1 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
       · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 (c h13 (c h5 n)))))))) [0, 5, 13, 12] 1 [1, 11, 6, 7, 2, 3, 4] 5 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 12, 7, 13, 3, 4] 0 [1, 5, 6, 2, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 3, 4] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 4, 3] 3 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 12, 2, 3, 4] 0 [1, 5, 6, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4, 3] 4 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 (c h6 n)))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 3, 4] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 4, 3] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 7, 2, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 8, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 6, 12] 1 [1, 11, 9, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 10, 4, 3] 3 (by decide)
   ·
    obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
    rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 2, 8, 9] 1 [1, 11, 12, 7, 13, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 3, 4] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 4, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 8, 9] 1 [1, 11, 12, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 6, 9] 1 [1, 11, 12, 2, 3, 4] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 10, 4, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h11 (c h6 n))))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 13, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h11 n)))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 13, 3, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
  ·
   obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
   rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 0 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 0 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 2, 4] 0 [1, 5, 6, 12, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 7, 2, 4] 0 [1, 5, 6, 12, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 12, 8, 3, 10] 0 [1, 5, 6, 7, 2, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h2 (c h0 n))))) [0, 13, 2, 4] 0 [1, 5, 6, 12, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 1 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2] 2 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 9] 1 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 10] 0 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h2 n)))) [0, 5, 7, 2, 13] 3 [1, 11, 6, 12, 8, 3, 4] 5 (by decide)
  ·
   obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
   rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 0 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 3 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 2, 3, 4] 0 [1, 5, 6, 12, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 7, 2, 3, 4] 0 [1, 5, 6, 12, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 8, 4] 0 [1, 5, 6, 12, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 12, 9, 3, 10] 0 [1, 5, 6, 7, 2, 8, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h12 (c h8 (c h0 n))))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 1 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 2 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8] 2 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 10] 0 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h12 (c h8 n)))) [0, 5, 7, 2, 8, 13] 3 [1, 11, 6, 12, 9, 3, 4] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 10, 4, 3] 5 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
  · exact ok hM (c h4 (c h9 (c h12 n))) [0, 5, 7, 2, 8, 9] 1 [1, 11, 6, 12, 13, 3, 4] 5 (by decide)

set_option maxHeartbeats 2000000 in
theorem sub_3 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 13 ∈ M.getD 4 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w9, h9, hn9, hl9, he9⟩ := extra M 9 (by decide) (hM 9 (by norm_num)).1 (hM 9 (by norm_num)).2.1 (hM 9 (by norm_num)).2.2
  rcases opts9 w9 hl9 hn9 he9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 2, 8, 9] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
    rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 8] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 12] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 6, 12, 2, 8, 9] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 8, 9] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 9] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 11, 6, 12, 2, 8, 9] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 12, 2, 8, 9] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 0 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 4 (by decide)
  · exact sub_12 M hM h4 h9
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 2 (by decide)
  · exact sub_13 M hM h4 h9
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 5 (by decide)
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 2, 8, 9, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
    rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 8] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 12] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 6, 12, 2, 8, 9, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 8, 9, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 9, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 11, 6, 12, 2, 8, 9, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 12, 2, 8, 9, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 3 (by decide)
  · exact sub_14 M hM h4 h9

set_option maxHeartbeats 2000000 in
theorem sub_2 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 10 ∈ M.getD 4 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w9, h9, hn9, hl9, he9⟩ := extra M 9 (by decide) (hM 9 (by norm_num)).1 (hM 9 (by norm_num)).2.1 (hM 9 (by norm_num)).2.2
  rcases opts9 w9 hl9 hn9 he9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 2, 8, 9] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 5, 7, 13, 3] 0 [1, 11, 6, 12, 2, 8, 9, 4, 10] 7 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 8] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 12] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 6, 12, 2, 8, 9] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 8, 9] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 9] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 11, 6, 12, 2, 8, 9] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 12, 2, 8, 9] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 0 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 4 (by decide)
  · exact sub_9 M hM h4 h9
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 2 (by decide)
  · exact sub_10 M hM h4 h9
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 5 (by decide)
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 2, 8, 9, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
    rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 5, 7, 13, 3] 0 [1, 11, 6, 12, 2, 8, 9, 4, 10] 7 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 8] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 12] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h3 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 6, 12, 2, 8, 9, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 8, 9, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 9, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 11, 6, 12, 2, 8, 9, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 12, 2, 8, 9, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 3 (by decide)
  · exact sub_11 M hM h4 h9

set_option maxHeartbeats 2000000 in
theorem sub_1 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 7 ∈ M.getD 4 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w9, h9, hn9, hl9, he9⟩ := extra M 9 (by decide) (hM 9 (by norm_num)).1 (hM 9 (by norm_num)).2.1 (hM 9 (by norm_num)).2.2
  rcases opts9 w9 hl9 hn9 he9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 2, 8, 9] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
    rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 8] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 12] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 6, 12, 2, 8, 9] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 8, 9] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 9] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 11, 6, 12, 2, 8, 9] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 12, 2, 8, 9] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 0 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 4 (by decide)
  ·
   obtain ⟨w5, h5, hn5, hl5, he5⟩ := extra M 5 (by decide) (hM 5 (by norm_num)).1 (hM 5 (by norm_num)).2.1 (hM 5 (by norm_num)).2.2
   rcases opts5 w5 hl5 hn5 he5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 2, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 8, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 9, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 10] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 11, 6, 7, 2, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 12, 2, 3, 4] 0 [1, 5] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 13, 3, 4] 0 [1, 5] 0 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 2, 8, 9] 1 [1, 11, 6, 7, 13, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 3, 10] 0 [1, 11, 6, 7, 2, 8, 9, 4] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 6, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 8, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 9, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 11, 6, 7, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 12, 2, 3, 10] 0 [1, 5, 4] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 8, 9] 1 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 9] 1 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 10] 0 [1, 11, 6, 7, 2, 3, 4] 3 (by decide)
   ·
    obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 6, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 7, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 8, 3, 4] 0 [1, 5, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 9, 4] 0 [1, 5, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
    ·
     obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
     rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     ·
      obtain ⟨w12, h12, hn12, hl12, he12⟩ := extra M 12 (by decide) (hM 12 (by norm_num)).1 (hM 12 (by norm_num)).2.1 (hM 12 (by norm_num)).2.2
      rcases opts12 w12 hl12 hn12 he12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 n)))))) [0, 11, 6, 12] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 0 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 n)))))) [0, 11, 6, 12, 3, 4] 0 [1, 5, 7, 2, 8, 9] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 n)))))) [0, 11, 6, 12, 4] 0 [1, 5, 7, 2, 8, 9] 1 (by decide)
      ·
       obtain ⟨w11, h11, hn11, hl11, he11⟩ := extra M 11 (by decide) (hM 11 (by norm_num)).1 (hM 11 (by norm_num)).2.1 (hM 11 (by norm_num)).2.2
       rcases opts11 w11 hl11 hn11 he11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 11] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 11, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 11, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 11, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 11, 7, 2, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 11, 8, 3, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 11, 9, 4] 0 [1, 5, 6, 12] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 11, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
       ·
        obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
        rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 0 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 2, 8, 9] 1 [1, 11, 12, 7, 13, 3, 4] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 3, 10] 0 [1, 11, 12, 2, 8, 9, 4, 7] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 11, 6, 4] 0 [1, 5, 7, 2, 8, 9] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6] 1 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 8, 9] 1 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 9] 1 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 10] 0 [1, 11, 12, 2, 3, 4, 7] 3 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6] 1 (by decide)
        · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 (c h6 n)))))))) [0, 5, 6, 13, 3, 10] 0 [1, 11, 12, 2, 8, 9, 4, 7] 3 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h11 n))))))) [0, 5, 6, 12] 1 [1, 11, 13, 2, 3, 4, 7] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 2 (by decide)
      ·
       obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
       rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 10] 0 [1, 5, 7, 2, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2] 2 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 9] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2] 1 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 2] 3 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h2 n))))))) [0, 11, 6, 12, 8, 3, 4] 0 [1, 5, 7, 2, 13] 3 (by decide)
      ·
       obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
       rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8] 0 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 4 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 3, 10] 0 [1, 5, 7, 2, 8, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 2 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8] 2 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 1 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 2, 8] 3 [1, 5, 7, 13, 3, 4] 1 (by decide)
       · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 (c h8 n))))))) [0, 11, 6, 12, 9, 4] 0 [1, 5, 7, 2, 8, 13] 3 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 n)))))) [0, 11, 6, 12, 10] 0 [1, 5, 7, 2, 3, 4] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 n)))))) [0, 5, 7, 2, 3, 4] 0 [1, 11, 6, 12] 1 (by decide)
      · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 (c h12 n)))))) [0, 11, 6, 12, 13, 3, 4] 0 [1, 5, 7, 2, 8, 9] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 2, 3, 4, 7] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 3, 4, 7, 2] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 4, 7, 2, 3] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 6, 7, 2, 3, 4] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 7, 2, 3, 4] 1 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 8, 3, 4, 7, 2] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 9, 3, 4, 7, 2] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 10, 4, 7, 2, 3] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 12, 2, 3, 4, 7] 2 (by decide)
     · exact ok hM (c h4 (c h9 (c h5 (c h0 (c h1 n))))) [0, 5, 11] 1 [1, 13, 2, 3, 4, 7] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 12, 2, 3, 4] 0 [1, 5, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h5 (c h0 n)))) [0, 13, 3, 4] 0 [1, 5, 6, 7, 2, 8, 9] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 12, 2, 8, 9] 1 [1, 11, 6, 7, 13, 3, 4] 3 (by decide)
   · exact ok hM (c h4 (c h9 (c h5 n))) [0, 5, 13, 3, 10] 0 [1, 11, 6, 7, 2, 8, 9, 4] 3 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 2 (by decide)
  · exact sub_7 M hM h4 h9
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 5 (by decide)
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 2, 8, 9, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
    rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 8] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 12] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 6, 12, 2, 8, 9, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 8, 9, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 9, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 11, 6, 12, 2, 8, 9, 10] 0 [1, 5, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 12, 2, 8, 9, 10] 0 [1, 5, 6, 7, 13, 3, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 3 (by decide)
  · exact sub_8 M hM h4 h9

set_option maxHeartbeats 2000000 in
theorem sub_0 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (h4 : 3 ∈ M.getD 4 [])
    : ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w9, h9, hn9, hl9, he9⟩ := extra M 9 (by decide) (hM 9 (by norm_num)).1 (hM 9 (by norm_num)).2.1 (hM 9 (by norm_num)).2.2
  rcases opts9 w9 hl9 hn9 he9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 2, 8, 9] 0 [1, 5, 6, 7, 13, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
    rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 8] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 12] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 6, 12, 2, 8, 9] 0 [1, 5, 7, 13, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 8, 9] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 9] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 11, 6, 12, 2, 8, 9] 0 [1, 5, 7, 13, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 12, 2, 8, 9] 0 [1, 5, 6, 7, 13, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 0 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 4 (by decide)
  · exact sub_4 M hM h4 h9
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 2 (by decide)
  · exact sub_5 M hM h4 h9
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 5 (by decide)
  ·
   obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
   rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 2, 8, 9, 10] 0 [1, 5, 6, 7, 13, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
   ·
    obtain ⟨w10, h10, hn10, hl10, he10⟩ := extra M 10 (by decide) (hM 10 (by norm_num)).1 (hM 10 (by norm_num)).2.1 (hM 10 (by norm_num)).2.2
    rcases opts10 w10 hl10 hn10 he10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 0 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 2 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10] 3 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 8] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 9] 5 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 11] 1 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 12] 4 (by decide)
    · exact ok hM (c h4 (c h9 (c h0 (c h10 n)))) [0, 4] 0 [1, 5, 6, 7, 2, 3, 10, 13] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 6, 12, 2, 8, 9, 10] 0 [1, 5, 7, 13, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 7, 13, 3, 10] 0 [1, 5, 6, 12, 2, 8, 9, 4] 1 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 8, 9, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 9, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 10] 0 [1, 5, 6, 7, 2, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 11, 6, 12, 2, 8, 9, 10] 0 [1, 5, 7, 13, 3, 4] 4 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 12, 2, 8, 9, 10] 0 [1, 5, 6, 7, 13, 3, 4] 5 (by decide)
   · exact ok hM (c h4 (c h9 (c h0 n))) [0, 13, 3, 10] 0 [1, 5, 6, 7, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 1 (by decide)
  · exact ok hM (c h4 (c h9 n)) [0, 5, 7, 13, 3, 4] 0 [1, 11, 6, 12, 2, 8, 9] 3 (by decide)
  · exact sub_6 M hM h4 h9

end PEqualNP.Outside.L_lib_30105_aux

open PEqualNP.Outside.L_lib_30105_aux in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_30105 : (
  let N : List (List ℕ) := [[1, 5], [5, 11], [3, 8], [4, 10], [0, 5], [6, 7], [7, 12], [2, 13], [3, 9], [3, 4], [0, 4], [5, 6], [2, 7], [2, 3]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  obtain ⟨w4, h4, hn4, hl4, he4⟩ := extra M 4 (by decide) (hM 4 (by norm_num)).1 (hM 4 (by norm_num)).2.1 (hM 4 (by norm_num)).2.2
  rcases opts4 w4 hl4 hn4 he4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok hM (c h4 n) [0, 5, 7, 13, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4] 0 (by decide)
  · exact ok hM (c h4 n) [0, 5, 7, 13, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4] 4 (by decide)
  · exact sub_0 M hM h4
  · exact ok hM (c h4 n) [0, 5, 7, 13, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4] 2 (by decide)
  · exact sub_1 M hM h4
  · exact ok hM (c h4 n) [0, 5, 7, 13, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4] 5 (by decide)
  · exact ok hM (c h4 n) [0, 5, 7, 13, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4] 6 (by decide)
  · exact sub_2 M hM h4
  · exact ok hM (c h4 n) [0, 5, 7, 13, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4] 1 (by decide)
  · exact ok hM (c h4 n) [0, 5, 7, 13, 3, 10] 0 [1, 11, 6, 12, 2, 8, 9, 4] 3 (by decide)
  · exact sub_3 M hM h4
