import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29494_aux

theorem walk (adj : ℕ → ℕ → Prop) (S : ℕ → Prop) (a : ℕ) (ha : S a)
    (h : ∀ v, S v → ∃ u, adj v u ∧ S u) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, adj (p i) (p (i + 1))) ∧ ∀ i, S (p i) := by
  classical
  choose! nxt hn using h
  have hS : ∀ i : ℕ, S (nxt^[i] a) := by
    intro i
    induction i with
    | zero => simpa using ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hn _ ih).2
  refine ⟨fun i => nxt^[i] a, rfl, ?_, hS⟩
  intro i
  show adj (nxt^[i] a) (nxt^[i + 1] a)
  rw [Function.iterate_succ_apply']
  exact (hn _ (hS i)).1

def nth : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

def addArc : List (List ℕ) → ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: l, 0, u => (u :: a) :: l
  | a :: l, i + 1, u => a :: addArc l i u

theorem nth_eq (l : List (List ℕ)) (i : ℕ) : nth l i = l.getD i [] := by
  induction l generalizing i with
  | nil => simp [nth]
  | cons a l ih =>
    cases i with
    | zero => simp [nth]
    | succ j => simp [nth, ih]

theorem nth_lt (l : List (List ℕ)) (i w : ℕ) (h : w ∈ nth l i) : i < l.length := by
  induction l generalizing i with
  | nil => simp [nth] at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [nth] at h
      have := ih j h
      simp only [List.length_cons]
      omega

theorem nth_addArc (K : List (List ℕ)) (v u v' w : ℕ) (h : w ∈ nth (addArc K v u) v') :
    w ∈ nth K v' ∨ (v' = v ∧ w = u) := by
  induction K generalizing v v' with
  | nil => simp [addArc, nth] at h
  | cons a l ih =>
    cases v with
    | zero =>
      cases v' with
      | zero =>
        simp only [addArc, nth, List.mem_cons] at h
        rcases h with h | h
        · exact Or.inr ⟨rfl, h⟩
        · exact Or.inl (by simpa [nth] using h)
      | succ j => exact Or.inl (by simpa [addArc, nth] using h)
    | succ i =>
      cases v' with
      | zero => exact Or.inl (by simpa [addArc, nth] using h)
      | succ j =>
        simp only [addArc, nth] at h
        rcases ih i j h with h | ⟨h1, h2⟩
        · exact Or.inl (by simpa [nth] using h)
        · exact Or.inr ⟨by omega, h2⟩

inductive Tr : Type
  | leaf (T F : List ℕ) : Tr
  | node (v : ℕ) (kids : Tr) : Tr
  | cons (k : Tr) (rest : Tr) : Tr
  | stop : Tr

def leafOk (s t : ℕ) (T F : List ℕ) (K : List (List ℕ)) : Bool :=
  T.contains s && F.contains t && T.all (fun v => !F.contains v && (nth K v).any (fun u => T.contains u)) &&
    F.all (fun v => (nth K v).any (fun u => F.contains u))

mutual
def okT (n s t : ℕ) : Tr → List (List ℕ) → Bool
  | .leaf T F, K => leafOk s t T F K
  | .node v kids, K => decide (v < n) && decide ((nth K v).length < 3) && okC n s t kids K v 0
  | .cons _ _, _ => false
  | .stop, _ => false
def okC (n s t : ℕ) : Tr → List (List ℕ) → ℕ → ℕ → Bool
  | .cons k rest, K, v, u =>
    (u == v || (nth K v).contains u || okT n s t k (addArc K v u)) && okC n s t rest K v (u + 1)
  | .stop, _, _, u => decide (n ≤ u)
  | .leaf _ _, _, _, _ => false
  | .node _ _, _, _, _ => false
end

def Goal (M : List (List ℕ)) (s t : ℕ) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

theorem leaf_sound (M : List (List ℕ)) (s t : ℕ) (T F : List ℕ) (K : List (List ℕ))
    (inv : ∀ v w, w ∈ nth K v → w ∈ M.getD v []) (h : leafOk s t T F K = true) : Goal M s t := by
  simp only [leafOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hs, ht⟩, hT⟩, hF⟩ := h
  obtain ⟨p, p0, pa, pS⟩ := walk (fun v u => u ∈ M.getD v []) (fun v => v ∈ T) s hs
    (fun v hv => by
      obtain ⟨_, u, hu, huT⟩ := hT v hv
      exact ⟨u, inv v u hu, huT⟩)
  obtain ⟨q, q0, qa, qS⟩ := walk (fun v u => u ∈ M.getD v []) (fun v => v ∈ F) t ht
    (fun v hv => by
      obtain ⟨u, hu, huF⟩ := hF v hv
      exact ⟨u, inv v u hu, huF⟩)
  refine ⟨p, q, p0, q0, fun i => ⟨pa i, qa i⟩, ?_⟩
  intro i j hij
  have h1 := (hT (p i) (pS i)).1
  have h2 := qS j
  rw [← hij] at h2
  simp [h2] at h1

theorem few (L A : List ℕ) (hL : L.length < 3) (hA : 3 ≤ A.toFinset.card) : ∃ u ∈ A, u ∉ L := by
  by_contra hc
  have hsub : A.toFinset ⊆ L.toFinset := by
    intro x hx
    simp only [List.mem_toFinset] at hx ⊢
    by_contra hn
    exact hc ⟨x, hx, hn⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le L
  omega

theorem sound (n s t : ℕ) (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (tr : Tr) :
    (∀ K, okT n s t tr K = true → (∀ v w, w ∈ nth K v → w ∈ M.getD v []) → Goal M s t) ∧
    (∀ K v u, okC n s t tr K v u = true → (∀ v w, w ∈ nth K v → w ∈ M.getD v []) → v < n →
      (∃ u', u ≤ u' ∧ u' ∈ M.getD v [] ∧ u' ∉ nth K v) → Goal M s t) := by
  induction tr with
  | leaf T F =>
    refine ⟨fun K h inv => leaf_sound M s t T F K inv (by simpa [okT] using h), ?_⟩
    intro K v u h
    simp [okC] at h
  | node v kids ih =>
    refine ⟨?_, ?_⟩
    · intro K h inv
      simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hv, hlen⟩, hk⟩ := h
      obtain ⟨u', hu', hnot⟩ := few (nth K v) (M.getD v []) hlen (hM v hv).2
      exact ih.2 K v 0 hk inv hv ⟨u', Nat.zero_le _, hu', hnot⟩
    · intro K v' u h
      simp [okC] at h
  | cons k rest ihk ihr =>
    refine ⟨?_, ?_⟩
    · intro K h
      simp [okT] at h
    · intro K v u h inv hv hex
      simp only [okC, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨u', hle, hmem, hnot⟩ := hex
      by_cases hu : u' = u
      · subst hu
        have hne := ((hM v hv).1 u' hmem).2
        rcases h1 with (h1 | h1) | h1
        · exact absurd h1 hne
        · exact absurd h1 hnot
        · refine ihk.1 _ h1 ?_
          intro v'' w hw
          rcases nth_addArc K v u' v'' w hw with hw | ⟨hw1, hw2⟩
          · exact inv v'' w hw
          · subst hw1
            subst hw2
            exact hmem
      · exact ihr.2 K v (u + 1) h2 inv hv ⟨u', by omega, hmem, hnot⟩
  | stop =>
    refine ⟨?_, ?_⟩
    · intro K h
      simp [okT] at h
    · intro K v u h inv hv hex
      simp only [okC, decide_eq_true_eq] at h
      obtain ⟨u', hle, hmem, _⟩ := hex
      have := ((hM v hv).1 u' hmem).1
      omega

theorem main (n s t : ℕ) (N : List (List ℕ)) (tr : Tr) (hN : N.length ≤ n) (h : okT n s t tr N = true)
    (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) : Goal M s t := by
  refine (sound n s t M (fun v hv => ⟨(hM v hv).2.1, (hM v hv).2.2⟩) tr).1 N h ?_
  intro v w hw
  have hlt := nth_lt N v w hw
  rw [nth_eq] at hw
  exact (hM v (by omega)).1 w hw

set_option maxRecDepth 100000 in
def t0 : Tr := (.node 12 (.cons (.leaf [8, 19, 9, 10, 1, 13, 2] [12, 0]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 3, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 7, 9, 0]) (.cons (.node 0 (.cons .stop (.cons (.node 3 (.cons (.leaf [8, 19, 9, 0, 1, 13, 3] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.node 14 (.cons (.leaf [8, 19, 9, 0, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 5, 17, 4, 15]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 14, 6, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 14, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 10]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 14, 11] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14]) (.cons .stop (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 15, 5, 17, 4]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 16, 5, 17, 4]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 17, 4, 15, 5]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 14, 18] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 20, 10]) .stop)))))))))))))))))))))) (.cons .stop (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 0, 1, 13, 3, 6, 7] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 3, 7] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 10, 1, 13, 3] [12, 2, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 3] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 10]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 11] [12, 2, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 14]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 3, 15, 6, 7] [12, 2, 4, 16, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 3, 16, 6, 7] [12, 2, 4, 15, 5, 17]) (.cons (.node 5 (.cons (.leaf [8, 19, 9, 10, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 17, 6, 18] [12, 2, 4, 15, 5, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 10]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 11] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 14]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 16, 6, 7] [12, 1, 13, 3, 5, 15]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 16]) (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 18] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 20, 10]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 10, 1, 13, 3, 18] [12, 2, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3] [12, 2, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 20, 10]) .stop)))))))))))))))))))))) (.cons (.node 9 (.cons .stop (.cons (.leaf [8, 19, 10, 0, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.node 3 (.cons (.leaf [8, 19, 9, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 0]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.node 14 (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 0]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 5, 17, 4, 15]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 6, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 10]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 11]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14]) (.cons .stop (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 15, 5, 17, 4]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 16, 5, 17, 4]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 17, 4, 15, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 18] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 2, 3] [12, 1, 13, 14, 20, 10]) .stop)))))))))))))))))))))) (.cons .stop (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 6, 7] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 7] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 10, 1, 13, 3] [12, 2, 4, 15, 5, 6, 7, 9]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 10]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 11]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 14]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 15, 6, 7] [12, 2, 4, 16, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 16, 6, 7] [12, 2, 4, 15, 5, 17]) (.cons (.node 5 (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 0]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 17, 6, 18] [12, 2, 4, 15, 5, 7, 9]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5] [12, 2, 4, 15, 6, 7, 9]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5, 9]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 10]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 11]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 14]) (.cons (.leaf [8, 19, 9, 2, 4, 16, 6, 7] [12, 1, 13, 3, 5, 15]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 16]) (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 18] [12, 2, 4, 15, 6, 7, 9]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5] [12, 2, 4, 15, 6, 7, 9]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 20, 10]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 10, 1, 13, 3, 18] [12, 2, 4, 15, 5, 6, 7, 9]) (.cons (.leaf [8, 19, 10, 1, 13, 3] [12, 2, 4, 15, 5, 6, 7, 9]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 20, 10]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 9, 3, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9] [12, 1, 13, 2]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 10, 0, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9, 11]) (.cons (.leaf [8, 19, 10, 0, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.leaf [8, 19, 10, 0, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.leaf [8, 19, 9, 14, 3, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 16, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 17, 4, 15, 5] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 18] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 20] [12, 1, 13, 2]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 9, 0, 3, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 10] [12, 1, 13, 2]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 0, 13, 3, 4, 15, 5, 6, 7] [12, 1, 14, 2]) (.cons (.leaf [8, 19, 9, 0, 14, 3, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 16, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 17, 4, 15, 5] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 18] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 0, 20] [12, 1, 13, 2]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 2] [12, 10]) (.cons (.leaf [8, 19, 9, 10, 1, 13, 2] [12, 11]) (.cons .stop (.cons (.leaf [8, 19, 10, 1, 14, 2] [12, 13, 3, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 14, 3, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 16, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 2] [12, 17, 4, 15, 5]) (.cons (.leaf [8, 19, 10, 1, 13, 2] [12, 18, 7, 9, 0]) (.cons (.leaf [8, 20, 10, 1, 13, 2] [12, 19, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 2] [12, 20, 10]) .stop))))))))))))))))))))))
set_option maxRecDepth 100000 in
def t1 : Tr := (.node 10 (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 10, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 10, 3, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10] [12, 1, 13, 2]) (.cons .stop (.cons (.leaf [8, 19, 10, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9, 0]) (.cons t0 (.cons (.leaf [8, 19, 10, 13, 2, 4, 15, 6, 18] [12, 1, 14, 3, 5, 17, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 10, 14, 3, 4, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 15, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 16, 5, 6, 7] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 17, 4, 15, 5] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 18] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10] [12, 1, 13, 2]) (.cons (.leaf [8, 19, 9, 10, 20] [12, 1, 13, 2]) .stop))))))))))))))))))))))
set_option maxRecDepth 100000 in
def t2 : Tr := (.node 2 (.cons (.leaf [8, 19, 9, 0, 11, 2] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons t1 (.cons .stop (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 4, 15, 6, 18] [12, 2, 5, 17, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 6, 7] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 7] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 10, 0, 11, 2] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 4, 15, 5, 6, 7] [12, 2]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 13] [12, 1, 14, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 14] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 15, 6, 7] [12, 1, 13, 3, 4, 16, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 16, 6, 7] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 4, 15, 5, 6, 18] [12, 2, 17, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 18] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2] [12, 1, 13, 3, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 20] [12, 1, 13, 3, 4, 15, 5, 17]) .stop))))))))))))))))))))))
set_option maxRecDepth 100000 in
def tr : Tr := (.node 17 (.cons (.node 9 (.cons .stop (.cons (.leaf [8, 19, 10, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.leaf [8, 19, 9, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17, 0]) (.cons (.leaf [8, 19, 10, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.leaf [8, 19, 9, 4, 15, 6, 7] [12, 1, 13, 2, 3, 5, 17, 0]) (.cons (.leaf [8, 19, 10, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.leaf [8, 19, 9, 6, 7] [12, 1, 13, 2, 3, 4, 15, 5, 17, 0]) (.cons (.leaf [8, 19, 9, 7] [12, 1, 13, 2, 3, 4, 15, 5, 17, 0]) (.cons (.leaf [8, 19, 9] [12, 1, 13, 2, 3, 4, 15, 5, 17, 0]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17, 0]) (.cons (.leaf [8, 19, 10, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.leaf [8, 19, 10, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.leaf [8, 19, 9, 14, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17, 0]) (.cons (.leaf [8, 19, 9, 15, 6, 7] [12, 1, 13, 2, 3, 4, 16, 5, 17, 0]) (.cons (.leaf [8, 19, 9, 16, 6, 7] [12, 1, 13, 2, 3, 4, 15, 5, 17, 0]) (.cons (.leaf [8, 19, 10, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 9]) (.cons (.leaf [8, 19, 9, 18, 7] [12, 1, 13, 2, 3, 4, 15, 5, 17, 0]) (.cons (.leaf [8, 19, 9] [12, 1, 13, 2, 3, 4, 15, 5, 17, 0]) (.cons (.leaf [8, 19, 9, 20] [12, 1, 13, 2, 3, 4, 15, 5, 17, 0]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17]) (.cons (.node 3 (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.node 14 (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 4, 15, 5, 6, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 5, 6, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 6, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 10]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14]) (.cons .stop (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 15, 5, 6, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 16, 5, 6, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 17, 6, 7] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14, 18] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 14] [12, 2, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 3] [12, 1, 13, 14, 20, 10]) .stop)))))))))))))))))))))) (.cons .stop (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 6, 7] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 7] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 10, 1, 13, 3] [12, 2, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3] [12, 2, 4, 15, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 10]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 11] [12, 2, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 14]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 15, 6, 7] [12, 2, 4, 16, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 16, 6, 7] [12, 2, 4, 15, 5, 17]) (.cons (.node 5 (.cons (.leaf [8, 19, 9, 10, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 17, 6, 18] [12, 2, 4, 15, 5, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 17, 6, 7] [12, 2, 4, 15, 5, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 10]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 11] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 14]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 16, 6, 7] [12, 1, 13, 3, 5, 15]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 16]) (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 18] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 20, 10]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 10, 1, 13, 3, 18] [12, 2, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3] [12, 2, 4, 15, 5, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 5, 6, 7] [12, 1, 13, 3, 20, 10]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17]) (.cons t2 (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17]) (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 17] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.node 7 (.cons (.leaf [8, 19, 9, 10, 1, 13, 3, 5, 17] [12, 2, 4, 15, 6, 7, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 5, 17] [12, 2, 4, 15, 6, 7]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 5, 17] [12, 2, 4, 15, 6, 7]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 5, 17] [12, 2, 4, 15, 6, 7]) (.cons .stop (.cons .stop (.cons .stop (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 10]) (.cons (.leaf [8, 19, 9, 10, 1, 13, 3, 5, 17] [12, 2, 4, 15, 6, 7, 11]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 14]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 16, 6, 18] [12, 1, 13, 3, 5, 17, 7, 15]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 16]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7]) (.cons (.leaf [8, 19, 9, 0, 11, 1, 13, 3, 5, 17] [12, 2, 4, 15, 6, 7, 18]) (.cons (.leaf [8, 20, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 19, 10]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 18] [12, 1, 13, 3, 5, 17, 7, 20, 10]) .stop)))))))))))))))))))))) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17, 10]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 17, 11] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17, 14]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 16, 6, 7] [12, 1, 13, 3, 5, 17, 15]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17, 16]) (.cons .stop (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 17, 18] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 10, 1, 13, 3, 5, 17] [12, 2, 4, 15, 6, 7, 9, 0]) (.cons (.leaf [8, 19, 9, 0, 11, 2, 4, 15, 6, 7] [12, 1, 13, 3, 5, 17, 20, 10]) .stop))))))))))))))))))))))

end PEqualNP.Outside.L_lib_29494_aux

theorem PEqualNP.Outside.L_lib_29494 : (let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [15, 16], [6, 17], [7, 18], [8, 9], [19, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6, 16], [5, 6], [6, 7], [7, 8], [9, 10, 20], [9, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29494_aux.main 21 8 12 [[11, 12], [13, 14], [3, 4], [4, 5], [15, 16], [6, 17], [7, 18], [8, 9], [19, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6, 16], [5, 6], [6, 7], [7, 8], [9, 10, 20], [9, 10]] PEqualNP.Outside.L_lib_29494_aux.tr (by decide) (by decide +kernel) M hM
