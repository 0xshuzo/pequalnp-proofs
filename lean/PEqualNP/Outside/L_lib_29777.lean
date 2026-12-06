import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29777

def NN : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 4], [4, 11], [12, 13], [6, 14], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6]]

def D0 : List (List ℕ) := [[7, 8, 9], [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 2, 5, 6, 7, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14], [1, 2, 8, 9], [1, 2, 9], [0, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14], [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 13, 14], [5, 6, 13], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14], [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]]

def gok (D : List (List ℕ)) (X : List ℕ) (v : ℕ) : Bool :=
  (NN.getD v []).any (fun w => X.contains w) || (D.getD v []).all (fun w => X.contains w)

def leafOK (D : List (List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 0 && B.contains 14 && A.all (fun v => !B.contains v) &&
  A.all (gok D A) && B.all (gok D B) && A.all (fun v => decide (v < 15)) &&
  B.all (fun v => decide (v < 15))

inductive T where
  | leaf (A B : List ℕ)
  | empty (v : ℕ)
  | split (v : ℕ) (X : List ℕ) (l r : T)

def check : List (List ℕ) → T → Bool
  | D, .leaf A B => leafOK D A B
  | D, .empty v => decide (v < 15) && (D.getD v []).isEmpty
  | D, .split v X l r =>
      check (D.set v ((D.getD v []).filter (fun w => X.contains w))) l &&
      check (D.set v ((D.getD v []).filter (fun w => !X.contains w))) r

def Sep (M : List (List ℕ)) : Prop := ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Inv (M D : List (List ℕ)) : Prop := ∀ v, v < 15 → ∃ w ∈ D.getD v [], w ∈ M.getD v []

theorem walkA (M : List (List ℕ)) (LA : List ℕ) (a : ℕ) (ha : a ∈ LA)
    (hA : ∀ v ∈ LA, ∃ w ∈ LA, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, p i ∈ LA := by
  choose f hf1 hf2 using hA
  let g : {v // v ∈ LA} → {v // v ∈ LA} := fun x => ⟨f x.1 x.2, hf1 x.1 x.2⟩
  refine ⟨fun i => (g^[i] ⟨a, ha⟩).1, rfl, ?_, fun i => (g^[i] ⟨a, ha⟩).2⟩
  intro i
  show (g^[i+1] ⟨a, ha⟩).1 ∈ _
  rw [Function.iterate_succ_apply']
  exact hf2 _ _

theorem extra (L K : List ℕ) (hK : K.length = 2) (hc : 3 ≤ L.toFinset.card) :
    ∃ w ∈ L, w ∉ K := by
  by_contra h
  push Not at h
  have hs : L.toFinset ⊆ K.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact h x hx
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le K
  omega

theorem closed_of_gok (M D : List (List ℕ))
    (hN : ∀ v, v < 15 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) (hI : Inv M D) (X : List ℕ)
    (h1 : X.all (gok D X) = true) (h2 : X.all (fun v => decide (v < 15)) = true) :
    ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  rw [List.all_eq_true] at h1 h2
  have hvn : v < 15 := by simpa using h2 v hv
  have hg := h1 v hv
  simp only [gok, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at hg
  rcases hg with ⟨w, hw, hwX⟩ | hall
  · exact ⟨w, hwX, hN v hvn w hw⟩
  · obtain ⟨w, hw, hwM⟩ := hI v hvn
    exact ⟨w, hall w hw, hwM⟩

theorem getD_set' (D : List (List ℕ)) (v u : ℕ) (l : List ℕ) (hu : u ≠ v) :
    (D.set v l).getD u [] = D.getD u [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right (Ne.symm hu)]

theorem getD_set_self (D : List (List ℕ)) (v : ℕ) (l : List ℕ) (hv : v < D.length) :
    (D.set v l).getD v [] = l := by
  simp [List.getD_eq_getElem?_getD, hv]

theorem inv_split (M D : List (List ℕ)) (hI : Inv M D) (v : ℕ) (X : List ℕ) :
    Inv M (D.set v ((D.getD v []).filter (fun w => X.contains w))) ∨
    Inv M (D.set v ((D.getD v []).filter (fun w => !X.contains w))) := by
  by_cases hv : v < 15
  · obtain ⟨w, hw, hwM⟩ := hI v hv
    have hlen : v < D.length := by
      by_contra hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hw
      simp at hw
    by_cases hx : X.contains w = true
    · left
      intro u hu
      by_cases huv : u = v
      · subst huv
        rw [getD_set_self D u _ hlen]
        exact ⟨w, List.mem_filter.mpr ⟨hw, hx⟩, hwM⟩
      · rw [getD_set' D v u _ huv]; exact hI u hu
    · right
      intro u hu
      by_cases huv : u = v
      · subst huv
        rw [getD_set_self D u _ hlen]
        exact ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hx⟩, hwM⟩
      · rw [getD_set' D v u _ huv]; exact hI u hu
  · left
    intro u hu
    have huv : u ≠ v := by omega
    rw [getD_set' D v u _ huv]; exact hI u hu

theorem sound (M : List (List ℕ))
    (hN : ∀ v, v < 15 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) :
    ∀ (t : T) (D : List (List ℕ)), check D t = true → Inv M D → Sep M
  | .leaf A B, D, h, hI => by
      simp only [check, leafOK, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨h0, h20⟩, hd⟩, hA⟩, hB⟩, hA19⟩, hB19⟩ := h
      have cA := closed_of_gok M D hN hI A hA hA19
      have cB := closed_of_gok M D hN hI B hB hB19
      obtain ⟨p, hp0, hp1, hp2⟩ := walkA M A 0 (by simpa using h0) cA
      obtain ⟨q, hq0, hq1, hq2⟩ := walkA M B 14 (by simpa using h20) cB
      refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, ?_⟩
      intro i j hij
      rw [List.all_eq_true] at hd
      have h1 := hd (p i) (hp2 i)
      rw [hij] at h1
      have h2 := hq2 j
      simp [h2] at h1
  | .empty v, D, h, hI => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨w, hw, -⟩ := hI v h.1
      rw [h.2] at hw
      cases hw
  | .split v X l r, D, h, hI => by
      simp only [check, Bool.and_eq_true] at h
      rcases inv_split M D hI v X with h1 | h1
      · exact sound M hN l _ h.1 h1
      · exact sound M hN r _ h.2 h1

theorem inv0 (M : List (List ℕ))
    (hN : ∀ v, v < 15 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 15 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 15 → ∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) : Inv M D0 := by
  intro v hv
  interval_cases v
  · exact ⟨7, by simp [D0], hN 0 (by norm_num) 7 (by simp [NN])⟩
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 1 []) (NN.getD 1 []) (by decide) (hcard 1 (by norm_num))
    have hr := hrange 1 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 2 []) (NN.getD 2 []) (by decide) (hcard 2 (by norm_num))
    have hr := hrange 2 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 3 []) (NN.getD 3 []) (by decide) (hcard 3 (by norm_num))
    have hr := hrange 3 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 4 []) (NN.getD 4 []) (by decide) (hcard 4 (by norm_num))
    have hr := hrange 4 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 5 []) (NN.getD 5 []) (by decide) (hcard 5 (by norm_num))
    have hr := hrange 5 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 6 []) (NN.getD 6 []) (by decide) (hcard 6 (by norm_num))
    have hr := hrange 6 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · exact ⟨1, by simp [D0], hN 7 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 8 (by norm_num) 1 (by simp [NN])⟩
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 9 []) (NN.getD 9 []) (by decide) (hcard 9 (by norm_num))
    have hr := hrange 9 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 10 []) (NN.getD 10 []) (by decide) (hcard 10 (by norm_num))
    have hr := hrange 10 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 11 []) (NN.getD 11 []) (by decide) (hcard 11 (by norm_num))
    have hr := hrange 11 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · exact ⟨5, by simp [D0], hN 12 (by norm_num) 5 (by simp [NN])⟩
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 13 []) (NN.getD 13 []) (by decide) (hcard 13 (by norm_num))
    have hr := hrange 13 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 14 []) (NN.getD 14 []) (by decide) (hcard 14 (by norm_num))
    have hr := hrange 14 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega

def tree : T :=
  (.split 6 [6, 14]
   (.leaf [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13] [6, 14])
   (.split 14 [5, 11, 13, 14]
    (.leaf [0, 1, 2, 3, 4, 6, 7, 12] [5, 11, 13, 14])
    (.split 14 [5, 11, 12, 14]
     (.leaf [0, 1, 2, 3, 4, 6, 7, 13] [5, 11, 12, 14])
     (.split 14 [3, 5, 10, 11, 13, 14]
      (.leaf [0, 1, 2, 4, 6, 7, 12] [3, 5, 10, 11, 13, 14])
      (.split 14 [1, 3, 5, 8, 9, 10, 11, 13, 14]
       (.leaf [0, 2, 4, 6, 7, 12] [1, 3, 5, 8, 9, 10, 11, 13, 14])
       (.split 13 [0, 2, 4, 7, 8, 9, 12, 13]
        (.leaf [0, 2, 4, 7, 8, 9, 12, 13] [1, 3, 5, 6, 10, 11, 14])
        (.split 4 [0, 2, 4, 7, 8, 9]
         (.leaf [0, 2, 4, 7, 8, 9] [1, 3, 5, 6, 10, 11, 12, 13, 14])
         (.split 2 [0, 2, 7, 8, 9]
          (.leaf [0, 2, 7, 8, 9] [1, 3, 4, 5, 6, 10, 11, 12, 13, 14])
          (.split 9 [0, 7, 8, 9]
           (.leaf [0, 7, 8, 9] [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14])
           (.split 13 [2, 4, 7, 9, 12, 13, 14]
            (.leaf [0, 1, 3, 5, 6, 8, 10, 11] [2, 4, 7, 9, 12, 13, 14])
            (.split 6 [5, 6, 14]
             (.leaf [0, 1, 2, 3, 4, 7, 10, 11, 12, 13] [5, 6, 14])
             (.split 6 [5, 6, 12, 14]
              (.leaf [0, 1, 2, 3, 4, 7, 10, 11, 13] [5, 6, 12, 14])
              (.split 4 [2, 4, 7, 9, 14]
               (.leaf [0, 1, 3, 5, 6, 8, 10, 11] [2, 4, 7, 9, 14])
               (.split 11 [0, 1, 3, 6, 8, 9, 10, 11, 13]
                (.leaf [0, 1, 3, 6, 8, 9, 10, 11, 13] [2, 4, 5, 7, 12, 14])
                (.split 11 [0, 1, 3, 6, 8, 9, 10, 11, 12]
                 (.leaf [0, 1, 3, 6, 8, 10, 11, 12] [2, 4, 5, 7, 9, 13, 14])
                 (.split 3 [0, 1, 3, 6, 8, 9, 10, 13]
                  (.leaf [0, 1, 3, 6, 8, 9, 10, 13] [2, 4, 5, 7, 11, 12, 14])
                  (.split 3 [0, 1, 3, 6, 8, 9, 10, 12]
                   (.leaf [0, 1, 3, 6, 8, 10, 12] [2, 4, 5, 7, 9, 11, 13, 14])
                   (.split 10 [0, 1, 6, 8, 9, 10, 13]
                    (.leaf [0, 1, 6, 8, 9, 10, 13] [2, 3, 4, 5, 7, 11, 12, 14])
                    (.split 10 [0, 1, 6, 8, 9, 10, 12]
                     (.leaf [0, 1, 6, 8, 10, 12] [2, 3, 4, 5, 7, 9, 11, 13, 14])
                     (.split 1 [0, 1, 6, 8, 9, 13]
                      (.leaf [0, 1, 6, 8, 9, 13] [2, 3, 4, 5, 7, 10, 11, 12, 14])
                      (.split 1 [0, 1, 6, 8, 9, 12]
                       (.leaf [0, 1, 6, 8, 12] [2, 3, 4, 5, 7, 9, 10, 11, 13, 14])
                       (.split 3 [0, 2, 3, 8, 9]
                        (.leaf [0, 2, 3, 8] [1, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])
                        (.split 14 [1, 3, 5, 7, 9, 10, 11, 13, 14]
                         (.leaf [0, 2, 4, 6, 8, 12] [1, 3, 5, 7, 9, 10, 11, 13, 14])
                         (.split 11 [0, 1, 3, 6, 7, 8, 9, 10, 11, 13]
                          (.leaf [0, 1, 3, 7, 10, 11] [2, 4, 5, 8, 9, 12, 13, 14])
                          (.split 3 [0, 1, 3, 6, 7, 8, 9, 10, 13]
                           (.leaf [0, 1, 3, 7, 10] [2, 4, 5, 8, 9, 11, 12, 13, 14])
                           (.split 10 [0, 1, 6, 7, 8, 9, 10, 13]
                            (.leaf [0, 1, 7, 10] [2, 3, 4, 5, 8, 9, 11, 12, 13, 14])
                            (.split 1 [0, 1, 6, 7, 8, 9, 13]
                             (.leaf [0, 1, 7] [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14])
                             (.split 13 [0, 2, 4, 7, 8, 9, 11, 12, 13]
                              (.leaf [0, 2, 4, 7, 11, 12, 13] [1, 3, 5, 6, 8, 9, 10, 14])
                              (.split 6 [5, 6, 11, 14]
                               (.leaf [0, 1, 2, 3, 4, 7, 10, 12, 13] [5, 6, 11, 14])
                               (.split 4 [0, 2, 4, 7, 8, 9, 11]
                                (.leaf [0, 2, 4, 7, 11] [1, 3, 5, 6, 8, 9, 10, 12, 13, 14])
                                (.split 2 [0, 2, 7, 8, 9, 10]
                                 (.leaf [0, 2, 7, 10] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14])
                                 (.split 9 [0, 5, 6, 7, 8, 9, 11]
                                  (.leaf [0, 5, 6, 7, 8, 9, 11] [1, 2, 3, 4, 10, 12, 13, 14])
                                  (.split 9 [0, 5, 6, 7, 8, 9, 11, 12]
                                   (.leaf [0, 5, 6, 7, 8, 9, 12] [1, 2, 3, 4, 10, 11, 13, 14])
                                   (.split 9 [0, 6, 7, 8, 9, 13]
                                    (.leaf [0, 6, 7, 8, 9, 13] [1, 2, 3, 4, 5, 10, 11, 12, 14])
                                    (.split 5 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]
                                     (.split 6 [6, 13, 14]
                                      (.leaf [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12] [6, 13, 14])
                                      (.split 6 [5, 6, 8, 9, 11, 14]
                                       (.split 9 [5, 6, 8, 9, 11, 14]
                                        (.leaf [0, 1, 2, 3, 4, 7, 10, 12, 13] [5, 6, 8, 9, 11, 14])
                                        (.split 2 [0, 1, 2, 7]
                                         (.leaf [0, 1, 2, 7] [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14])
                                         (.split 2 [2, 5, 6, 8, 9, 11, 14]
                                          (.leaf [0, 1, 3, 4, 7, 10, 12, 13] [2, 5, 6, 8, 9, 11, 14])
                                          (.split 2 [2, 5, 6, 8, 9, 11, 12, 14]
                                           (.leaf [0, 1, 3, 4, 7, 10, 13] [2, 5, 6, 8, 9, 11, 12, 14])
                                           (.split 5 [0, 1, 2, 5, 7, 11, 13]
                                            (.leaf [0, 1, 2, 5, 7, 11, 13] [3, 4, 6, 8, 9, 10, 12, 14])
                                            (.leaf [0, 3, 4, 5, 7, 8, 9, 10, 12] [1, 2, 6, 11, 13, 14]))))))
                                       (.split 5 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13]
                                        (.split 6 [4, 6, 12, 13, 14]
                                         (.leaf [0, 1, 2, 3, 5, 7, 8, 9, 10, 11] [4, 6, 12, 13, 14])
                                         (.split 11 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 13]
                                          (.split 14 [4, 5, 12, 13, 14]
                                           (.leaf [0, 1, 2, 3, 7, 11] [4, 5, 12, 13, 14])
                                           (.split 2 [2, 8, 9, 11, 14]
                                            (.leaf [0, 1, 3, 4, 5, 6, 7, 10, 12] [2, 8, 9, 11, 14])
                                            (.split 2 [2, 5, 8, 9, 11, 13, 14]
                                             (.leaf [0, 1, 3, 4, 6, 7, 10, 12] [2, 5, 8, 9, 11, 13, 14])
                                             (.split 2 [2, 5, 8, 9, 11, 12, 14]
                                              (.leaf [0, 1, 3, 4, 7, 10, 13] [2, 5, 8, 9, 11, 12, 14])
                                              (.split 10 [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13]
                                               (.leaf [0, 1, 4, 5, 6, 7, 10, 12] [2, 3, 8, 9, 11, 14])
                                               (.split 10 [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 13]
                                                (.leaf [0, 1, 4, 6, 7, 10, 11, 12] [2, 3, 5, 8, 9, 13, 14])
                                                (.leaf [0, 2, 3, 7, 11] [1, 4, 5, 6, 8, 9, 10, 12, 13, 14])))))))
                                          (.split 5 [0, 2, 4, 5, 7, 8, 9, 12, 13]
                                           (.leaf [0, 2, 4, 5, 7, 8, 9, 12] [1, 3, 6, 10, 11, 13, 14])
                                           (.split 6 [2, 4, 6, 8, 9, 12, 13, 14]
                                            (.leaf [0, 1, 3, 5, 7, 10, 11] [2, 4, 6, 8, 9, 12, 13, 14])
                                            (.split 2 [0, 1, 2, 8]
                                             (.leaf [0, 1, 2, 8] [3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14])
                                             (.split 6 [2, 4, 6, 7, 9, 12, 13, 14]
                                              (.leaf [0, 1, 3, 5, 8, 10, 11] [2, 4, 6, 7, 9, 12, 13, 14])
                                              (.split 5 [0, 1, 2, 4, 5, 7, 8, 9, 12, 13]
                                               (.leaf [0, 1, 2, 4, 5, 7, 12] [3, 6, 10, 11, 13, 14])
                                               (.split 13 [0, 1, 2, 4, 7, 8, 9, 12, 13]
                                                (.leaf [0, 1, 2, 4, 7, 12, 13] [3, 5, 6, 10, 11, 14])
                                                (.split 4 [0, 1, 2, 4, 7, 8, 9]
                                                 (.leaf [0, 1, 2, 4, 7] [3, 5, 6, 10, 11, 12, 13, 14])
                                                 (.split 1 [0, 1, 5, 6, 7, 8, 9, 11]
                                                  (.leaf [0, 1, 5, 6, 7, 11] [2, 3, 4, 8, 9, 10, 12, 13, 14])
                                                  (.split 1 [1, 6, 8, 9, 13, 14]
                                                   (.leaf [0, 2, 3, 4, 5, 7, 10, 11, 12] [1, 6, 8, 9, 13, 14])
                                                   (.split 1 [1, 4, 6, 8, 9, 12, 13, 14]
                                                    (.leaf [0, 2, 3, 5, 7, 10, 11] [1, 4, 6, 8, 9, 12, 13, 14])
                                                    (.split 13 [2, 4, 8, 9, 10, 12, 13, 14]
                                                     (.leaf [0, 1, 3, 5, 6, 7, 11] [2, 4, 8, 9, 10, 12, 13, 14])
                                                     (.split 10 [0, 1, 5, 6, 7, 8, 9, 10, 11]
                                                      (.leaf [0, 1, 5, 6, 7, 10, 11] [2, 3, 4, 8, 9, 12, 13, 14])
                                                      (.split 4 [2, 4, 8, 9, 10, 14]
                                                       (.leaf [0, 1, 3, 5, 6, 7, 11] [2, 4, 8, 9, 10, 14])
                                                       (.split 10 [1, 5, 6, 8, 9, 10, 11, 14]
                                                        (.leaf [0, 2, 3, 4, 7, 12, 13] [1, 5, 6, 8, 9, 10, 11, 14])
                                                        (.split 14 [2, 3, 8, 9, 11, 13, 14]
                                                         (.leaf [0, 1, 4, 5, 6, 7, 10, 12] [2, 3, 8, 9, 11, 13, 14])
                                                         (.split 2 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11]
                                                          (.leaf [0, 1, 2, 5, 6, 7, 11] [3, 4, 8, 9, 10, 12, 13, 14])
                                                          (.split 2 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12]
                                                           (.leaf [0, 1, 2, 5, 6, 7, 12] [3, 4, 8, 9, 10, 11, 13, 14])
                                                           (.split 2 [0, 1, 2, 6, 7, 8, 9, 10, 13]
                                                            (.leaf [0, 1, 2, 6, 7, 13] [3, 4, 5, 8, 9, 10, 11, 12, 14])
                                                            (.split 6 [2, 5, 6, 8, 9, 10, 11, 14]
                                                             (.leaf [0, 1, 3, 4, 7, 12, 13] [2, 5, 6, 8, 9, 10, 11, 14])
                                                             (.split 5 [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 13]
                                                              (.leaf [0, 1, 2, 4, 5, 7, 10, 12] [3, 6, 11, 13, 14])
                                                              (.leaf [0, 2, 3, 5, 7, 11] [1, 4, 6, 8, 9, 10, 12, 13, 14])))))))))))))))))))))))
                                        (.split 10 [1, 6, 8, 9, 10, 13, 14]
                                         (.leaf [0, 2, 3, 4, 5, 7, 12] [1, 6, 8, 9, 10, 13, 14])
                                         (.split 1 [1, 6, 8, 9, 13, 14]
                                          (.leaf [0, 2, 3, 4, 5, 7, 12] [1, 6, 8, 9, 13, 14])
                                          (.split 11 [1, 3, 6, 8, 9, 10, 11, 13, 14]
                                           (.leaf [0, 2, 4, 5, 7, 12] [1, 3, 6, 8, 9, 10, 11, 13, 14])
                                           (.split 6 [4, 5, 6, 12, 13, 14]
                                            (.leaf [0, 1, 2, 3, 7, 11] [4, 5, 6, 12, 13, 14])
                                            (.split 14 [4, 5, 12, 13, 14]
                                             (.leaf [0, 1, 2, 3, 7, 11] [4, 5, 12, 13, 14])
                                             (.split 2 [2, 8, 9, 11, 14]
                                              (.leaf [0, 1, 3, 4, 5, 7, 10, 12] [2, 8, 9, 11, 14])
                                              (.split 2 [2, 5, 8, 9, 11, 13, 14]
                                               (.leaf [0, 1, 3, 4, 6, 7, 10, 12] [2, 5, 8, 9, 11, 13, 14])
                                               (.split 2 [2, 5, 8, 9, 11, 12, 14]
                                                (.leaf [0, 1, 3, 4, 7, 10, 13] [2, 5, 8, 9, 11, 12, 14])
                                                (.split 3 [2, 3, 8, 9, 14]
                                                 (.leaf [0, 1, 4, 5, 7, 10, 11, 12] [2, 3, 8, 9, 14])
                                                 (.split 10 [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13]
                                                  (.leaf [0, 1, 4, 5, 7, 10, 12] [2, 3, 8, 9, 11, 14])
                                                  (.leaf [0, 1, 4, 6, 7, 10, 11, 12] [2, 3, 5, 8, 9, 13, 14]))))))))))))))
                                     (.split 6 [4, 6, 12, 14]
                                      (.leaf [0, 1, 2, 3, 5, 7, 11, 13] [4, 6, 12, 14])
                                      (.split 6 [2, 4, 6, 8, 9, 12, 14]
                                       (.leaf [0, 1, 3, 5, 7, 10, 11, 13] [2, 4, 6, 8, 9, 12, 14])
                                       (.split 10 [1, 6, 8, 9, 10, 14]
                                        (.leaf [0, 2, 3, 4, 5, 7, 12, 13] [1, 6, 8, 9, 10, 14])
                                        (.split 1 [1, 6, 8, 9, 14]
                                         (.leaf [0, 2, 3, 4, 5, 7, 12, 13] [1, 6, 8, 9, 14])
                                         (.split 10 [1, 4, 6, 8, 9, 10, 12, 14]
                                          (.leaf [0, 2, 3, 5, 7, 11, 13] [1, 4, 6, 8, 9, 10, 12, 14])
                                          (.split 13 [2, 3, 4, 8, 9, 12, 13, 14]
                                           (.leaf [0, 1, 5, 6, 7, 10, 11] [2, 3, 4, 8, 9, 12, 13, 14])
                                           (.split 6 [3, 5, 6, 11, 14]
                                            (.leaf [0, 1, 2, 4, 7, 10, 12, 13] [3, 5, 6, 11, 14])
                                            (.split 4 [2, 3, 4, 8, 9, 14]
                                             (.leaf [0, 1, 5, 6, 7, 10, 11] [2, 3, 4, 8, 9, 14])
                                             (.split 1 [1, 4, 6, 8, 9, 12, 14]
                                              (.leaf [0, 2, 3, 5, 7, 11, 13] [1, 4, 6, 8, 9, 12, 14])
                                              (.split 13 [2, 4, 8, 9, 10, 12, 13, 14]
                                               (.leaf [0, 1, 3, 5, 6, 7, 11] [2, 4, 8, 9, 10, 12, 13, 14])
                                               (.split 6 [5, 6, 10, 11, 14]
                                                (.leaf [0, 1, 2, 3, 4, 7, 12, 13] [5, 6, 10, 11, 14])
                                                (.split 4 [2, 4, 8, 9, 10, 14]
                                                 (.leaf [0, 1, 3, 5, 6, 7, 11] [2, 4, 8, 9, 10, 14])
                                                 (.split 11 [1, 3, 6, 8, 9, 10, 11, 14]
                                                  (.leaf [0, 2, 4, 5, 7, 12, 13] [1, 3, 6, 8, 9, 10, 11, 14])
                                                  (.split 6 [4, 5, 6, 12, 13, 14]
                                                   (.leaf [0, 1, 2, 3, 7, 11] [4, 5, 6, 12, 13, 14])
                                                   (.leaf [0, 1, 3, 5, 8, 10, 11, 13] [2, 4, 6, 7, 9, 12, 14]))))))))))))))))))))))))))))))))))))))))))))))))))

theorem tree_ok : check D0 tree = true := by decide +kernel

theorem main (M : List (List ℕ))
    (hN : ∀ v, v < 15 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 15 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 15 → ∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) : Sep M :=
  sound M hN tree D0 tree_ok (inv0 M hN hcard hrange)

end PEqualNP.Outside.L_lib_29777

open PEqualNP.Outside.L_lib_29777 in
theorem PEqualNP.Outside.L_lib_29777 : (
  let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 4], [4, 11], [12, 13], [6, 14], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  exact main M (fun v hv w hw => (hM v hv).1 w hw) (fun v hv => (hM v hv).2.2) (fun v hv => (hM v hv).2.1)
