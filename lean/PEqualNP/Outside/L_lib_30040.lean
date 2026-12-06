import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30040

def NN : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [0, 6], [0, 1]]

def D0 : List (List ℕ) := [[2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15], [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15], [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15], [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14], [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15], [0, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15], [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15], [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]]

def gok (D : List (List ℕ)) (X : List ℕ) (v : ℕ) : Bool :=
  (NN.getD v []).any (fun w => X.contains w) || (D.getD v []).all (fun w => X.contains w)

def leafOK (D : List (List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 4 && B.contains 11 && A.all (fun v => !B.contains v) &&
  A.all (gok D A) && B.all (gok D B) && A.all (fun v => decide (v < 16)) &&
  B.all (fun v => decide (v < 16))

inductive T where
  | leaf (A B : List ℕ)
  | empty (v : ℕ)
  | split (v : ℕ) (X : List ℕ) (l r : T)

def check : List (List ℕ) → T → Bool
  | D, .leaf A B => leafOK D A B
  | D, .empty v => decide (v < 16) && (D.getD v []).isEmpty
  | D, .split v X l r =>
      check (D.set v ((D.getD v []).filter (fun w => X.contains w))) l &&
      check (D.set v ((D.getD v []).filter (fun w => !X.contains w))) r

def Sep (M : List (List ℕ)) : Prop := ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Inv (M D : List (List ℕ)) : Prop := ∀ v, v < 16 → ∃ w ∈ D.getD v [], w ∈ M.getD v []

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
    (hN : ∀ v, v < 16 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) (hI : Inv M D) (X : List ℕ)
    (h1 : X.all (gok D X) = true) (h2 : X.all (fun v => decide (v < 16)) = true) :
    ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  rw [List.all_eq_true] at h1 h2
  have hvn : v < 16 := by simpa using h2 v hv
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
  by_cases hv : v < 16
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
    (hN : ∀ v, v < 16 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) :
    ∀ (t : T) (D : List (List ℕ)), check D t = true → Inv M D → Sep M
  | .leaf A B, D, h, hI => by
      simp only [check, leafOK, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨h0, h20⟩, hd⟩, hA⟩, hB⟩, hA19⟩, hB19⟩ := h
      have cA := closed_of_gok M D hN hI A hA hA19
      have cB := closed_of_gok M D hN hI B hB hB19
      obtain ⟨p, hp0, hp1, hp2⟩ := walkA M A 4 (by simpa using h0) cA
      obtain ⟨q, hq0, hq1, hq2⟩ := walkA M B 11 (by simpa using h20) cB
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
    (hN : ∀ v, v < 16 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 16 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 16 → ∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) : Inv M D0 := by
  intro v hv
  interval_cases v
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 0 []) (NN.getD 0 []) (by decide) (hcard 0 (by norm_num))
    have hr := hrange 0 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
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
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 7 []) (NN.getD 7 []) (by decide) (hcard 7 (by norm_num))
    have hr := hrange 7 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 8 []) (NN.getD 8 []) (by decide) (hcard 8 (by norm_num))
    have hr := hrange 8 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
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
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 12 []) (NN.getD 12 []) (by decide) (hcard 12 (by norm_num))
    have hr := hrange 12 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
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
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 15 []) (NN.getD 15 []) (by decide) (hcard 15 (by norm_num))
    have hr := hrange 15 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega

def tree : T :=
  (.split 13 [11, 12, 13]
   (.leaf [0, 1, 2, 3, 4, 5, 6] [11, 12, 13])
   (.split 12 [11, 12]
    (.leaf [0, 1, 2, 3, 4, 5, 6] [11, 12])
    (.split 3 [3, 11]
     (.leaf [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15] [3, 11])
     (.split 13 [2, 7, 8, 9, 11, 12, 13]
      (.leaf [0, 1, 3, 4, 5, 6, 10] [2, 7, 8, 9, 11, 12, 13])
      (.split 12 [2, 7, 8, 9, 11, 12]
       (.leaf [0, 1, 3, 4, 5, 6, 10] [2, 7, 8, 9, 11, 12])
       (.split 11 [2, 7, 8, 9, 11]
        (.leaf [0, 1, 3, 4, 5, 6, 10] [2, 7, 8, 9, 11])
        (.split 13 [0, 2, 7, 8, 9, 11, 12, 13, 14]
         (.leaf [1, 3, 4, 5, 6, 10, 15] [0, 2, 7, 8, 9, 11, 12, 13, 14])
         (.split 12 [0, 2, 7, 8, 9, 11, 12, 14]
          (.leaf [1, 3, 4, 5, 6, 10, 15] [0, 2, 7, 8, 9, 11, 12, 14])
          (.split 11 [0, 2, 7, 8, 9, 11, 14]
           (.leaf [1, 3, 4, 5, 6, 10, 15] [0, 2, 7, 8, 9, 11, 14])
           (.split 5 [4, 5]
            (.leaf [4, 5] [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
            (.split 13 [0, 2, 5, 7, 8, 9, 11, 12, 13, 14]
             (.leaf [1, 3, 4, 6, 10, 15] [0, 2, 5, 7, 8, 9, 11, 12, 13, 14])
             (.split 10 [1, 6, 9, 10, 11, 12, 13, 15]
              (.leaf [0, 2, 3, 4, 5, 7, 8, 14] [1, 6, 9, 10, 11, 12, 13, 15])
              (.split 3 [2, 3, 11, 12, 13]
               (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 10, 14] [2, 3, 11, 12, 13])
               (.split 9 [0, 3, 4, 5, 7, 8, 9, 14]
                (.leaf [0, 3, 4, 5, 7, 8, 9, 14] [1, 2, 6, 10, 11, 12, 13, 15])
                (.split 8 [0, 3, 4, 5, 7, 8, 14]
                 (.leaf [0, 3, 4, 5, 7, 8, 14] [1, 2, 6, 9, 10, 11, 12, 13, 15])
                 (.split 7 [0, 3, 4, 5, 7, 14]
                  (.leaf [0, 3, 4, 5, 7, 14] [1, 2, 6, 8, 9, 10, 11, 12, 13, 15])
                  (.split 0 [0, 3, 4, 5, 14]
                   (.leaf [0, 3, 4, 5, 14] [1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 15])
                   (.split 14 [3, 4, 5, 14]
                    (.leaf [3, 4, 5, 14] [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 15])
                    (.split 5 [3, 4, 5]
                     (.leaf [3, 4, 5] [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                     (.split 5 [4, 5, 12, 13]
                      (.leaf [4, 5, 12, 13] [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15])
                      (.split 0 [0, 4, 6]
                       (.leaf [0, 4, 6] [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                       (.split 12 [0, 2, 5, 7, 8, 9, 11, 12, 14]
                        (.leaf [1, 3, 4, 6, 10, 15] [0, 2, 5, 7, 8, 9, 11, 12, 14])
                        (.split 11 [0, 2, 5, 7, 8, 9, 11, 14]
                         (.leaf [1, 3, 4, 6, 10, 15] [0, 2, 5, 7, 8, 9, 11, 14])
                         (.split 10 [1, 4, 6, 9, 10, 12, 13, 15]
                          (.leaf [1, 4, 6, 10, 15] [0, 2, 3, 5, 7, 8, 9, 11, 12, 13, 14])
                          (.split 1 [1, 4, 6, 9, 12, 13, 15]
                           (.leaf [1, 4, 6, 9, 12, 13, 15] [0, 2, 3, 5, 7, 8, 10, 11, 14])
                           (.split 15 [4, 6, 12, 13, 15]
                            (.leaf [4, 6, 12, 13, 15] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 14])
                            (.split 6 [4, 6, 12, 13]
                             (.leaf [4, 6, 12, 13] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 14, 15])
                             (.split 6 [4, 6, 12, 13, 14]
                              (.leaf [4, 6, 14] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 15])
                              (.split 4 [2, 3, 4, 9]
                               (.leaf [2, 3, 4, 9] [0, 1, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15])
                               (.split 4 [4, 12, 13]
                                (.leaf [4, 12, 13] [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15])
                                (.split 13 [11, 12, 13, 15]
                                 (.split 15 [11, 12, 13, 15]
                                  (.leaf [0, 1, 2, 3, 4, 5, 6] [11, 12, 13, 15])
                                  (.split 15 [2, 7, 8, 9, 11, 12, 13, 15]
                                   (.leaf [0, 1, 3, 4, 5, 6, 10] [2, 7, 8, 9, 11, 12, 13, 15])
                                   (.split 1 [1, 9, 11, 12, 13, 15]
                                    (.leaf [0, 2, 3, 4, 5, 6, 7, 8] [1, 9, 11, 12, 13, 15])
                                    (.split 15 [2, 10, 11, 12, 13, 15]
                                     (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12, 13, 15])
                                     (.split 12 [2, 10, 11, 12]
                                      (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12])
                                      (.split 11 [2, 10, 11]
                                       (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11])
                                       (.split 9 [0, 3, 4, 5, 6, 7, 8, 9, 10, 14]
                                        (.leaf [0, 3, 4, 5, 6, 7, 8, 9, 10] [1, 2, 11, 12, 13, 15])
                                        (.split 8 [0, 3, 4, 5, 6, 7, 8, 10, 14]
                                         (.leaf [0, 3, 4, 5, 6, 7, 8, 10] [1, 2, 9, 11, 12, 13, 15])
                                         (.split 7 [0, 3, 4, 5, 6, 7, 10, 14]
                                          (.leaf [0, 3, 4, 5, 6, 7, 10] [1, 2, 8, 9, 11, 12, 13, 15])
                                          (.split 0 [0, 3, 4, 5, 6, 10, 14]
                                           (.leaf [0, 3, 4, 5, 6, 10] [1, 2, 7, 8, 9, 11, 12, 13, 15])
                                           (.split 12 [0, 1, 2, 7, 8, 9, 10, 11, 12]
                                            (.leaf [3, 4, 5, 6, 14, 15] [0, 1, 2, 7, 8, 9, 10, 11, 12])
                                            (.split 11 [0, 1, 2, 7, 8, 9, 10, 11]
                                             (.leaf [3, 4, 5, 6, 14, 15] [0, 1, 2, 7, 8, 9, 10, 11])
                                             (.split 6 [1, 2, 3, 4, 5, 6, 10, 14]
                                              (.leaf [1, 2, 3, 4, 5, 6, 10] [0, 7, 8, 9, 11, 12, 13, 14, 15])
                                              (.split 6 [1, 3, 4, 5, 6, 7, 10, 14]
                                               (.leaf [1, 3, 4, 5, 6, 7, 10] [0, 2, 8, 9, 11, 12, 13, 14, 15])
                                               (.split 6 [1, 3, 4, 5, 6, 9, 10, 14]
                                                (.leaf [1, 3, 4, 5, 6, 9, 10] [0, 2, 7, 8, 11, 12, 13, 14, 15])
                                                (.split 12 [2, 6, 7, 8, 9, 11, 12]
                                                 (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12])
                                                 (.split 11 [2, 6, 7, 8, 9, 11]
                                                  (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11])
                                                  (.split 14 [1, 2, 3, 4, 5, 10, 14]
                                                   (.leaf [1, 2, 3, 4, 5, 10, 14] [0, 6, 7, 8, 9, 11, 12, 13, 15])
                                                   (.split 15 [7, 8, 9, 11, 12, 13, 14, 15]
                                                    (.leaf [0, 1, 2, 3, 4, 5, 6] [7, 8, 9, 11, 12, 13, 14, 15])
                                                    (.split 14 [1, 3, 4, 5, 7, 10, 14]
                                                     (.leaf [1, 3, 4, 5, 7, 10, 14] [0, 2, 6, 8, 9, 11, 12, 13, 15])
                                                     (.split 14 [1, 3, 4, 5, 9, 10, 14]
                                                      (.leaf [1, 3, 4, 5, 9, 10, 14] [0, 2, 6, 7, 8, 11, 12, 13, 15])
                                                      (.split 5 [1, 2, 3, 4, 5, 10]
                                                       (.leaf [1, 2, 3, 4, 5, 10] [0, 6, 7, 8, 9, 11, 12, 13, 14, 15])
                                                       (.split 5 [1, 3, 4, 5, 7, 10]
                                                        (.leaf [1, 3, 4, 5, 7, 10] [0, 2, 6, 8, 9, 11, 12, 13, 14, 15])
                                                        (.split 5 [1, 3, 4, 5, 9, 10]
                                                         (.leaf [1, 3, 4, 5, 9, 10] [0, 2, 6, 7, 8, 11, 12, 13, 14, 15])
                                                         (.split 15 [5, 7, 8, 9, 11, 12, 13, 14, 15]
                                                          (.leaf [0, 1, 2, 3, 4, 6] [5, 7, 8, 9, 11, 12, 13, 14, 15])
                                                          (.split 3 [2, 3, 11, 12, 13, 15]
                                                           (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 10, 14] [2, 3, 11, 12, 13, 15])
                                                           (.split 3 [2, 3, 6, 11, 12, 13, 15]
                                                            (.leaf [0, 1, 4, 5, 7, 8, 9, 10, 14] [2, 3, 6, 11, 12, 13, 15])
                                                            (.split 2 [0, 1, 2, 4, 6, 7, 10]
                                                             (.leaf [0, 1, 2, 4, 6, 7, 10] [3, 5, 8, 9, 11, 12, 13, 14, 15])
                                                             (.split 3 [3, 10, 11]
                                                              (.leaf [0, 1, 2, 4, 5, 6, 8, 9, 12, 13, 14, 15] [3, 10, 11])
                                                              (.split 3 [1, 3, 10, 11]
                                                               (.leaf [0, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15] [1, 3, 10, 11])
                                                               (.split 10 [1, 4, 5, 6, 10, 12, 13, 15]
                                                                (.leaf [1, 4, 5, 6, 10, 15] [0, 2, 3, 7, 8, 9, 11, 12, 13, 14])
                                                                (.split 1 [1, 4, 5, 6, 12, 13, 15]
                                                                 (.leaf [1, 4, 5, 6, 15] [0, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14])
                                                                 (.split 5 [2, 3, 5, 11, 12, 13, 15]
                                                                  (.leaf [0, 1, 4, 6, 7, 8, 9, 10, 14] [2, 3, 5, 11, 12, 13, 15])
                                                                  (.split 10 [1, 6, 9, 10, 11, 12, 13, 14, 15]
                                                                   (.leaf [0, 2, 3, 4, 5, 7, 8] [1, 6, 9, 10, 11, 12, 13, 14, 15])
                                                                   (.split 3 [2, 3, 6, 11, 12, 13, 14, 15]
                                                                    (.leaf [0, 1, 4, 5, 7, 8, 9, 10] [2, 3, 6, 11, 12, 13, 14, 15])
                                                                    (.split 1 [1, 4, 5, 6, 12, 13, 14, 15]
                                                                     (.leaf [1, 4, 5, 6, 14, 15] [0, 2, 3, 7, 8, 9, 10, 11, 12, 13])
                                                                     (.split 14 [4, 5, 12, 13, 14]
                                                                      (.leaf [4, 5, 12, 13, 14] [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 15])
                                                                      (.split 14 [2, 3, 5, 11, 12, 13, 14, 15]
                                                                       (.leaf [0, 1, 4, 6, 7, 8, 9, 10] [2, 3, 5, 11, 12, 13, 14, 15])
                                                                       (.split 10 [0, 1, 6, 7, 9, 10, 11, 12, 13, 15]
                                                                        (.leaf [2, 3, 4, 5, 8, 14] [0, 1, 6, 7, 9, 10, 11, 12, 13, 15])
                                                                        (.split 7 [0, 2, 3, 4, 5, 6, 7, 9, 14]
                                                                         (.leaf [0, 2, 3, 4, 5, 6, 7, 9] [1, 8, 10, 11, 12, 13, 14, 15])
                                                                         (.leaf [2, 3, 4, 5, 8, 14] [0, 6, 7, 9, 11, 12, 13, 15])))))))))))))))))))))))))))))))))))))))))
                                 (.split 12 [11, 12, 15]
                                  (.split 15 [11, 12, 15]
                                   (.leaf [0, 1, 2, 3, 4, 5, 6] [11, 12, 15])
                                   (.split 15 [2, 7, 8, 9, 11, 12, 15]
                                    (.leaf [0, 1, 3, 4, 5, 6, 10] [2, 7, 8, 9, 11, 12, 15])
                                    (.split 1 [1, 9, 11, 12, 15]
                                     (.leaf [0, 2, 3, 4, 5, 6, 7, 8] [1, 9, 11, 12, 15])
                                     (.split 13 [2, 10, 11, 12, 13]
                                      (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12, 13])
                                      (.split 15 [2, 10, 11, 12, 15]
                                       (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12, 15])
                                       (.split 11 [2, 10, 11]
                                        (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11])
                                        (.split 9 [0, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
                                         (.leaf [0, 3, 4, 5, 6, 7, 8, 9, 10, 13] [1, 2, 11, 12, 15])
                                         (.split 8 [0, 3, 4, 5, 6, 7, 8, 10, 13, 14]
                                          (.leaf [0, 3, 4, 5, 6, 7, 8, 10, 13] [1, 2, 9, 11, 12, 15])
                                          (.split 7 [0, 3, 4, 5, 6, 7, 10, 13, 14]
                                           (.leaf [0, 3, 4, 5, 6, 7, 10, 13] [1, 2, 8, 9, 11, 12, 15])
                                           (.split 0 [0, 3, 4, 5, 6, 10, 13, 14]
                                            (.leaf [0, 3, 4, 5, 6, 10, 13] [1, 2, 7, 8, 9, 11, 12, 15])
                                            (.split 13 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13]
                                             (.leaf [3, 4, 5, 6, 14, 15] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13])
                                             (.split 11 [0, 1, 2, 7, 8, 9, 10, 11]
                                              (.leaf [3, 4, 5, 6, 14, 15] [0, 1, 2, 7, 8, 9, 10, 11])
                                              (.split 6 [1, 2, 3, 4, 5, 6, 10, 13, 14]
                                               (.leaf [1, 2, 3, 4, 5, 6, 10] [0, 7, 8, 9, 11, 12, 14, 15])
                                               (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13]))))))))))))))
                                  (.split 11 [11, 15]
                                   (.split 15 [11, 15]
                                    (.leaf [0, 1, 2, 3, 4, 5, 6] [11, 15])
                                    (.split 15 [2, 7, 8, 9, 11, 15]
                                     (.leaf [0, 1, 3, 4, 5, 6, 10] [2, 7, 8, 9, 11, 15])
                                     (.split 1 [1, 9, 11, 15]
                                      (.leaf [0, 2, 3, 4, 5, 6, 7, 8] [1, 9, 11, 15])
                                      (.split 13 [2, 10, 11, 12, 13]
                                       (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12, 13])
                                       (.split 12 [2, 10, 11, 12]
                                        (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12])
                                        (.split 15 [2, 10, 11, 15]
                                         (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 15])
                                         (.split 9 [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14]
                                          (.leaf [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 11, 15])
                                          (.split 8 [0, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14]
                                           (.leaf [0, 3, 4, 5, 6, 7, 8, 10, 12, 13] [1, 2, 9, 11, 15])
                                           (.split 7 [0, 3, 4, 5, 6, 7, 10, 12, 13, 14]
                                            (.leaf [0, 3, 4, 5, 6, 7, 10, 12, 13] [1, 2, 8, 9, 11, 15])
                                            (.split 0 [0, 3, 4, 5, 6, 10, 12, 13, 14]
                                             (.leaf [0, 3, 4, 5, 6, 10, 12, 13] [1, 2, 7, 8, 9, 11, 15])
                                             (.split 13 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13]
                                              (.leaf [3, 4, 5, 6, 14, 15] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13])
                                              (.split 12 [0, 1, 2, 7, 8, 9, 10, 11, 12]
                                               (.leaf [3, 4, 5, 6, 14, 15] [0, 1, 2, 7, 8, 9, 10, 11, 12])
                                               (.split 6 [1, 2, 3, 4, 5, 6, 10, 12, 13, 14]
                                                (.leaf [1, 2, 3, 4, 5, 6, 10] [0, 7, 8, 9, 11, 14, 15])
                                                (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13]))))))))))))))
                                   (.split 2 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15]
                                    (.split 3 [3, 10, 11]
                                     (.leaf [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15] [3, 10, 11])
                                     (.split 3 [2, 3, 11, 12, 13, 15]
                                      (.split 15 [2, 3, 11, 12, 13, 15]
                                       (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 10, 14] [2, 3, 11, 12, 13, 15])
                                       (.split 2 [0, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14]
                                        (.leaf [0, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14] [1, 3, 10, 11, 15])
                                        (.split 9 [0, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14]
                                         (.leaf [0, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14] [1, 2, 3, 11, 15])
                                         (.split 8 [0, 4, 5, 6, 7, 8, 10, 12, 13, 14]
                                          (.leaf [0, 4, 5, 6, 7, 8, 10, 12, 13, 14] [1, 2, 3, 9, 11, 15])
                                          (.split 7 [0, 4, 5, 6, 7, 12, 13, 14]
                                           (.leaf [0, 4, 5, 6, 7, 12, 13] [1, 2, 3, 8, 9, 10, 11, 15])
                                           (.split 0 [0, 4, 5, 6, 12, 13, 14]
                                            (.leaf [0, 4, 5, 6, 12, 13] [1, 2, 3, 7, 8, 9, 10, 11, 15])
                                            (.split 6 [4, 5, 6, 12, 13, 14]
                                             (.leaf [4, 5, 6] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                                             (.split 14 [4, 5, 12, 13, 14]
                                              (.leaf [4, 5, 12, 13, 14] [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 15])
                                              (.split 14 [3, 5, 10, 11, 12, 13, 14]
                                               (.leaf [0, 1, 2, 4, 6, 15] [3, 5, 10, 11, 12, 13, 14])
                                               (.split 5 [3, 5, 10, 11, 12, 13]
                                                (.leaf [0, 1, 2, 4, 6, 15] [3, 5, 10, 11, 12, 13])
                                                (.split 9 [0, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14]
                                                 (.leaf [1, 2, 4, 6, 15] [0, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14])
                                                 (.split 13 [1, 2, 10, 11, 12, 13]
                                                  (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12, 13])
                                                  (.split 12 [1, 2, 10, 11, 12]
                                                   (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12])
                                                   (.split 11 [1, 2, 10, 11]
                                                    (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11])
                                                    (.split 15 [6, 7, 8, 9, 11, 12, 13, 15]
                                                     (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 7, 8, 9, 11, 12, 13, 15])
                                                     (.split 6 [6, 11, 12, 13]
                                                      (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 11, 12, 13])
                                                      (.split 6 [2, 6, 7, 8, 9, 11, 12, 13]
                                                       (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13])
                                                       (.split 1 [1, 6, 9, 11, 12, 13, 15]
                                                        (.leaf [0, 2, 3, 4, 5, 7, 8, 14] [1, 6, 9, 11, 12, 13, 15])
                                                        (.split 15 [2, 6, 10, 11, 12, 13, 15]
                                                         (.leaf [0, 1, 3, 4, 5, 7, 8, 9, 14] [2, 6, 10, 11, 12, 13, 15])
                                                         (.split 6 [2, 6, 10, 11, 12, 13]
                                                          (.leaf [0, 1, 3, 4, 5, 7, 8, 9, 14] [2, 6, 10, 11, 12, 13])
                                                          (.split 6 [1, 2, 6, 10, 11, 12, 13]
                                                           (.leaf [0, 4, 5, 7, 8, 9, 14, 15] [1, 2, 6, 10, 11, 12, 13])
                                                           (.split 7 [0, 3, 4, 5, 7, 10, 14]
                                                            (.leaf [0, 3, 4, 5, 7, 10, 14] [1, 2, 6, 8, 9, 11, 12, 13, 15])
                                                            (.split 0 [0, 3, 4, 5, 10, 14]
                                                             (.leaf [0, 3, 4, 5, 10, 14] [1, 2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                             (.split 0 [0, 6, 11, 12, 13]
                                                              (.leaf [1, 2, 4, 5, 7, 8, 9, 14, 15] [0, 6, 11, 12, 13])
                                                              (.split 14 [1, 2, 3, 4, 5, 10, 14]
                                                               (.leaf [1, 2, 3, 4, 5, 14] [0, 6, 7, 8, 9, 11, 12, 13, 15])
                                                               (.leaf [4, 5, 7, 8, 9, 14, 15] [0, 1, 2, 6, 10, 11, 12, 13]))))))))))))))))))))))))))
                                      (.split 3 [2, 3, 9, 11, 12, 13]
                                       (.split 8 [0, 1, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15]
                                        (.leaf [0, 1, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15] [2, 3, 9, 11])
                                        (.split 10 [0, 1, 4, 5, 6, 7, 10, 12, 13, 14, 15]
                                         (.leaf [0, 1, 4, 5, 6, 7, 10, 14] [2, 3, 8, 9, 11, 12, 13])
                                         (.split 13 [7, 8, 10, 11, 12, 13]
                                          (.leaf [0, 1, 2, 3, 4, 5, 6] [7, 8, 10, 11, 12, 13])
                                          (.split 12 [7, 8, 10, 11, 12]
                                           (.leaf [0, 1, 2, 3, 4, 5, 6] [7, 8, 10, 11, 12])
                                           (.split 11 [7, 8, 10, 11]
                                            (.leaf [0, 1, 2, 3, 4, 5, 6] [7, 8, 10, 11])
                                            (.split 1 [0, 1, 4, 5, 6, 7, 12, 13, 14, 15]
                                             (.leaf [0, 1, 4, 5, 6, 7, 14] [2, 3, 8, 9, 10, 11, 12, 13])
                                             (.split 2 [0, 2, 4, 5, 6, 7, 8, 12, 13, 14, 15]
                                              (.leaf [0, 2, 4, 5, 6, 7, 8, 12, 13, 14, 15] [1, 3, 9, 10, 11])
                                              (.leaf [1, 2, 4, 6, 9, 15] [0, 3, 5, 7, 8, 10, 11, 12, 13, 14]))))))))
                                       (.split 3 [2, 3, 7, 8, 9, 11, 12, 13]
                                        (.split 10 [0, 1, 4, 5, 6, 9, 10, 12, 13, 14, 15]
                                         (.leaf [0, 1, 4, 5, 6, 10, 14] [2, 3, 7, 8, 9, 11, 12, 13])
                                         (.split 1 [0, 1, 4, 5, 6, 9, 12, 13, 14, 15]
                                          (.leaf [0, 1, 4, 5, 6, 14] [2, 3, 7, 8, 9, 10, 11, 12, 13])
                                          (.split 0 [0, 4, 5, 6, 12, 13, 14, 15]
                                           (.leaf [0, 4, 5, 6, 12, 13, 15] [1, 2, 3, 7, 8, 9, 10, 11])
                                           (.split 15 [4, 5, 6, 12, 13, 14, 15]
                                            (.leaf [4, 5, 6, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13])
                                            (.split 6 [4, 5, 6, 12, 13, 14]
                                             (.leaf [4, 5, 6] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                                             (.split 0 [0, 2, 3, 4, 5, 9, 14]
                                              (.leaf [0, 2, 3, 4, 5, 9, 14] [1, 6, 7, 8, 10, 11, 12, 13, 15])
                                              (.split 14 [2, 3, 4, 5, 14]
                                               (.leaf [2, 3, 4, 5, 14] [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 15])
                                               (.split 14 [2, 3, 4, 5, 9, 14]
                                                (.leaf [2, 3, 4, 5, 9, 14] [0, 1, 6, 7, 8, 10, 11, 12, 13, 15])
                                                (.split 14 [4, 5, 12, 13, 14]
                                                 (.leaf [4, 5, 12, 13, 14] [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 15])
                                                 (.split 5 [2, 3, 4, 5]
                                                  (.leaf [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                                                  (.split 5 [2, 3, 4, 5, 9]
                                                   (.leaf [2, 3, 4, 5, 9] [0, 1, 6, 7, 8, 10, 11, 12, 13, 14, 15])
                                                   (.split 14 [2, 3, 5, 11, 12, 13, 14]
                                                    (.leaf [0, 1, 4, 6, 7, 8, 9, 10] [2, 3, 5, 11, 12, 13, 14])
                                                    (.split 5 [2, 3, 5, 11, 12, 13]
                                                     (.leaf [0, 1, 4, 6, 7, 8, 9, 10] [2, 3, 5, 11, 12, 13])
                                                     (.split 0 [0, 2, 3, 5, 11, 12, 13, 14]
                                                      (.leaf [1, 4, 6, 7, 8, 9, 10, 15] [0, 2, 3, 5, 11, 12, 13, 14])
                                                      (.split 1 [1, 4, 6, 7, 9, 12, 13, 15]
                                                       (.leaf [1, 4, 6, 7, 15] [0, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14])
                                                       (.split 9 [7, 8, 9, 10, 11, 12, 13]
                                                        (.split 13 [7, 8, 9, 10, 11, 12, 13]
                                                         (.leaf [0, 1, 2, 3, 4, 5, 6] [7, 8, 9, 10, 11, 12, 13])
                                                         (.split 2 [0, 1, 2, 4, 5, 6, 14, 15]
                                                          (.leaf [0, 1, 2, 4, 5, 6, 14, 15] [3, 7, 8, 9, 10, 11, 12, 13])
                                                          (.split 1 [1, 6, 9, 11, 12, 13, 15]
                                                           (.leaf [0, 2, 3, 4, 5, 7, 8, 14] [1, 6, 9, 11, 12, 13, 15])
                                                           (.split 12 [2, 10, 11, 12]
                                                            (.leaf [0, 1, 3, 4, 5, 6, 8, 9] [2, 10, 11, 12])
                                                            (.split 11 [2, 10, 11]
                                                             (.leaf [0, 1, 3, 4, 5, 6, 8, 9] [2, 10, 11])
                                                             (.split 9 [0, 3, 4, 5, 7, 8, 9, 10, 14]
                                                              (.leaf [0, 4, 5, 7, 8, 9, 10, 14] [1, 2, 6, 11, 12, 13, 15])
                                                              (.split 8 [0, 3, 4, 5, 7, 8, 10, 14]
                                                               (.leaf [0, 4, 5, 7, 8, 10, 14] [1, 2, 6, 9, 11, 12, 13, 15])
                                                               (.split 7 [0, 3, 4, 5, 7, 10, 14]
                                                                (.leaf [0, 3, 4, 5, 7, 10, 14] [1, 2, 6, 8, 9, 11, 12, 13, 15])
                                                                (.split 0 [0, 3, 4, 5, 10, 14]
                                                                 (.leaf [0, 3, 4, 5, 10, 14] [1, 2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                 (.split 10 [1, 6, 7, 9, 10, 11, 12, 13, 15]
                                                                  (.leaf [0, 2, 3, 4, 5, 8, 14] [1, 6, 7, 9, 10, 11, 12, 13, 15])
                                                                  (.split 7 [0, 2, 3, 4, 5, 7, 9, 14]
                                                                   (.leaf [0, 2, 3, 4, 5, 7, 9, 14] [1, 6, 8, 10, 11, 12, 13, 15])
                                                                   (.split 14 [3, 4, 5, 10, 14]
                                                                    (.leaf [3, 4, 5, 10, 14] [0, 1, 2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                    (.split 5 [3, 4, 5, 10]
                                                                     (.leaf [3, 4, 5, 10] [0, 1, 2, 6, 7, 8, 9, 11, 12, 13, 14, 15])
                                                                     (.split 14 [1, 3, 5, 10, 11, 14, 15]
                                                                      (.leaf [0, 2, 4, 6, 7, 8, 9, 12, 13] [1, 3, 5, 10, 11, 14, 15])
                                                                      (.split 5 [1, 3, 5, 10, 11, 15]
                                                                       (.leaf [0, 2, 4, 6, 7, 8, 9, 12, 13] [1, 3, 5, 10, 11, 15])
                                                                       (.split 2 [1, 2, 4, 6, 7, 10, 15]
                                                                        (.leaf [1, 2, 4, 6, 7, 15] [0, 3, 5, 8, 9, 10, 11, 12, 13, 14])
                                                                        (.split 3 [1, 3, 7, 10, 11, 15]
                                                                         (.leaf [0, 2, 4, 5, 6, 8, 9, 12, 13] [1, 3, 7, 10, 11, 15])
                                                                         (.split 7 [0, 4, 5, 6, 7, 12, 13, 14, 15]
                                                                          (.leaf [0, 4, 5, 6, 7, 12, 13, 15] [1, 2, 3, 8, 9, 10, 11])
                                                                          (.leaf [1, 2, 4, 6, 8, 9, 12, 13, 15] [0, 3, 5, 7, 10, 11, 14])))))))))))))))))))
                                                        (.split 13 [1, 2, 10, 11, 12, 13]
                                                         (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12, 13])
                                                         (.split 12 [1, 2, 10, 11, 12]
                                                          (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12])
                                                          (.split 11 [1, 2, 10, 11]
                                                           (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11])
                                                           (.split 15 [4, 5, 6, 9, 12, 13, 14, 15]
                                                            (.leaf [4, 5, 6, 9, 15] [0, 1, 2, 3, 7, 8, 10, 11, 12, 13, 14])
                                                            (.split 15 [6, 7, 8, 9, 10, 11, 12, 13, 15]
                                                             (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 7, 8, 9, 10, 11, 12, 13, 15])
                                                             (.split 6 [6, 11, 12, 13]
                                                              (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 11, 12, 13])
                                                              (.split 15 [2, 6, 7, 8, 9, 11, 12, 13, 15]
                                                               (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                               (.split 2 [0, 1, 2, 4, 5, 10, 12, 13, 14]
                                                                (.leaf [0, 1, 2, 4, 5, 12, 13, 14] [3, 6, 7, 8, 9, 10, 11, 15])
                                                                (.split 6 [2, 6, 7, 8, 9, 11, 12, 13]
                                                                 (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13])
                                                                 (.split 1 [1, 6, 9, 11, 12, 13, 15]
                                                                  (.leaf [0, 2, 3, 4, 5, 7, 8, 14] [1, 6, 9, 11, 12, 13, 15])
                                                                  (.split 6 [2, 6, 10, 11, 12, 13]
                                                                   (.leaf [0, 1, 3, 4, 5, 8, 9, 14] [2, 6, 10, 11, 12, 13])
                                                                   (.split 8 [0, 3, 4, 5, 7, 8, 10, 14]
                                                                    (.leaf [0, 4, 5, 7, 8, 10, 14] [1, 2, 6, 9, 11, 12, 13, 15])
                                                                    (.split 7 [0, 3, 4, 5, 7, 10, 14]
                                                                     (.leaf [0, 3, 4, 5, 7, 10, 14] [1, 2, 6, 8, 9, 11, 12, 13, 15])
                                                                     (.split 0 [0, 3, 4, 5, 10, 14]
                                                                      (.leaf [0, 3, 4, 5, 10, 14] [1, 2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                      (.split 3 [1, 2, 3, 7, 10, 11, 12, 13]
                                                                       (.leaf [0, 4, 5, 6, 8, 9, 15] [1, 2, 3, 7, 10, 11, 12, 13])
                                                                       (.split 10 [0, 1, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15]
                                                                        (.leaf [0, 1, 4, 5, 6, 7, 10] [2, 3, 8, 9, 11, 12, 13, 15])
                                                                        (.split 7 [0, 4, 5, 6, 7, 9, 12, 13, 14, 15]
                                                                         (.leaf [0, 4, 5, 6, 7, 9, 12, 13, 15] [1, 2, 3, 8, 10, 11])
                                                                         (.leaf [1, 4, 6, 8, 9, 10, 15] [0, 2, 3, 5, 7, 11, 12, 13, 14]))))))))))))))))))))))))))))))))))
                                        (.split 1 [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 15]
                                         (.split 13 [2, 10, 11, 12, 13]
                                          (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12, 13])
                                          (.split 12 [2, 10, 11, 12]
                                           (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12])
                                           (.split 11 [2, 10, 11]
                                            (.leaf [0, 1, 3, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11])
                                            (.split 9 [0, 3, 4, 5, 7, 8, 9, 10, 14]
                                             (.leaf [0, 4, 5, 7, 8, 9, 10, 14] [1, 2, 6, 11, 12, 13, 15])
                                             (.split 8 [0, 3, 4, 5, 7, 8, 10, 14]
                                              (.leaf [0, 4, 5, 7, 8, 10, 14] [1, 2, 6, 9, 11, 12, 13, 15])
                                              (.split 7 [0, 3, 4, 5, 7, 10, 14]
                                               (.leaf [0, 3, 4, 5, 7, 10, 14] [1, 2, 6, 8, 9, 11, 12, 13, 15])
                                               (.split 0 [0, 3, 4, 5, 10, 14]
                                                (.leaf [0, 3, 4, 5, 10, 14] [1, 2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                (.split 14 [3, 4, 5, 10, 14]
                                                 (.leaf [3, 4, 5, 10, 14] [0, 1, 2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                 (.split 5 [3, 4, 5, 10]
                                                  (.leaf [3, 4, 5, 10] [0, 1, 2, 6, 7, 8, 9, 11, 12, 13, 14, 15])
                                                  (.split 4 [3, 4, 10]
                                                   (.leaf [3, 4, 10] [0, 1, 2, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15])
                                                   (.split 2 [0, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15]
                                                    (.split 3 [1, 3, 10, 11]
                                                     (.leaf [0, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15] [1, 3, 10, 11])
                                                     (.split 9 [0, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15]
                                                      (.split 13 [1, 2, 10, 11, 12, 13]
                                                       (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12, 13])
                                                       (.split 12 [1, 2, 10, 11, 12]
                                                        (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12])
                                                        (.split 11 [1, 2, 10, 11]
                                                         (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11])
                                                         (.split 15 [6, 7, 8, 9, 11, 12, 13, 15]
                                                          (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 7, 8, 9, 11, 12, 13, 15])
                                                          (.split 6 [6, 11, 12, 13]
                                                           (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 11, 12, 13])
                                                           (.split 15 [2, 6, 7, 8, 9, 11, 12, 13, 15]
                                                            (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                            (.split 6 [2, 6, 7, 8, 9, 11, 12, 13]
                                                             (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13])
                                                             (.split 15 [2, 6, 10, 11, 12, 13, 15]
                                                              (.leaf [0, 1, 3, 4, 5, 7, 8, 9, 14] [2, 6, 10, 11, 12, 13, 15])
                                                              (.split 6 [2, 6, 10, 11, 12, 13]
                                                               (.leaf [0, 1, 3, 4, 5, 7, 8, 9, 14] [2, 6, 10, 11, 12, 13])
                                                               (.split 14 [1, 2, 3, 4, 5, 10, 14]
                                                                (.leaf [1, 2, 3, 4, 5, 14] [0, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                (.split 14 [1, 3, 4, 5, 7, 10, 14]
                                                                 (.leaf [1, 3, 4, 5, 7, 10, 14] [0, 2, 6, 8, 9, 11, 12, 13, 15])
                                                                 (.split 14 [1, 3, 4, 5, 9, 10, 14, 15]
                                                                  (.leaf [1, 3, 4, 5, 9, 10, 14, 15] [0, 2, 6, 7, 8, 11, 12, 13])
                                                                  (.split 5 [1, 2, 3, 4, 5, 10]
                                                                   (.leaf [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 11, 12, 13, 14, 15])
                                                                   (.split 5 [1, 3, 4, 5, 7, 10]
                                                                    (.leaf [1, 3, 4, 5, 7, 10] [0, 2, 6, 8, 9, 11, 12, 13, 14, 15])
                                                                    (.split 5 [1, 3, 4, 5, 9, 10, 15]
                                                                     (.leaf [1, 3, 4, 5, 9, 10, 15] [0, 2, 6, 7, 8, 11, 12, 13, 14])
                                                                     (.split 10 [0, 1, 4, 6, 7, 9, 10, 15]
                                                                      (.leaf [0, 1, 4, 6, 7, 10] [2, 3, 5, 8, 9, 11, 12, 13, 14, 15])
                                                                      (.split 1 [0, 1, 4, 6, 7, 9, 15]
                                                                       (.leaf [0, 1, 4, 6, 7] [2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15])
                                                                       (.split 14 [1, 2, 3, 5, 10, 11, 12, 13, 14]
                                                                        (.leaf [0, 4, 6, 7, 8, 9, 15] [1, 2, 3, 5, 10, 11, 12, 13, 14])
                                                                        (.split 7 [0, 6, 7, 9, 11, 12, 13, 15]
                                                                         (.leaf [2, 3, 4, 5, 8, 14] [0, 6, 7, 9, 11, 12, 13, 15])
                                                                         (.leaf [1, 4, 5, 8, 9, 10, 14] [0, 2, 6, 7, 11, 12, 13, 15]))))))))))))))))))))
                                                      (.split 2 [1, 2, 4, 6, 10, 15]
                                                       (.leaf [1, 2, 4, 6, 15] [0, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14])
                                                       (.split 3 [1, 3, 6, 10, 11, 15]
                                                        (.leaf [0, 2, 4, 5, 7, 8, 9, 12, 13, 14] [1, 3, 6, 10, 11, 15])
                                                        (.split 2 [1, 2, 4, 5, 6, 10, 15]
                                                         (.leaf [1, 2, 4, 5, 6, 15] [0, 3, 7, 8, 9, 10, 11, 12, 13, 14])
                                                         (.split 10 [1, 4, 5, 6, 9, 10, 12, 13, 15]
                                                          (.leaf [1, 4, 5, 6, 10, 15] [0, 2, 3, 7, 8, 9, 11, 12, 13, 14])
                                                          (.split 1 [1, 4, 5, 6, 9, 12, 13, 15]
                                                           (.leaf [1, 4, 5, 6, 15] [0, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14])
                                                           (.split 15 [4, 5, 6, 12, 13, 15]
                                                            (.leaf [4, 5, 6, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14])
                                                            (.split 6 [4, 5, 6, 12, 13]
                                                             (.leaf [4, 5, 6] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                                                             (.split 5 [2, 3, 4, 5]
                                                              (.leaf [2, 3, 4, 5] [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                                                              (.split 5 [2, 3, 4, 5, 9]
                                                               (.leaf [2, 3, 4, 5, 9] [0, 1, 6, 7, 8, 10, 11, 12, 13, 14, 15])
                                                               (.split 5 [3, 5, 10, 11]
                                                                (.leaf [0, 1, 2, 4, 6, 7, 8, 9, 12, 13, 14] [3, 5, 10, 11])
                                                                (.split 5 [1, 3, 5, 10, 11, 15]
                                                                 (.leaf [0, 2, 4, 6, 7, 8, 9, 12, 13, 14] [1, 3, 5, 10, 11, 15])
                                                                 (.split 10 [1, 6, 9, 10, 11, 12, 13, 14, 15]
                                                                  (.leaf [0, 2, 3, 4, 5, 7, 8] [1, 6, 9, 10, 11, 12, 13, 14, 15])
                                                                  (.split 14 [2, 3, 4, 5, 14]
                                                                   (.leaf [2, 3, 4, 5, 14] [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 15])
                                                                   (.split 14 [2, 3, 4, 5, 9, 14]
                                                                    (.leaf [2, 3, 4, 5, 9, 14] [0, 1, 6, 7, 8, 10, 11, 12, 13, 15])
                                                                    (.split 1 [1, 6, 9, 11, 12, 13, 14, 15]
                                                                     (.leaf [0, 2, 3, 4, 5, 7, 8] [1, 6, 9, 11, 12, 13, 14, 15])
                                                                     (.split 14 [2, 3, 5, 11, 12, 13, 14]
                                                                      (.leaf [0, 1, 4, 6, 7, 8, 9, 10] [2, 3, 5, 11, 12, 13, 14])
                                                                      (.split 0 [0, 4, 6, 12, 13]
                                                                       (.leaf [0, 4, 6, 12, 13] [1, 2, 3, 5, 7, 8, 9, 10, 11, 14, 15])
                                                                       (.split 2 [1, 2, 4, 6, 10, 14, 15]
                                                                        (.leaf [1, 2, 4, 6, 14, 15] [0, 3, 5, 7, 8, 9, 10, 11, 12, 13])
                                                                        (.split 3 [1, 3, 6, 10, 11, 14, 15]
                                                                         (.leaf [0, 2, 4, 5, 7, 8, 9, 12, 13] [1, 3, 6, 10, 11, 14, 15])
                                                                         (.split 15 [4, 5, 6, 12, 13, 14, 15]
                                                                          (.leaf [4, 5, 6, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13])
                                                                          (.split 14 [1, 3, 5, 10, 11, 14, 15]
                                                                           (.leaf [0, 2, 4, 6, 7, 8, 9, 12, 13] [1, 3, 5, 10, 11, 14, 15])
                                                                           (.split 10 [0, 1, 6, 9, 10, 11, 12, 13, 15]
                                                                            (.leaf [2, 3, 4, 5, 7, 8, 14] [0, 1, 6, 9, 10, 11, 12, 13, 15])
                                                                            (.split 0 [0, 2, 3, 11, 12, 13, 14]
                                                                             (.leaf [1, 4, 5, 6, 7, 8, 9, 10, 15] [0, 2, 3, 11, 12, 13, 14])
                                                                             (.split 0 [0, 2, 3, 4, 5, 9, 14]
                                                                              (.leaf [0, 2, 3, 4, 5, 9, 14] [1, 6, 7, 8, 10, 11, 12, 13, 15])
                                                                              (.split 1 [0, 1, 6, 9, 11, 12, 13, 15]
                                                                               (.leaf [2, 3, 4, 5, 7, 8, 14] [0, 1, 6, 9, 11, 12, 13, 15])
                                                                               (.split 2 [2, 4, 5, 7, 8, 9, 12, 13, 14]
                                                                                (.leaf [2, 4, 5, 7, 8, 9, 12, 13, 14] [0, 1, 3, 6, 10, 11, 15])
                                                                                (.leaf [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10, 11, 12, 13, 14])))))))))))))))))))))))))))))
                                                    (.split 14 [3, 5, 10, 11, 12, 13, 14]
                                                     (.leaf [0, 1, 2, 4, 6] [3, 5, 10, 11, 12, 13, 14])
                                                     (.split 5 [3, 5, 10, 11, 12, 13]
                                                      (.leaf [0, 1, 2, 4, 6] [3, 5, 10, 11, 12, 13])
                                                      (.split 0 [0, 4, 6, 12, 13]
                                                       (.leaf [0, 4, 6, 12, 13] [1, 2, 3, 5, 7, 8, 9, 10, 11, 14, 15])
                                                       (.split 9 [0, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14]
                                                        (.leaf [1, 2, 4, 6, 15] [0, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14])
                                                        (.split 3 [1, 2, 3, 10, 11, 12, 13]
                                                         (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 3, 10, 11, 12, 13])
                                                         (.split 13 [1, 2, 10, 11, 12, 13]
                                                          (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12, 13])
                                                          (.split 12 [1, 2, 10, 11, 12]
                                                           (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12])
                                                           (.split 11 [1, 2, 10, 11]
                                                            (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11])
                                                            (.split 15 [6, 7, 8, 9, 11, 12, 13, 15]
                                                             (.leaf [0, 1, 2, 4, 5, 14] [6, 7, 8, 9, 11, 12, 13, 15])
                                                             (.split 6 [6, 11, 12, 13]
                                                              (.leaf [0, 1, 2, 4, 5, 14] [6, 11, 12, 13])
                                                              (.split 15 [2, 6, 7, 8, 9, 11, 12, 13, 15]
                                                               (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                               (.split 6 [2, 6, 7, 8, 9, 11, 12, 13]
                                                                (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13])
                                                                (.split 15 [2, 6, 10, 11, 12, 13, 15]
                                                                 (.leaf [0, 1, 3, 4, 5, 7, 8, 9, 14] [2, 6, 10, 11, 12, 13, 15])
                                                                 (.split 6 [2, 6, 10, 11, 12, 13]
                                                                  (.leaf [0, 1, 3, 4, 5, 7, 8, 9, 14] [2, 6, 10, 11, 12, 13])
                                                                  (.split 0 [0, 6, 11, 12, 13]
                                                                   (.leaf [1, 2, 4, 5, 7, 8, 9, 14, 15] [0, 6, 11, 12, 13])
                                                                   (.split 14 [1, 2, 3, 4, 5, 10, 14]
                                                                    (.leaf [1, 2, 4, 5, 14] [0, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                    (.split 0 [0, 2, 6, 11, 12, 13]
                                                                     (.leaf [1, 3, 4, 5, 7, 8, 9, 10, 14, 15] [0, 2, 6, 11, 12, 13])
                                                                     (.split 10 [0, 1, 6, 10, 11, 12, 13]
                                                                      (.leaf [2, 3, 4, 5, 7, 8, 9, 14, 15] [0, 1, 6, 10, 11, 12, 13])
                                                                      (.split 1 [0, 1, 6, 11, 12, 13]
                                                                       (.leaf [2, 3, 4, 5, 7, 8, 9, 14, 15] [0, 1, 6, 11, 12, 13])
                                                                       (.split 9 [3, 4, 5, 7, 8, 9, 10, 14, 15]
                                                                        (.leaf [3, 4, 5, 7, 8, 9, 14, 15] [0, 1, 2, 6, 10, 11, 12, 13])
                                                                        (.split 14 [1, 2, 3, 4, 5, 7, 10, 14]
                                                                         (.leaf [1, 2, 4, 5, 7, 14] [0, 6, 8, 9, 11, 12, 13, 15])
                                                                         (.split 7 [0, 6, 7, 11, 12, 13]
                                                                          (.leaf [1, 2, 4, 5, 8, 9, 14, 15] [0, 6, 7, 11, 12, 13])
                                                                          (.split 7 [0, 2, 6, 7, 11, 12, 13]
                                                                           (.leaf [1, 3, 4, 5, 8, 9, 10, 14, 15] [0, 2, 6, 7, 11, 12, 13])
                                                                           (.split 10 [0, 1, 6, 7, 10, 11, 12, 13]
                                                                            (.leaf [2, 3, 4, 5, 8, 9, 14, 15] [0, 1, 6, 7, 10, 11, 12, 13])
                                                                            (.split 1 [0, 1, 6, 7, 11, 12, 13]
                                                                             (.leaf [2, 3, 4, 5, 8, 9, 14, 15] [0, 1, 6, 7, 11, 12, 13])
                                                                             (.split 14 [1, 2, 3, 4, 5, 8, 10, 14]
                                                                              (.leaf [2, 3, 4, 5, 8, 14] [0, 6, 7, 9, 11, 12, 13, 15])
                                                                              (.leaf [1, 3, 4, 5, 9, 10, 14, 15] [0, 2, 6, 7, 8, 11, 12, 13]))))))))))))))))))))))))))))))))))))))
                                         (.split 13 [1, 9, 11, 12, 13, 15]
                                          (.leaf [0, 2, 3, 4, 5, 6, 7, 8] [1, 9, 11, 12, 13, 15])
                                          (.split 12 [1, 9, 11, 12, 15]
                                           (.leaf [0, 2, 3, 4, 5, 6, 7, 8] [1, 9, 11, 12, 15])
                                           (.split 11 [1, 9, 11, 15]
                                            (.leaf [0, 2, 3, 4, 5, 6, 7, 8] [1, 9, 11, 15])
                                            (.split 13 [1, 6, 9, 11, 12, 13, 15]
                                             (.leaf [0, 2, 3, 4, 5, 7, 8, 14] [1, 6, 9, 11, 12, 13, 15])
                                             (.split 9 [0, 3, 4, 5, 6, 7, 8, 9, 14, 15]
                                              (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 10, 11, 12, 13])
                                              (.leaf [1, 2, 3, 4, 6, 15] [0, 5, 7, 8, 9, 10, 11, 12, 13, 14])))))))))))
                                    (.split 14 [3, 5, 11, 12, 13, 14]
                                     (.leaf [0, 1, 2, 4, 6, 10] [3, 5, 11, 12, 13, 14])
                                     (.split 5 [3, 5, 11, 12, 13]
                                      (.leaf [0, 1, 2, 4, 6, 10] [3, 5, 11, 12, 13])
                                      (.split 0 [0, 4, 6, 12, 13]
                                       (.leaf [0, 4, 6, 12, 13] [1, 2, 3, 5, 7, 8, 9, 10, 11, 14, 15])
                                       (.split 9 [0, 3, 5, 7, 8, 9, 11, 12, 13, 14]
                                        (.leaf [1, 2, 4, 6, 10, 15] [0, 3, 5, 7, 8, 9, 11, 12, 13, 14])
                                        (.split 13 [1, 2, 11, 12, 13]
                                         (.leaf [0, 3, 4, 5, 6, 7, 8, 9, 10, 15] [1, 2, 11, 12, 13])
                                         (.split 12 [1, 2, 11, 12]
                                          (.leaf [0, 3, 4, 5, 6, 7, 8, 9, 10, 15] [1, 2, 11, 12])
                                          (.split 11 [1, 2, 11]
                                           (.leaf [0, 3, 4, 5, 6, 7, 8, 9, 10, 15] [1, 2, 11])
                                           (.split 3 [1, 2, 3, 11, 12, 13]
                                            (.leaf [0, 4, 5, 6, 7, 8, 9, 10, 14, 15] [1, 2, 3, 11, 12, 13])
                                            (.split 8 [0, 3, 5, 7, 8, 11, 12, 13, 14]
                                             (.leaf [1, 2, 4, 6, 10, 15] [0, 3, 5, 7, 8, 11, 12, 13, 14])
                                             (.split 3 [2, 3, 9, 11, 12, 13]
                                              (.leaf [0, 1, 4, 5, 6, 7, 8, 10, 14, 15] [2, 3, 9, 11, 12, 13])
                                              (.split 7 [0, 3, 5, 7, 11, 12, 13, 14]
                                               (.leaf [1, 2, 4, 6, 10, 15] [0, 3, 5, 7, 11, 12, 13, 14])
                                               (.split 0 [0, 3, 5, 11, 12, 13, 14]
                                                (.leaf [1, 2, 4, 6, 10, 15] [0, 3, 5, 11, 12, 13, 14])
                                                (.split 15 [2, 4, 6, 10, 12, 13, 15]
                                                 (.leaf [2, 4, 6, 10, 15] [0, 1, 3, 5, 7, 8, 9, 11, 12, 13, 14])
                                                 (.split 6 [2, 4, 6, 10, 12, 13]
                                                  (.leaf [2, 4, 6, 10] [0, 1, 3, 5, 7, 8, 9, 11, 12, 13, 14, 15])
                                                  (.split 4 [1, 2, 3, 4]
                                                   (.leaf [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                                                   (.split 4 [2, 4, 10, 12, 13]
                                                    (.leaf [2, 4, 10] [0, 1, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15])
                                                    (.split 3 [3, 11, 12, 13, 15]
                                                     (.split 15 [3, 11, 12, 13, 15]
                                                      (.leaf [0, 1, 2, 4, 5, 6, 10] [3, 11, 12, 13, 15])
                                                      (.split 1 [1, 3, 9, 11, 12, 13, 15]
                                                       (.leaf [0, 2, 4, 5, 6, 7, 8, 10] [1, 3, 9, 11, 12, 13, 15])
                                                       (.split 13 [2, 10, 11, 12, 13]
                                                        (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12, 13])
                                                        (.split 12 [2, 10, 11, 12]
                                                         (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12])
                                                         (.split 11 [2, 10, 11]
                                                          (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11])
                                                          (.split 9 [0, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14]
                                                           (.leaf [0, 4, 5, 6, 7, 8, 9, 10, 14] [1, 2, 3, 11, 12, 13, 15])
                                                           (.split 15 [3, 7, 8, 9, 11, 12, 13, 15]
                                                            (.leaf [0, 1, 2, 4, 5, 6, 10] [3, 7, 8, 9, 11, 12, 13, 15])
                                                            (.split 8 [0, 4, 5, 6, 7, 8, 10, 12, 13, 14]
                                                             (.leaf [0, 4, 5, 6, 7, 8, 10, 14] [1, 2, 3, 9, 11, 12, 13, 15])
                                                             (.split 7 [0, 4, 5, 6, 7, 12, 13, 14]
                                                              (.leaf [0, 4, 5, 6, 7] [1, 2, 3, 8, 9, 10, 11, 12, 13, 15])
                                                              (.split 6 [1, 2, 4, 5, 6, 10, 12, 13, 14]
                                                               (.leaf [1, 2, 4, 5, 6, 10] [0, 3, 7, 8, 9, 11, 12, 13, 14, 15])
                                                               (.split 6 [6, 11, 12, 13]
                                                                (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 11, 12, 13])
                                                                (.split 6 [2, 6, 7, 8, 9, 11, 12, 13]
                                                                 (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13])
                                                                 (.split 7 [0, 3, 4, 5, 7, 10, 14]
                                                                  (.leaf [0, 3, 4, 5, 7, 10, 14] [1, 2, 6, 8, 9, 11, 12, 13, 15])
                                                                  (.split 0 [0, 3, 4, 5, 10, 14]
                                                                   (.leaf [0, 3, 4, 5, 10, 14] [1, 2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                   (.split 14 [1, 2, 3, 4, 5, 10, 14]
                                                                    (.leaf [1, 2, 4, 5, 10, 14] [0, 3, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                    (.leaf [4, 5, 7, 8, 9, 14, 15] [0, 1, 2, 6, 10, 11, 12, 13]))))))))))))))))
                                                     (.split 3 [2, 3, 7, 8, 9, 11, 12, 13]
                                                      (.split 10 [0, 1, 4, 5, 6, 9, 10, 12, 13, 14, 15]
                                                       (.leaf [0, 1, 4, 5, 6, 10, 14] [2, 3, 7, 8, 9, 11, 12, 13])
                                                       (.split 1 [0, 1, 4, 5, 6, 9, 12, 13, 14, 15]
                                                        (.leaf [0, 1, 4, 5, 6, 14] [2, 3, 7, 8, 9, 10, 11, 12, 13])
                                                        (.split 0 [0, 2, 4, 5, 6, 10, 12, 13, 14, 15]
                                                         (.leaf [0, 2, 4, 5, 6, 10, 15] [1, 3, 7, 8, 9, 11, 12, 13])
                                                         (.split 15 [4, 5, 6, 12, 13, 14, 15]
                                                          (.leaf [4, 5, 6, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13])
                                                          (.split 9 [3, 7, 8, 9, 11, 12, 13, 15]
                                                           (.leaf [0, 1, 2, 4, 5, 6, 10] [3, 7, 8, 9, 11, 12, 13, 15])
                                                           (.split 6 [4, 5, 6, 12, 13, 14]
                                                            (.leaf [4, 5, 6] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                                                            (.split 15 [6, 7, 8, 9, 10, 11, 12, 13, 15]
                                                             (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 7, 8, 9, 10, 11, 12, 13, 15])
                                                             (.split 8 [3, 7, 8, 11, 12, 13, 15]
                                                              (.leaf [0, 1, 2, 4, 5, 6, 10] [3, 7, 8, 11, 12, 13, 15])
                                                              (.split 13 [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14]
                                                               (.leaf [3, 4, 5, 6, 15] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14])
                                                               (.split 12 [0, 1, 2, 7, 8, 9, 10, 11, 12, 14]
                                                                (.leaf [3, 4, 5, 6, 15] [0, 1, 2, 7, 8, 9, 10, 11, 12, 14])
                                                                (.split 11 [0, 1, 2, 7, 8, 9, 10, 11, 14]
                                                                 (.leaf [3, 4, 5, 6, 15] [0, 1, 2, 7, 8, 9, 10, 11, 14])
                                                                 (.split 6 [6, 7, 8, 9, 10, 11, 12, 13]
                                                                  (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 7, 8, 9, 10, 11, 12, 13])
                                                                  (.split 9 [3, 6, 7, 8, 9, 11, 12, 13, 15]
                                                                   (.leaf [0, 1, 2, 4, 5, 10, 14] [3, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                   (.leaf [0, 4, 5, 7, 8, 9, 10, 14] [1, 2, 6, 11, 12, 13, 15]))))))))))))))
                                                      (.split 1 [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15]
                                                       (.split 3 [2, 3, 10, 11, 12, 13]
                                                        (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 14] [2, 3, 10, 11, 12, 13])
                                                        (.split 13 [2, 10, 11, 12, 13]
                                                         (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12, 13])
                                                         (.split 12 [2, 10, 11, 12]
                                                          (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11, 12])
                                                          (.split 11 [2, 10, 11]
                                                           (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 14] [2, 10, 11])
                                                           (.split 15 [6, 11, 12, 13, 15]
                                                            (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 11, 12, 13, 15])
                                                            (.split 6 [6, 11, 12, 13]
                                                             (.leaf [0, 1, 2, 3, 4, 5, 14] [6, 11, 12, 13])
                                                             (.split 15 [2, 6, 7, 8, 9, 11, 12, 13, 15]
                                                              (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                              (.split 6 [2, 6, 7, 8, 9, 11, 12, 13]
                                                               (.leaf [0, 1, 3, 4, 5, 10, 14] [2, 6, 7, 8, 9, 11, 12, 13])
                                                               (.split 9 [0, 3, 4, 5, 7, 8, 9, 10, 14]
                                                                (.leaf [0, 4, 5, 7, 8, 9, 10, 14] [1, 2, 6, 11, 12, 13, 15])
                                                                (.split 8 [0, 3, 4, 5, 7, 8, 10, 14]
                                                                 (.leaf [0, 4, 5, 7, 8, 10, 14] [1, 2, 6, 9, 11, 12, 13, 15])
                                                                 (.split 7 [0, 3, 4, 5, 7, 10, 14]
                                                                  (.leaf [0, 3, 4, 5, 7, 10, 14] [1, 2, 6, 8, 9, 11, 12, 13, 15])
                                                                  (.split 0 [0, 3, 4, 5, 10, 14]
                                                                   (.leaf [0, 3, 4, 5, 10, 14] [1, 2, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                   (.split 14 [1, 2, 3, 4, 5, 10, 14]
                                                                    (.leaf [1, 2, 4, 5, 10, 14] [0, 6, 7, 8, 9, 11, 12, 13, 15])
                                                                    (.split 0 [0, 2, 6, 11, 12, 13]
                                                                     (.leaf [1, 3, 4, 5, 7, 8, 9, 10, 14, 15] [0, 2, 6, 11, 12, 13])
                                                                     (.split 10 [0, 1, 6, 10, 11, 12, 13]
                                                                      (.leaf [2, 3, 4, 5, 7, 8, 9, 14, 15] [0, 1, 6, 10, 11, 12, 13])
                                                                      (.split 1 [0, 1, 6, 11, 12, 13]
                                                                       (.leaf [2, 3, 4, 5, 7, 8, 9, 14, 15] [0, 1, 6, 11, 12, 13])
                                                                       (.split 9 [3, 4, 5, 7, 8, 9, 10, 14, 15]
                                                                        (.leaf [3, 4, 5, 7, 8, 9, 14, 15] [0, 1, 2, 6, 10, 11, 12, 13])
                                                                        (.split 14 [1, 2, 3, 4, 5, 7, 10, 14]
                                                                         (.leaf [1, 2, 3, 4, 5, 7, 14] [0, 6, 8, 9, 11, 12, 13, 15])
                                                                         (.split 7 [0, 6, 7, 11, 12, 13]
                                                                          (.leaf [1, 2, 3, 4, 5, 8, 9, 14, 15] [0, 6, 7, 11, 12, 13])
                                                                          (.split 7 [0, 2, 6, 7, 11, 12, 13]
                                                                           (.leaf [1, 3, 4, 5, 8, 9, 10, 14, 15] [0, 2, 6, 7, 11, 12, 13])
                                                                           (.split 10 [0, 1, 6, 7, 10, 11, 12, 13]
                                                                            (.leaf [2, 3, 4, 5, 8, 9, 14, 15] [0, 1, 6, 7, 10, 11, 12, 13])
                                                                            (.split 1 [0, 1, 6, 7, 11, 12, 13]
                                                                             (.leaf [2, 3, 4, 5, 8, 9, 14, 15] [0, 1, 6, 7, 11, 12, 13])
                                                                             (.split 14 [1, 2, 3, 4, 5, 8, 10, 14]
                                                                              (.leaf [2, 3, 4, 5, 8, 14] [0, 6, 7, 9, 11, 12, 13, 15])
                                                                              (.leaf [1, 3, 4, 5, 9, 10, 14, 15] [0, 2, 6, 7, 8, 11, 12, 13]))))))))))))))))))))))))
                                                       (.split 3 [1, 3, 6, 9, 11, 12, 13, 15]
                                                        (.leaf [0, 2, 4, 5, 7, 8, 10, 14] [1, 3, 6, 9, 11, 12, 13, 15])
                                                        (.split 15 [4, 5, 6, 12, 13, 15]
                                                         (.leaf [4, 5, 6, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14])
                                                         (.split 6 [4, 5, 6, 12, 13]
                                                          (.leaf [4, 5, 6] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15])
                                                          (.split 14 [1, 3, 5, 9, 11, 12, 13, 14, 15]
                                                           (.leaf [0, 2, 4, 6, 7, 8, 10] [1, 3, 5, 9, 11, 12, 13, 14, 15])
                                                           (.split 3 [0, 1, 3, 6, 9, 11, 12, 13, 15]
                                                            (.leaf [2, 4, 5, 7, 8, 10, 14] [0, 1, 3, 6, 9, 11, 12, 13, 15])
                                                            (.split 0 [0, 4, 5, 6, 12, 13, 15]
                                                             (.leaf [0, 4, 5, 6, 15] [1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14])
                                                             (.split 5 [1, 3, 5, 9, 11, 12, 13, 15]
                                                              (.leaf [0, 2, 4, 6, 7, 8, 10] [1, 3, 5, 9, 11, 12, 13, 15])
                                                              (.split 3 [1, 3, 6, 9, 11, 12, 13, 14, 15]
                                                               (.leaf [0, 2, 4, 5, 7, 8, 10] [1, 3, 6, 9, 11, 12, 13, 14, 15])
                                                               (.split 9 [0, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15]
                                                                (.leaf [0, 4, 5, 6, 7, 8, 9, 15] [1, 2, 3, 10, 11, 12, 13])
                                                                (.split 8 [0, 4, 5, 6, 7, 8, 12, 13, 14, 15]
                                                                 (.leaf [0, 4, 5, 6, 7, 8, 15] [1, 2, 3, 9, 10, 11, 12, 13])
                                                                 (.split 7 [0, 4, 5, 6, 7, 12, 13, 14, 15]
                                                                  (.leaf [0, 4, 5, 6, 7, 15] [1, 2, 3, 8, 9, 10, 11, 12, 13])
                                                                  (.split 15 [4, 5, 6, 12, 13, 14, 15]
                                                                   (.leaf [4, 5, 6, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13])
                                                                   (.split 13 [1, 2, 6, 11, 12, 13, 15]
                                                                    (.leaf [0, 4, 5, 7, 8, 9, 10, 14] [1, 2, 6, 11, 12, 13, 15])
                                                                    (.leaf [1, 2, 3, 4, 6, 15] [0, 5, 7, 8, 9, 10, 11, 12, 13, 14])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem tree_ok : check D0 tree = true := by decide +kernel

theorem main (M : List (List ℕ))
    (hN : ∀ v, v < 16 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 16 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 16 → ∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) : Sep M :=
  sound M hN tree D0 tree_ok (inv0 M hN hcard hrange)

end PEqualNP.Outside.L_lib_30040

open PEqualNP.Outside.L_lib_30040 in
theorem PEqualNP.Outside.L_lib_30040 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen hM
  exact main M (fun v hv w hw => (hM v hv).1 w hw) (fun v hv => (hM v hv).2.2) (fun v hv => (hM v hv).2.1)
