import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29411

def NN : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [7, 18], [19, 20], [9, 10], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 20], [8, 9], [0, 10]]

def D0 : List (List ℕ) := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [1, 2, 12], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21], [3, 4, 15], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21], [8, 9, 20], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]]

def gok (D : List (List ℕ)) (X : List ℕ) (v : ℕ) : Bool :=
  (NN.getD v []).any (fun w => X.contains w) || (D.getD v []).all (fun w => X.contains w)

def leafOK (D : List (List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 0 && B.contains 20 && A.all (fun v => !B.contains v) &&
  A.all (gok D A) && B.all (gok D B) && A.all (fun v => decide (v < 22)) &&
  B.all (fun v => decide (v < 22))

inductive T where
  | leaf (A B : List ℕ)
  | empty (v : ℕ)
  | split (v : ℕ) (X : List ℕ) (l r : T)

def check : List (List ℕ) → T → Bool
  | D, .leaf A B => leafOK D A B
  | D, .empty v => decide (v < 22) && (D.getD v []).isEmpty
  | D, .split v X l r =>
      check (D.set v ((D.getD v []).filter (fun w => X.contains w))) l &&
      check (D.set v ((D.getD v []).filter (fun w => !X.contains w))) r

def Sep (M : List (List ℕ)) : Prop := ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Inv (M D : List (List ℕ)) : Prop := ∀ v, v < 22 → ∃ w ∈ D.getD v [], w ∈ M.getD v []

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
    (hN : ∀ v, v < 22 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) (hI : Inv M D) (X : List ℕ)
    (h1 : X.all (gok D X) = true) (h2 : X.all (fun v => decide (v < 22)) = true) :
    ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  rw [List.all_eq_true] at h1 h2
  have hv22 : v < 22 := by simpa using h2 v hv
  have hg := h1 v hv
  simp only [gok, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at hg
  rcases hg with ⟨w, hw, hwX⟩ | hall
  · exact ⟨w, hwX, hN v hv22 w hw⟩
  · obtain ⟨w, hw, hwM⟩ := hI v hv22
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
  by_cases hv : v < 22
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
    (hN : ∀ v, v < 22 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) :
    ∀ (t : T) (D : List (List ℕ)), check D t = true → Inv M D → Sep M
  | .leaf A B, D, h, hI => by
      simp only [check, leafOK, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨h0, h20⟩, hd⟩, hA⟩, hB⟩, hA22⟩, hB22⟩ := h
      have cA := closed_of_gok M D hN hI A hA hA22
      have cB := closed_of_gok M D hN hI B hB hB22
      obtain ⟨p, hp0, hp1, hp2⟩ := walkA M A 0 (by simpa using h0) cA
      obtain ⟨q, hq0, hq1, hq2⟩ := walkA M B 20 (by simpa using h20) cB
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
    (hN : ∀ v, v < 22 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 22 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 22 → ∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) : Inv M D0 := by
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
  · exact ⟨1, by decide, hN 11 (by norm_num) 1 (by decide)⟩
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
  · exact ⟨3, by decide, hN 14 (by norm_num) 3 (by decide)⟩
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 15 []) (NN.getD 15 []) (by decide) (hcard 15 (by norm_num))
    have hr := hrange 15 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 16 []) (NN.getD 16 []) (by decide) (hcard 16 (by norm_num))
    have hr := hrange 16 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 17 []) (NN.getD 17 []) (by decide) (hcard 17 (by norm_num))
    have hr := hrange 17 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 18 []) (NN.getD 18 []) (by decide) (hcard 18 (by norm_num))
    have hr := hrange 18 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · exact ⟨8, by decide, hN 19 (by norm_num) 8 (by decide)⟩
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 20 []) (NN.getD 20 []) (by decide) (hcard 20 (by norm_num))
    have hr := hrange 20 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 21 []) (NN.getD 21 []) (by decide) (hcard 21 (by norm_num))
    have hr := hrange 21 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega

def tree : T :=
  (.split 21 [9, 20, 21]
   (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 19] [9, 20, 21])
   (.split 9 [9, 20]
    (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 19] [9, 20])
    (.split 8 [8, 18, 20]
     (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 19] [8, 18, 20])
     (.split 10 [9, 10, 20]
      (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 21] [9, 10, 20])
      (.split 10 [8, 10, 18, 20]
       (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 19, 21] [8, 10, 18, 20])
       (.split 20 [19, 20]
        (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [19, 20])
        (.split 20 [7, 17, 19, 20]
         (.leaf [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 18] [7, 17, 19, 20])
         (.split 21 [7, 9, 17, 19, 20, 21]
          (.leaf [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 14, 18] [7, 9, 17, 19, 20, 21])
          (.split 9 [7, 9, 17, 19, 20]
           (.leaf [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 14, 18] [7, 9, 17, 19, 20])
           (.split 8 [6, 8, 18, 20]
            (.leaf [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 14, 17, 19] [6, 8, 18, 20])
            (.split 10 [6, 8, 10, 18, 20]
             (.leaf [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 17, 19, 21] [6, 8, 10, 18, 20])
             (.split 20 [5, 7, 16, 17, 19, 20]
              (.leaf [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 14, 18] [5, 7, 16, 17, 19, 20])
              (.split 21 [5, 7, 9, 16, 17, 19, 20, 21]
               (.leaf [0, 1, 2, 3, 4, 6, 8, 10, 11, 14, 18] [5, 7, 9, 16, 17, 19, 20, 21])
               (.split 9 [5, 7, 9, 16, 17, 19, 20]
                (.leaf [0, 1, 2, 3, 4, 6, 8, 10, 11, 14, 18] [5, 7, 9, 16, 17, 19, 20])
                (.split 8 [4, 6, 8, 15, 18, 20]
                 (.leaf [0, 1, 2, 3, 5, 7, 9, 10, 11, 14, 16, 17, 19] [4, 6, 8, 15, 18, 20])
                 (.split 10 [4, 6, 8, 10, 15, 18, 20]
                  (.leaf [0, 1, 2, 3, 5, 7, 9, 11, 14, 16, 17, 19, 21] [4, 6, 8, 10, 15, 18, 20])
                  (.split 20 [3, 5, 7, 13, 15, 16, 17, 19, 20]
                   (.leaf [0, 1, 2, 4, 6, 8, 9, 10, 11, 14, 18] [3, 5, 7, 13, 15, 16, 17, 19, 20])
                   (.split 21 [3, 5, 7, 9, 13, 15, 16, 17, 19, 20, 21]
                    (.leaf [0, 1, 2, 4, 6, 8, 10, 11, 14, 18] [3, 5, 7, 9, 13, 15, 16, 17, 19, 20, 21])
                    (.split 9 [3, 5, 7, 9, 13, 15, 16, 17, 19, 20]
                     (.leaf [0, 1, 2, 4, 6, 8, 10, 11, 14, 18] [3, 5, 7, 9, 13, 15, 16, 17, 19, 20])
                     (.split 8 [4, 6, 8, 14, 18, 20]
                      (.leaf [0, 1, 2, 3, 5, 7, 9, 10, 11, 15, 16, 17, 19] [4, 6, 8, 14, 18, 20])
                      (.split 10 [4, 6, 8, 10, 14, 18, 20]
                       (.leaf [0, 1, 2, 3, 5, 7, 9, 11, 15, 16, 17, 19, 21] [4, 6, 8, 10, 14, 18, 20])
                       (.split 20 [3, 5, 7, 13, 14, 16, 17, 19, 20]
                        (.leaf [0, 1, 2, 4, 6, 8, 9, 10, 11, 15, 18] [3, 5, 7, 13, 14, 16, 17, 19, 20])
                        (.split 21 [3, 5, 7, 9, 13, 14, 16, 17, 19, 20, 21]
                         (.leaf [0, 1, 2, 4, 6, 8, 10, 11, 15, 18] [3, 5, 7, 9, 13, 14, 16, 17, 19, 20, 21])
                         (.split 9 [3, 5, 7, 9, 13, 14, 16, 17, 19, 20]
                          (.leaf [0, 1, 2, 4, 6, 8, 10, 11, 15, 18] [3, 5, 7, 9, 13, 14, 16, 17, 19, 20])
                          (.split 8 [2, 4, 6, 8, 12, 14, 15, 18, 20]
                           (.leaf [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 17, 19] [2, 4, 6, 8, 12, 14, 15, 18, 20])
                           (.split 10 [2, 4, 6, 8, 10, 12, 14, 15, 18, 20]
                            (.leaf [0, 1, 3, 5, 7, 9, 11, 13, 16, 17, 19, 21] [2, 4, 6, 8, 10, 12, 14, 15, 18, 20])
                            (.split 13 [1, 8, 10, 12, 13, 18, 20]
                             (.leaf [0, 2, 3, 4, 5, 6, 7, 9, 11, 14, 19, 21] [1, 8, 10, 12, 13, 18, 20])
                             (.split 1 [1, 8, 10, 12, 18, 20]
                              (.leaf [0, 2, 3, 4, 5, 6, 7, 9, 11, 14, 19, 21] [1, 8, 10, 12, 18, 20])
                              (.split 13 [1, 6, 8, 10, 12, 13, 18, 20]
                               (.leaf [0, 2, 3, 4, 5, 7, 9, 11, 14, 17, 19, 21] [1, 6, 8, 10, 12, 13, 18, 20])
                               (.split 1 [1, 6, 8, 10, 12, 18, 20]
                                (.leaf [0, 2, 3, 4, 5, 7, 9, 11, 14, 17, 19, 21] [1, 6, 8, 10, 12, 18, 20])
                                (.split 13 [1, 4, 6, 8, 10, 12, 13, 15, 18, 20]
                                 (.leaf [0, 2, 3, 5, 7, 9, 11, 14, 16, 17, 19, 21] [1, 4, 6, 8, 10, 12, 13, 15, 18, 20])
                                 (.split 1 [1, 4, 6, 8, 10, 12, 15, 18, 20]
                                  (.leaf [0, 2, 3, 5, 7, 9, 11, 14, 16, 17, 19, 21] [1, 4, 6, 8, 10, 12, 15, 18, 20])
                                  (.split 10 [2, 4, 6, 8, 10, 12, 13, 15, 18, 20]
                                   (.leaf [0, 1, 3, 5, 7, 9, 11, 14, 16, 17, 19, 21] [2, 4, 6, 8, 10, 12, 13, 15, 18, 20])
                                   (.split 8 [2, 4, 6, 8, 12, 13, 15, 18, 20]
                                    (.leaf [0, 1, 3, 5, 7, 9, 11, 14, 16, 17, 19, 21] [2, 4, 6, 8, 12, 13, 15, 18, 20])
                                    (.split 16 [1, 3, 8, 10, 12, 13, 15, 16, 18, 20]
                                     (.leaf [0, 2, 4, 5, 6, 7, 9, 11, 14, 19, 21] [1, 3, 8, 10, 12, 13, 15, 16, 18, 20])
                                     (.split 3 [1, 3, 8, 10, 12, 13, 15, 18, 20]
                                      (.leaf [0, 2, 4, 5, 6, 7, 9, 11, 14, 19, 21] [1, 3, 8, 10, 12, 13, 15, 18, 20])
                                      (.split 16 [1, 3, 6, 8, 10, 12, 13, 15, 16, 18, 20]
                                       (.leaf [0, 2, 4, 5, 7, 9, 11, 14, 17, 19, 21] [1, 3, 6, 8, 10, 12, 13, 15, 16, 18, 20])
                                       (.split 10 [4, 5, 6, 8, 10, 15, 18, 20]
                                        (.leaf [0, 1, 2, 3, 7, 9, 11, 14, 16, 17, 19, 21] [4, 5, 6, 8, 10, 15, 18, 20])
                                        (.split 8 [4, 5, 6, 8, 15, 18, 20]
                                         (.leaf [0, 1, 2, 3, 7, 9, 11, 14, 16, 17, 19, 21] [4, 5, 6, 8, 15, 18, 20])
                                         (.split 13 [1, 4, 5, 6, 8, 10, 12, 13, 15, 18, 20]
                                          (.leaf [0, 2, 3, 7, 9, 11, 14, 16, 17, 19, 21] [1, 4, 5, 6, 8, 10, 12, 13, 15, 18, 20])
                                          (.split 1 [1, 4, 5, 6, 8, 10, 12, 15, 18, 20]
                                           (.leaf [0, 2, 3, 7, 9, 11, 14, 16, 17, 19, 21] [1, 4, 5, 6, 8, 10, 12, 15, 18, 20])
                                           (.split 3 [1, 3, 6, 8, 10, 12, 13, 15, 18, 20]
                                            (.leaf [0, 2, 4, 5, 7, 9, 11, 14, 17, 19, 21] [1, 3, 6, 8, 10, 12, 13, 15, 18, 20])
                                            (.split 10 [4, 6, 8, 10, 15, 16, 18, 20]
                                             (.leaf [0, 1, 2, 3, 5, 7, 9, 11, 14, 17, 19, 21] [4, 6, 8, 10, 15, 16, 18, 20])
                                             (.split 8 [4, 6, 8, 15, 16, 18, 20]
                                              (.leaf [0, 1, 2, 3, 5, 7, 9, 11, 14, 17, 19, 21] [4, 6, 8, 15, 16, 18, 20])
                                              (.split 13 [1, 4, 6, 8, 10, 12, 13, 15, 16, 18, 20]
                                               (.leaf [0, 2, 3, 5, 7, 9, 11, 14, 17, 19, 21] [1, 4, 6, 8, 10, 12, 13, 15, 16, 18, 20])
                                               (.split 1 [1, 4, 6, 8, 10, 12, 15, 16, 18, 20]
                                                (.leaf [0, 2, 3, 5, 7, 9, 11, 14, 17, 19, 21] [1, 4, 6, 8, 10, 12, 15, 16, 18, 20])
                                                (.split 17 [1, 3, 5, 8, 10, 12, 13, 15, 16, 17, 18, 20]
                                                 (.leaf [0, 2, 4, 6, 7, 9, 11, 14, 19, 21] [1, 3, 5, 8, 10, 12, 13, 15, 16, 17, 18, 20])
                                                 (.split 10 [6, 7, 8, 10, 18, 20]
                                                  (.leaf [0, 1, 2, 3, 4, 5, 9, 11, 14, 17, 19, 21] [6, 7, 8, 10, 18, 20])
                                                  (.split 8 [6, 7, 8, 18, 20]
                                                   (.leaf [0, 1, 2, 3, 4, 5, 9, 11, 14, 17, 19, 21] [6, 7, 8, 18, 20])
                                                   (.split 20 [6, 7, 18, 20]
                                                    (.leaf [0, 1, 2, 3, 4, 5, 9, 11, 14, 17, 19, 21] [6, 7, 18, 20])
                                                    (.split 13 [1, 6, 7, 8, 10, 12, 13, 18, 20]
                                                     (.leaf [0, 2, 3, 4, 5, 9, 11, 14, 17, 19, 21] [1, 6, 7, 8, 10, 12, 13, 18, 20])
                                                     (.split 1 [1, 6, 7, 8, 10, 12, 18, 20]
                                                      (.leaf [0, 2, 3, 4, 5, 9, 11, 14, 17, 19, 21] [1, 6, 7, 8, 10, 12, 18, 20])
                                                      (.split 16 [1, 3, 6, 7, 8, 10, 12, 13, 15, 16, 18, 20]
                                                       (.leaf [0, 2, 4, 5, 9, 11, 14, 17, 19, 21] [1, 3, 6, 7, 8, 10, 12, 13, 15, 16, 18, 20])
                                                       (.split 3 [1, 3, 6, 7, 8, 10, 12, 13, 15, 18, 20]
                                                        (.leaf [0, 2, 4, 5, 9, 11, 14, 17, 19, 21] [1, 3, 6, 7, 8, 10, 12, 13, 15, 18, 20])
                                                        (.split 5 [1, 3, 5, 8, 10, 12, 13, 15, 16, 18, 20]
                                                         (.leaf [0, 2, 4, 6, 7, 9, 11, 14, 19, 21] [1, 3, 5, 8, 10, 12, 13, 15, 16, 18, 20])
                                                         (.split 10 [6, 8, 10, 17, 18, 20]
                                                          (.leaf [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 19, 21] [6, 8, 10, 17, 18, 20])
                                                          (.split 8 [6, 8, 17, 18, 20]
                                                           (.leaf [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 19, 21] [6, 8, 17, 18, 20])
                                                           (.split 13 [1, 6, 8, 10, 12, 13, 17, 18, 20]
                                                            (.leaf [0, 2, 3, 4, 5, 7, 9, 11, 14, 19, 21] [1, 6, 8, 10, 12, 13, 17, 18, 20])
                                                            (.split 20 [2, 3, 5, 7, 12, 15, 16, 17, 20]
                                                             (.leaf [0, 1, 4, 6, 8, 9, 11, 13, 14, 18, 19, 21] [2, 3, 5, 7, 12, 15, 16, 17, 20])
                                                             (.split 1 [1, 6, 8, 10, 12, 17, 18, 20]
                                                              (.leaf [0, 2, 3, 4, 5, 7, 9, 11, 14, 19, 21] [1, 6, 8, 10, 12, 17, 18, 20])
                                                              (.split 16 [1, 3, 6, 8, 10, 12, 13, 15, 16, 17, 18, 20]
                                                               (.leaf [0, 2, 4, 5, 7, 9, 11, 14, 19, 21] [1, 3, 6, 8, 10, 12, 13, 15, 16, 17, 18, 20])
                                                               (.split 20 [4, 5, 6, 7, 15, 17, 18, 20]
                                                                (.leaf [0, 1, 2, 3, 9, 11, 14, 16, 19, 21] [4, 5, 6, 7, 15, 17, 18, 20])
                                                                (.split 3 [1, 3, 6, 8, 10, 12, 13, 15, 17, 18, 20]
                                                                 (.leaf [0, 2, 4, 5, 7, 9, 11, 14, 19, 21] [1, 3, 6, 8, 10, 12, 13, 15, 17, 18, 20])
                                                                 (.split 20 [1, 3, 5, 7, 12, 13, 15, 16, 17, 19, 20]
                                                                  (.leaf [0, 2, 4, 6, 8, 9, 10, 11, 14, 18] [1, 3, 5, 7, 12, 13, 15, 16, 17, 19, 20])
                                                                  (.split 20 [1, 3, 5, 7, 10, 12, 13, 15, 16, 17, 19, 20]
                                                                   (.leaf [0, 2, 4, 6, 8, 9, 11, 14, 18, 21] [1, 3, 5, 7, 10, 12, 13, 15, 16, 17, 19, 20])
                                                                   (.split 21 [1, 3, 5, 7, 9, 12, 13, 15, 16, 17, 19, 20, 21]
                                                                    (.leaf [0, 2, 4, 6, 8, 10, 11, 14, 18] [1, 3, 5, 7, 9, 12, 13, 15, 16, 17, 19, 20, 21])
                                                                    (.split 9 [1, 3, 5, 7, 9, 12, 13, 15, 16, 17, 19, 20]
                                                                     (.leaf [0, 2, 4, 6, 8, 10, 11, 14, 18] [1, 3, 5, 7, 9, 12, 13, 15, 16, 17, 19, 20])
                                                                     (.split 20 [1, 3, 5, 7, 10, 12, 13, 15, 16, 17, 19, 20, 21]
                                                                      (.leaf [0, 2, 4, 6, 8, 9, 11, 14, 18] [1, 3, 5, 7, 10, 12, 13, 15, 16, 17, 19, 20, 21])
                                                                      (.split 8 [0, 2, 4, 6, 8, 11, 12, 14, 15, 18, 19, 21]
                                                                       (.leaf [0, 2, 4, 6, 8, 11, 14, 18, 19, 21] [1, 3, 5, 7, 9, 10, 12, 13, 15, 16, 17, 20])
                                                                       (.split 10 [9, 10, 20, 21]
                                                                        (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 19] [9, 10, 20, 21])
                                                                        (.split 10 [7, 9, 10, 17, 19, 20, 21]
                                                                         (.leaf [0, 1, 2, 3, 4, 5, 6, 8, 11, 14, 18] [7, 9, 10, 17, 19, 20, 21])
                                                                         (.split 18 [0, 2, 4, 6, 11, 12, 14, 15, 18, 21]
                                                                          (.leaf [0, 2, 4, 6, 11, 12, 14, 15, 18, 21] [1, 3, 5, 7, 8, 9, 10, 13, 16, 17, 19, 20])
                                                                          (.split 18 [0, 2, 4, 6, 9, 10, 11, 12, 14, 15, 18, 19, 21]
                                                                           (.leaf [0, 2, 4, 6, 9, 10, 11, 14, 18, 19] [1, 3, 5, 7, 8, 12, 13, 15, 16, 17, 20])
                                                                           (.split 6 [0, 2, 4, 6, 11, 12, 14, 15, 21]
                                                                            (.leaf [0, 2, 4, 6, 11, 12, 14, 15, 21] [1, 3, 5, 7, 8, 9, 10, 13, 16, 17, 18, 19, 20])
                                                                            (.split 6 [0, 2, 4, 6, 9, 10, 11, 12, 14, 15, 19, 21]
                                                                             (.leaf [0, 2, 4, 6, 9, 10, 11, 14, 19] [1, 3, 5, 7, 8, 12, 13, 15, 16, 17, 18, 20])
                                                                             (.split 4 [0, 2, 4, 11, 12, 14, 15, 21]
                                                                              (.leaf [0, 2, 4, 11, 12, 14, 15, 21] [1, 3, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18, 19, 20])
                                                                              (.split 4 [0, 2, 4, 7, 9, 10, 11, 12, 14, 15, 17, 19, 21]
                                                                               (.leaf [0, 2, 4, 7, 9, 10, 11, 14, 17, 19] [1, 3, 5, 6, 8, 12, 13, 15, 16, 18, 20])
                                                                               (.split 4 [0, 2, 4, 7, 9, 10, 11, 12, 14, 15, 18, 19, 21]
                                                                                (.leaf [0, 2, 4, 7, 9, 10, 11, 14, 18, 19] [1, 3, 5, 6, 8, 12, 13, 15, 16, 17, 20])
                                                                                (.split 15 [0, 2, 11, 12, 14, 15, 21]
                                                                                 (.leaf [0, 2, 11, 12, 14, 15, 21] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18, 19, 20])
                                                                                 (.split 15 [0, 2, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21]
                                                                                  (.leaf [0, 2, 5, 6, 7, 9, 10, 11, 14, 15, 17, 18, 19] [1, 3, 4, 8, 12, 13, 16, 20])
                                                                                  (.split 15 [0, 2, 5, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21]
                                                                                   (.leaf [0, 2, 5, 7, 9, 10, 11, 14, 15, 16, 17, 19] [1, 3, 4, 6, 8, 12, 13, 18, 20])
                                                                                   (.split 13 [1, 4, 6, 8, 10, 12, 13, 14, 18, 20]
                                                                                    (.leaf [0, 2, 3, 5, 7, 9, 11, 15, 16, 17, 19, 21] [1, 4, 6, 8, 10, 12, 13, 14, 18, 20])
                                                                                    (.split 10 [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 18, 20]
                                                                                     (.leaf [0, 1, 9, 11, 13, 19, 21] [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 18, 20])
                                                                                     (.leaf [0, 1, 3, 5, 7, 9, 12, 13, 16, 17, 19, 21] [2, 4, 6, 8, 10, 11, 14, 15, 18, 20]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem tree_ok : check D0 tree = true := by decide +kernel

theorem main (M : List (List ℕ))
    (hN : ∀ v, v < 22 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 22 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 22 → ∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) : Sep M :=
  sound M hN tree D0 tree_ok (inv0 M hN hcard hrange)

end PEqualNP.Outside.L_lib_29411

open PEqualNP.Outside.L_lib_29411 in
theorem PEqualNP.Outside.L_lib_29411 : (
  let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [7, 18], [19, 20], [9, 10], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 20], [8, 9], [0, 10]]
  ∀ M : List (List ℕ), M.length = 22 →
    (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 20 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  exact main M (fun v hv w hw => (hM v hv).1 w hw) (fun v hv => (hM v hv).2.2) (fun v hv => (hM v hv).2.1)
