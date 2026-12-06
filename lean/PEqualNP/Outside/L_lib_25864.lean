import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25864

def Cp : List (List ℕ) := [[9, 1, 7], [6, 9, 10], [13, 10, 7], [14, 13, 4], [21, 1, 23], [27, 21, 25], [19, 29, 22], [3, 26, 28], [15, 18, 25], [15, 18, 21], [17, 18, 3], [35, 5, 33], [2, 40, 38], [38, 41, 32], [42, 32, 39], [45, 42, 16], [43, 36, 45], [3, 34, 36], [10, 31, 32], [16, 14, 30], [5, 1, 6], [3, 1, 4], [47, 1, 49], [50, 49, 52], [57, 61, 48], [55, 60, 63], [63, 54, 58], [59, 56, 3], [65, 56, 47], [75, 1, 73], [72, 75, 66], [71, 1, 72], [64, 69, 70], [79, 1, 77], [76, 79, 66], [69, 66, 77], [66, 81, 52], [67, 3, 84], [85, 54, 82], [82, 64, 80], [54, 52, 51], [2, 48, 50], [46, 2, 1]]

def fm : List ℕ := [2, 14, 6, 8, 28, 30, 38, 24, 10, 12, 0, 4, 26, 20, 22, 32, 18, 20, 22, 16, 4, 34, 36, 0, 4, 16, 18, 34, 12, 10, 22, 36, 24, 30, 38, 6, 8, 28, 8, 28, 32, 10, 36]

def W : List (List Bool) := [[true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, true, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, true, true, true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, true, true, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, true, true, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, true, true, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, true, true, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, false, true, false, false, false, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, false, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, false, true, false, true, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false, false, true, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, true, true, true, true, false, true, true, true, true], [true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, true, true, true, false, false, true, true, true, true], [true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, true, true, false, true, false, true, true, true, true], [true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, true, false, false, true, false, true, true, true, true], [true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, false, false, true, true, true, true, true, true], [true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, true, true], [true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, false, false, true, false, true, true, true, true], [false, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, false, true, true, true, true, true, true, true, true, false, true, true], [true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, false, true, true, true, true, true, true, false, true, true, false, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, false, true, true, true, true, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true], [false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true]]

def CL : List (List ℕ) := [[1, 3, 5], [7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1], [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6], [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17], [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]]

def lv (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def Nae (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

theorem nae3 (F : List (List ℕ)) (A : ℕ → Bool) (c l1 l2 l3 : ℕ)
    (hc : F.getD c [] = [l1, l2, l3]) (h : Nae F A c) :
    ¬ (lv A l1 = lv A l2 ∧ lv A l2 = lv A l3) := by
  unfold Nae at h
  rw [hc] at h
  obtain ⟨p, hp, q, hq, hne⟩ := h
  rintro ⟨h12, h23⟩
  simp only [List.length_cons, List.length_nil] at hp hq
  interval_cases p <;> interval_cases q <;> simp_all [lv]

theorem nae_flip (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) (h : Nae F A c) :
    Nae F (fun v => !A v) c := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  refine ⟨p, hp, q, hq, ?_⟩
  simp only
  generalize A ((F.getD c []).getD p 0 / 2) = a at hne ⊢
  generalize A ((F.getD c []).getD q 0 / 2) = b at hne ⊢
  generalize ((F.getD c []).getD p 0 % 2 == 1) = s at hne ⊢
  generalize ((F.getD c []).getD q 0 % 2 == 1) = t at hne ⊢
  revert a b s t
  decide

theorem bad0 (A : ℕ → Bool) (h0 : A 0 = false) (hA : ∀ c : ℕ, c < Cp.length → Nae Cp A c) : False := by
  have c0 := nae3 Cp A 0 9 1 7 rfl (hA 0 (by decide))
  have c1 := nae3 Cp A 1 6 9 10 rfl (hA 1 (by decide))
  have c2 := nae3 Cp A 2 13 10 7 rfl (hA 2 (by decide))
  have c3 := nae3 Cp A 3 14 13 4 rfl (hA 3 (by decide))
  have c4 := nae3 Cp A 4 21 1 23 rfl (hA 4 (by decide))
  have c5 := nae3 Cp A 5 27 21 25 rfl (hA 5 (by decide))
  have c6 := nae3 Cp A 6 19 29 22 rfl (hA 6 (by decide))
  have c7 := nae3 Cp A 7 3 26 28 rfl (hA 7 (by decide))
  have c8 := nae3 Cp A 8 15 18 25 rfl (hA 8 (by decide))
  have c9 := nae3 Cp A 9 15 18 21 rfl (hA 9 (by decide))
  have c10 := nae3 Cp A 10 17 18 3 rfl (hA 10 (by decide))
  have c11 := nae3 Cp A 11 35 5 33 rfl (hA 11 (by decide))
  have c12 := nae3 Cp A 12 2 40 38 rfl (hA 12 (by decide))
  have c13 := nae3 Cp A 13 38 41 32 rfl (hA 13 (by decide))
  have c14 := nae3 Cp A 14 42 32 39 rfl (hA 14 (by decide))
  have c15 := nae3 Cp A 15 45 42 16 rfl (hA 15 (by decide))
  have c16 := nae3 Cp A 16 43 36 45 rfl (hA 16 (by decide))
  have c17 := nae3 Cp A 17 3 34 36 rfl (hA 17 (by decide))
  have c18 := nae3 Cp A 18 10 31 32 rfl (hA 18 (by decide))
  have c19 := nae3 Cp A 19 16 14 30 rfl (hA 19 (by decide))
  have c20 := nae3 Cp A 20 5 1 6 rfl (hA 20 (by decide))
  have c21 := nae3 Cp A 21 3 1 4 rfl (hA 21 (by decide))
  have c22 := nae3 Cp A 22 47 1 49 rfl (hA 22 (by decide))
  have c23 := nae3 Cp A 23 50 49 52 rfl (hA 23 (by decide))
  have c24 := nae3 Cp A 24 57 61 48 rfl (hA 24 (by decide))
  have c25 := nae3 Cp A 25 55 60 63 rfl (hA 25 (by decide))
  have c26 := nae3 Cp A 26 63 54 58 rfl (hA 26 (by decide))
  have c27 := nae3 Cp A 27 59 56 3 rfl (hA 27 (by decide))
  have c28 := nae3 Cp A 28 65 56 47 rfl (hA 28 (by decide))
  have c29 := nae3 Cp A 29 75 1 73 rfl (hA 29 (by decide))
  have c30 := nae3 Cp A 30 72 75 66 rfl (hA 30 (by decide))
  have c31 := nae3 Cp A 31 71 1 72 rfl (hA 31 (by decide))
  have c32 := nae3 Cp A 32 64 69 70 rfl (hA 32 (by decide))
  have c33 := nae3 Cp A 33 79 1 77 rfl (hA 33 (by decide))
  have c34 := nae3 Cp A 34 76 79 66 rfl (hA 34 (by decide))
  have c35 := nae3 Cp A 35 69 66 77 rfl (hA 35 (by decide))
  have c36 := nae3 Cp A 36 66 81 52 rfl (hA 36 (by decide))
  have c37 := nae3 Cp A 37 67 3 84 rfl (hA 37 (by decide))
  have c38 := nae3 Cp A 38 85 54 82 rfl (hA 38 (by decide))
  have c39 := nae3 Cp A 39 82 64 80 rfl (hA 39 (by decide))
  have c40 := nae3 Cp A 40 54 52 51 rfl (hA 40 (by decide))
  have c41 := nae3 Cp A 41 2 48 50 rfl (hA 41 (by decide))
  have c42 := nae3 Cp A 42 46 2 1 rfl (hA 42 (by decide))
  have hv0 := h0
  cases hv1 : A 1
  · cases hv2 : A 2
    · cases hv3 : A 3
      · cases hv4 : A 4
        · exact c0 (by simp [lv, hv0, hv3, hv4])
        · cases hv5 : A 5
          · exact c1 (by simp [lv, hv3, hv4, hv5])
          · cases hv6 : A 6
            · exact c2 (by simp [lv, hv3, hv5, hv6])
            · cases hv7 : A 7
              · exact c3 (by simp [lv, hv2, hv6, hv7])
              · cases hv8 : A 8
                · cases hv9 : A 9
                  · cases hv10 : A 10
                    · cases hv11 : A 11
                      · exact c4 (by simp [lv, hv0, hv10, hv11])
                      · cases hv12 : A 12
                        · cases hv13 : A 13
                          · exact c5 (by simp [lv, hv10, hv12, hv13])
                          · cases hv14 : A 14
                            · exact c6 (by simp [lv, hv9, hv11, hv14])
                            · exact c7 (by simp [lv, hv1, hv13, hv14])
                        · exact c8 (by simp [lv, hv7, hv9, hv12])
                    · exact c9 (by simp [lv, hv7, hv9, hv10])
                  · exact c10 (by simp [lv, hv1, hv8, hv9])
                · cases hv15 : A 15
                  · cases hv16 : A 16
                    · cases hv17 : A 17
                      · exact c11 (by simp [lv, hv2, hv16, hv17])
                      · cases hv18 : A 18
                        · cases hv19 : A 19
                          · cases hv20 : A 20
                            · exact c12 (by simp [lv, hv1, hv19, hv20])
                            · exact c13 (by simp [lv, hv16, hv19, hv20])
                          · cases hv21 : A 21
                            · exact c14 (by simp [lv, hv16, hv19, hv21])
                            · cases hv22 : A 22
                              · exact c15 (by simp [lv, hv8, hv21, hv22])
                              · exact c16 (by simp [lv, hv18, hv21, hv22])
                        · exact c17 (by simp [lv, hv1, hv17, hv18])
                    · exact c18 (by simp [lv, hv5, hv15, hv16])
                  · exact c19 (by simp [lv, hv7, hv8, hv15])
      · exact c20 (by simp [lv, hv0, hv2, hv3])
    · exact c21 (by simp [lv, hv0, hv1, hv2])
  · cases hv23 : A 23
    · cases hv24 : A 24
      · exact c22 (by simp [lv, hv0, hv23, hv24])
      · cases hv25 : A 25
        · cases hv26 : A 26
          · exact c23 (by simp [lv, hv24, hv25, hv26])
          · cases hv27 : A 27
            · cases hv28 : A 28
              · cases hv29 : A 29
                · cases hv30 : A 30
                  · exact c24 (by simp [lv, hv24, hv28, hv30])
                  · cases hv31 : A 31
                    · exact c25 (by simp [lv, hv27, hv30, hv31])
                    · exact c26 (by simp [lv, hv27, hv29, hv31])
                · exact c27 (by simp [lv, hv1, hv28, hv29])
              · cases hv32 : A 32
                · exact c28 (by simp [lv, hv23, hv28, hv32])
                · cases hv33 : A 33
                  · cases hv34 : A 34
                    · cases hv35 : A 35
                      · cases hv36 : A 36
                        · cases hv37 : A 37
                          · exact c29 (by simp [lv, hv0, hv36, hv37])
                          · exact c30 (by simp [lv, hv33, hv36, hv37])
                        · exact c31 (by simp [lv, hv0, hv35, hv36])
                      · exact c32 (by simp [lv, hv32, hv34, hv35])
                    · cases hv38 : A 38
                      · cases hv39 : A 39
                        · exact c33 (by simp [lv, hv0, hv38, hv39])
                        · exact c34 (by simp [lv, hv33, hv38, hv39])
                      · exact c35 (by simp [lv, hv33, hv34, hv38])
                  · cases hv40 : A 40
                    · exact c36 (by simp [lv, hv26, hv33, hv40])
                    · cases hv41 : A 41
                      · cases hv42 : A 42
                        · exact c37 (by simp [lv, hv1, hv33, hv42])
                        · exact c38 (by simp [lv, hv27, hv41, hv42])
                      · exact c39 (by simp [lv, hv32, hv40, hv41])
            · exact c40 (by simp [lv, hv25, hv26, hv27])
        · exact c41 (by simp [lv, hv1, hv24, hv25])
    · exact c42 (by simp [lv, hv0, hv1, hv23])

theorem bad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → Nae Cp A c := by
  rintro ⟨A, hA⟩
  cases h0 : A 0
  · exact bad0 A h0 hA
  · exact bad0 (fun v => !A v) (by simp [h0]) (fun c hc => nae_flip Cp A c (hA c hc))

theorem minl_aux : ∀ c : ℕ, c < Cp.length → ∀ d : ℕ, d < Cp.length → d ≠ c →
    Nae Cp (fun v => (W.getD c []).getD v false) d := by
  unfold Nae
  decide +kernel

theorem sq_ok : (∀ c : ℕ, c < Cp.length → ∀ p : ℕ, p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 < Cp.length) ∧
    (∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v) := by
  decide +kernel

theorem onto_ok : ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < List.length CL ∧
    (Cp.getD c []).map (fun l => 2 * (fm.getD (l / 2) 0 / 2) + (fm.getD (l / 2) 0 % 2 + l % 2) % 2) = CL.getD d [] := by
  decide +kernel

end PEqualNP.Outside.L_lib_25864

open PEqualNP.Outside.L_lib_25864 in
theorem PEqualNP.Outside.L_lib_25864 : ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1], [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6], [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17], [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 46 := by
  intro Cl hCl
  subst hCl
  intro naeL bad' minl' img onto sq fold
  exact ⟨Cp, fun v => fm.getD v 0, ⟨sq_ok, bad, fun c hc => ⟨fun v => (W.getD c []).getD v false, minl_aux c hc⟩, onto_ok⟩, by decide⟩
