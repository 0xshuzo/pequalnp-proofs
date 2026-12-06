import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29413

def Nl : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [6, 16], [7, 17], [8, 18], [9, 19], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 22 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 22) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 22 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
  obtain ⟨_, h2, h3⟩ := h v hv
  by_contra hne
  push_neg at hne
  have hsub : (M.getD v []).toFinset ⊆ (Nl.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨hw1, hw2⟩ := h2 w hw
    by_contra hc
    exact hne w hw1 hw2 hc hw
  have hc := Finset.card_le_card hsub
  have hl : (Nl.getD v []).toFinset.card ≤ 2 := by
    exact (List.toFinset_card_le _).trans hN
  omega

def Y0 (v : ℕ) : List ℕ := (List.range 22).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 22).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

theorem init (M : List (List ℕ)) (h : Hyp M) : AK M K0 := by
  intro x hx
  simp only [K0, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  obtain ⟨v, ⟨hv, hN⟩, rfl⟩ := hx
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h v hv hN
  refine ⟨w, ?_, hwM⟩
  simp only [Y0, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', List.contains_iff_mem]
  refine ⟨hw, hwv, ?_⟩
  simpa using hwN

theorem split {M : List (List ℕ)} {K : List (ℕ × List ℕ)} {G : Prop} (hK : AK M K) (v : ℕ)
    (Y Y1 Y2 : List ℕ) (hm : K.contains (v, Y) = true)
    (hs : Y.all (fun w => Y1.contains w || Y2.contains w) = true)
    (H1 : AK M ((v, Y1) :: K) → G) (H2 : AK M ((v, Y2) :: K) → G) : G := by
  have hm' : (v, Y) ∈ K := by simpa using hm
  obtain ⟨w, hwY, hwM⟩ := hK _ hm'
  have := List.all_eq_true.1 hs w hwY
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h1 | h2
  · refine H1 ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h1, hwM⟩
    · exact hK x hx
  · refine H2 ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h2, hwM⟩
    · exact hK x hx

def cl (K : List (ℕ × List ℕ)) (X : List ℕ) : Bool :=
  X.all (fun v => (decide (v < 22) && (Nl.getD v []).any (fun w => X.contains w)) ||
    K.any (fun f => f.1 == v && f.2.all (fun w => X.contains w)))

theorem cl_ok (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (X : List ℕ)
    (hc : cl K X = true) : ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  have := List.all_eq_true.1 hc v hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem, List.all_eq_true, beq_iff_eq] at this
  rcases this with ⟨hv11, w, hwN, hwX⟩ | ⟨f, hf, rfl, hsub⟩
  · exact ⟨w, hwX, (h v hv11).1 w hwN⟩
  · obtain ⟨w, hwY, hwM⟩ := hK f hf
    exact ⟨w, hsub w hwY, hwM⟩

def chk (K : List (ℕ × List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 2 && B.contains 7 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  simp only [chk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨h4, h7⟩, hd⟩, hA'⟩, hB'⟩ := hc
  have hA := cl_ok M h hK A hA'
  have hB := cl_ok M h hK B hB'
  let f : ℕ → ℕ := fun v => if hv : v ∈ A then Classical.choose (hA v hv) else v
  let g : ℕ → ℕ := fun v => if hv : v ∈ B then Classical.choose (hB v hv) else v
  have hf : ∀ v ∈ A, f v ∈ A ∧ f v ∈ M.getD v [] := fun v hv => by
    simp only [f, dif_pos hv]; exact Classical.choose_spec (hA v hv)
  have hg : ∀ v ∈ B, g v ∈ B ∧ g v ∈ M.getD v [] := fun v hv => by
    simp only [g, dif_pos hv]; exact Classical.choose_spec (hB v hv)
  have hp : ∀ i, f^[i] 2 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 7 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 2, fun i => g^[i] 7, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_29413

theorem PEqualNP.Outside.L_lib_29413 : (
let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [6, 16], [7, 17], [8, 18], [9, 19], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  have hK := L_lib_29413.init M h
  refine L_lib_29413.split hK 18 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] [1, 3, 5, 7, 12, 13, 14, 15, 16, 21] [0, 2, 4, 6, 10, 11, 17, 19, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 9, 10, 11, 17] [1, 3, 5, 7, 12, 13, 14, 15, 16, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 18 [0, 2, 4, 6, 10, 11, 17, 19, 20] [10, 19] [0, 2, 4, 6, 11, 17, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 17, 20] [1, 3, 5, 7, 10, 12, 13, 14, 15, 16, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 18 [0, 2, 4, 6, 11, 17, 20] [11] [0, 2, 4, 6, 17, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 9, 10, 12, 17] [1, 3, 5, 7, 11, 13, 14, 15, 16, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] [1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 21] [2, 4, 6, 8, 11, 17, 19] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 17, 19] [1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 20 [2, 4, 6, 8, 11, 17, 19] [11] [2, 4, 6, 8, 17, 19] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 17, 19] [1, 3, 5, 7, 9, 11, 13, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] [1, 3, 5, 12, 13, 14, 15, 16, 21] [0, 2, 4, 6, 9, 10, 11, 17, 19, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 9, 10, 11, 17] [1, 3, 5, 7, 12, 13, 14, 15, 16, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 7 [0, 2, 4, 6, 9, 10, 11, 17, 19, 20] [10, 19] [0, 2, 4, 6, 9, 11, 17, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 17, 20] [1, 3, 5, 7, 10, 12, 13, 14, 15, 16, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 7 [0, 2, 4, 6, 9, 11, 17, 20] [11] [0, 2, 4, 6, 9, 17, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 9, 10, 12, 17] [1, 3, 5, 7, 11, 13, 14, 15, 16, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] [1, 3, 5, 7, 12, 13, 14, 15, 16, 18, 21] [0, 2, 4, 6, 8, 11, 17, 19] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 17, 19] [1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 9 [0, 2, 4, 6, 8, 11, 17, 19] [11] [0, 2, 4, 6, 8, 17, 19] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 17, 19] [1, 3, 5, 7, 9, 11, 13, 14, 15, 16, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 12 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 7, 9, 11, 16, 18, 20] [3, 4, 5, 6, 8, 10, 13, 14, 15, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 4, 5, 6, 8, 10, 13, 17, 19, 21] [0, 7, 9, 11, 12, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 12 [3, 4, 5, 6, 8, 10, 13, 14, 15, 17, 19, 21] [3, 5, 14, 15] [4, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 6, 8, 10, 13, 17, 19, 21] [0, 3, 5, 7, 9, 11, 12, 14, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 12 [4, 6, 8, 10, 13, 17, 19, 21] [13] [4, 6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 6, 8, 10, 14, 17, 19, 21] [0, 3, 5, 7, 9, 11, 12, 13, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] [0, 2, 4, 6, 11] [1, 3, 5, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 11, 17] [1, 3, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [1, 3, 5, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21] [9, 20] [1, 3, 5, 10, 12, 13, 14, 15, 16, 18, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 9, 11, 17, 20] [1, 3, 5, 7, 8, 10, 12, 13, 14, 15, 16, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [1, 3, 5, 10, 12, 13, 14, 15, 16, 18, 19, 21] [12] [1, 3, 5, 10, 13, 14, 15, 16, 18, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 12, 17] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [1, 3, 5, 10, 13, 14, 15, 16, 18, 19, 21] [13] [1, 3, 5, 10, 14, 15, 16, 18, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 13, 17] [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [1, 3, 5, 10, 14, 15, 16, 18, 19, 21] [14] [1, 3, 5, 10, 15, 16, 18, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 14, 17] [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [1, 3, 5, 10, 15, 16, 18, 19, 21] [18] [1, 3, 5, 10, 15, 16, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 9, 11, 17, 18, 20] [1, 3, 5, 7, 8, 10, 12, 13, 14, 15, 16, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [0, 2, 4, 6, 8, 11, 17] [1, 3, 5, 7, 12, 13, 14, 15, 16, 18, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 11, 17, 19] [1, 3, 5, 7, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 19 [1, 3, 5, 7, 12, 13, 14, 15, 16, 18, 20, 21] [12] [1, 3, 5, 7, 13, 14, 15, 16, 18, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 12, 17, 19] [0, 1, 3, 5, 7, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 19 [1, 3, 5, 7, 13, 14, 15, 16, 18, 20, 21] [13] [1, 3, 5, 7, 14, 15, 16, 18, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 13, 17, 19] [0, 1, 3, 5, 7, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 19 [1, 3, 5, 7, 14, 15, 16, 18, 20, 21] [14] [1, 3, 5, 7, 15, 16, 18, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 14, 17, 19] [0, 1, 3, 5, 7, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 19 [1, 3, 5, 7, 15, 16, 18, 20, 21] [20] [1, 3, 5, 7, 15, 16, 18, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 11, 17, 19, 20] [1, 3, 5, 7, 9, 10, 12, 13, 14, 15, 16, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [1, 3, 5, 10, 15, 16, 19, 21] [10] [1, 3, 5, 15, 16, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 10, 11, 17] [1, 3, 5, 7, 8, 12, 13, 14, 15, 16, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] [0, 2, 4, 11] [1, 3, 5, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 11] [1, 3, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [1, 3, 5, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21] [9, 10] [1, 3, 5, 8, 12, 13, 14, 15, 16, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 9, 10, 11] [1, 3, 5, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [1, 3, 5, 8, 12, 13, 14, 15, 16, 18, 19, 20, 21] [12] [1, 3, 5, 8, 13, 14, 15, 16, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 12] [0, 1, 3, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [1, 3, 5, 8, 13, 14, 15, 16, 18, 19, 20, 21] [13] [1, 3, 5, 8, 14, 15, 16, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 13] [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [1, 3, 5, 8, 14, 15, 16, 18, 19, 20, 21] [14] [1, 3, 5, 8, 15, 16, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 14] [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [1, 3, 5, 8, 15, 16, 18, 19, 20, 21] [18, 20] [1, 3, 5, 8, 15, 16, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 9, 11, 18, 20] [1, 3, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 4, 6, 8, 10, 17, 19] [3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 17, 19, 21] [0, 1, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 21 [3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 18, 20] [11] [3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 11, 17, 19, 21] [0, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 21 [3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 20] [12] [3, 5, 7, 9, 13, 14, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 12, 17, 19, 21] [0, 1, 3, 5, 7, 9, 11, 13, 14, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 21 [3, 5, 7, 9, 13, 14, 15, 16, 18, 20] [13] [3, 5, 7, 9, 14, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 13, 17, 19, 21] [0, 1, 3, 5, 7, 9, 11, 12, 14, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 21 [3, 5, 7, 9, 14, 15, 16, 18, 20] [14] [3, 5, 7, 9, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 14, 17, 19, 21] [0, 1, 3, 5, 7, 9, 11, 12, 13, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [1, 3, 5, 15, 16, 19, 21] [1] [3, 5, 15, 16, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 6, 13, 17] [3, 5, 7, 8, 9, 10, 14, 15, 16, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [1, 3, 5, 8, 15, 16, 19, 21] [1] [3, 5, 8, 15, 16, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 6, 13] [3, 5, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 19 [1, 3, 5, 7, 15, 16, 18, 21] [1] [3, 5, 7, 15, 16, 18, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 6, 8, 13, 17, 19] [3, 5, 7, 9, 10, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 1, 2, 11, 13] [3, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 1, 2, 4, 11, 13] [3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 4 [3, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21] [9, 10] [3, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 9, 10, 11] [1, 3, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 4 [3, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21] [12] [3, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 12, 13] [3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 4 [3, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21] [14] [3, 7, 8, 15, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 14] [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 4 [3, 7, 8, 15, 16, 17, 18, 19, 20, 21] [18, 20] [3, 7, 8, 15, 16, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 9, 11, 18, 20] [1, 3, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [0, 1, 2, 4, 6, 11, 13, 17] [3, 5, 7, 10, 12, 14, 15, 16, 18, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 1, 2, 4, 6, 8, 11, 13, 17] [3, 5, 7, 9, 10, 14, 15, 16, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 8 [3, 5, 7, 10, 12, 14, 15, 16, 18, 20, 21] [12] [3, 5, 7, 10, 14, 15, 16, 18, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 6, 8, 12, 13, 17] [3, 5, 7, 9, 10, 14, 15, 16, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 8 [3, 5, 7, 10, 14, 15, 16, 18, 20, 21] [14] [3, 5, 7, 10, 15, 16, 18, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 14, 17] [0, 1, 3, 5, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 8 [3, 5, 7, 10, 15, 16, 18, 20, 21] [20] [3, 5, 7, 10, 15, 16, 18, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 11, 17, 20] [1, 3, 5, 7, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [3, 5, 15, 16, 19, 21] [19] [3, 5, 15, 16, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 9, 11, 17, 19, 20] [1, 3, 5, 7, 8, 10, 12, 13, 14, 15, 16, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [3, 5, 8, 15, 16, 19, 21] [19] [3, 5, 8, 15, 16, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 9, 11, 19, 20] [1, 3, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 4 [3, 7, 8, 15, 16, 17, 19, 21] [19] [3, 7, 8, 15, 16, 17, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 9, 11, 19, 20] [1, 3, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 2 [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 1, 11, 13] [5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 1, 2, 11, 13] [3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 2 [5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21] [9, 10] [5, 6, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 9, 10, 11] [1, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 2 [5, 6, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21] [12] [5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 2 [5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21] [14] [5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 14] [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 2 [5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21] [18, 20] [5, 6, 7, 8, 15, 16, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 9, 11, 18, 20] [1, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 2 [5, 6, 7, 8, 15, 16, 17, 19, 21] [19] [5, 6, 7, 8, 15, 16, 17, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 9, 11, 19, 20] [1, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21] [3, 5, 7, 9, 14, 15, 16, 18, 20] [1, 2, 4, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 6, 8, 10, 13, 17, 19, 21] [0, 3, 5, 7, 9, 14, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 0 [1, 2, 4, 6, 8, 10, 13, 17, 19, 21] [13] [1, 2, 4, 6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 4, 6, 8, 10, 14, 17, 19, 21] [0, 3, 5, 7, 9, 13, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 10 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 4, 6, 8, 17, 19] [1, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 17, 19] [0, 1, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 10 [1, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 18, 20] [11] [1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 11, 17, 19] [0, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 10 [1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 20] [12] [1, 3, 5, 7, 9, 13, 14, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 12, 17, 19] [0, 1, 3, 5, 7, 9, 11, 13, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 10 [1, 3, 5, 7, 9, 13, 14, 15, 16, 18, 20] [13] [1, 3, 5, 7, 9, 14, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 13, 17, 19] [0, 1, 3, 5, 7, 9, 11, 12, 14, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 10 [1, 3, 5, 7, 9, 14, 15, 16, 18, 20] [14] [1, 3, 5, 7, 9, 15, 16, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 8, 10, 14, 17, 19] [0, 1, 3, 5, 7, 9, 11, 12, 13, 15, 16, 18, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 17 [3, 5, 15, 16, 21] [21] [3, 5, 15, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 11, 17, 21] [1, 3, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [3, 5, 8, 15, 16, 21] [21] [3, 5, 8, 15, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 11, 21] [1, 3, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 4 [3, 7, 8, 15, 16, 17, 21] [21] [3, 7, 8, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 11, 21] [1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 19 [3, 5, 7, 15, 16, 18, 21] [21] [3, 5, 7, 15, 16, 18] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 11, 17, 19, 21] [1, 3, 5, 7, 9, 10, 12, 13, 14, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 2 [5, 6, 7, 8, 15, 16, 17, 21] [21] [5, 6, 7, 8, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 1, 2, 11, 13, 21] [3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19] (by decide)
  intro hK
  refine L_lib_29413.split hK 8 [3, 5, 7, 10, 15, 16, 18, 21] [21] [3, 5, 7, 10, 15, 16, 18] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 6, 8, 11, 17, 21] [1, 3, 5, 7, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 16 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] [1, 2, 3, 5, 13, 15] [0, 4, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 13, 15, 16] [0, 4, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 16 [0, 4, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21] [11] [0, 4, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 11, 13, 15, 16] [0, 4, 6, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 16 [0, 4, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21] [14] [0, 4, 8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 3, 5, 14, 15, 16] [0, 4, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] [1, 2, 3, 13, 15] [0, 4, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 13, 15] [0, 4, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 5 [0, 4, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21] [11] [0, 4, 7, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 11, 13, 15] [0, 4, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 5 [0, 4, 7, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21] [14] [0, 4, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 3, 5, 14, 15] [0, 4, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 15 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] [1, 2, 3, 13] [0, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 13, 15] [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 15 [0, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21] [11] [0, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 11, 13, 15] [0, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 15 [0, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21] [14] [0, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 3, 14, 15] [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 5 [0, 4, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21] [4] [0, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 5] [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [3, 5, 8, 15, 16] [16] [3, 5, 8, 15] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 16] [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] [1, 2, 13] [0, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 13] [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 3 [0, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21] [11] [0, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 11, 13] [0, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 3 [0, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21] [14] [0, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 3, 14] [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 4 [3, 7, 8, 15, 16, 17] [15] [3, 7, 8, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 15] [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [3, 5, 8, 15] [3] [5, 8, 15] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29413.split hK 19 [3, 5, 7, 15, 16, 18] [5, 7, 15, 16, 18] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 6] [5, 7, 8, 15, 16, 17, 18, 19] (by decide)
    intro hK
    refine L_lib_29413.split hK 21 [3, 5, 7, 9, 15, 16, 18, 20] [5, 7, 9, 15, 16, 18, 20] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 6] [5, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 8 [3, 5, 7, 10, 15, 16, 18] [5, 7, 15, 16, 18] [3, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 6] [5, 7, 8, 15, 16, 17, 18] (by decide)
    intro hK
    refine L_lib_29413.split hK 10 [1, 3, 5, 7, 9, 15, 16, 18, 20] [5, 7, 9, 15, 16, 18, 20] [1, 3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 6] [5, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20] (by decide)
    intro hK
    refine L_lib_29413.split hK 12 [4, 6, 8, 10, 17, 19, 21] [8, 10, 17, 19, 21] [4, 6] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6] [0, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 14 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21] [0, 1, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21] [4, 5, 6, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6] [0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 14 [4, 5, 6, 15] [5, 15] [4, 6] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 6] [0, 1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 5 [0, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0] [7, 8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 11, 15] [1, 4, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 5 [7, 8, 9, 10, 12, 17, 18, 19, 20, 21] [8, 19] [7, 9, 10, 12, 17, 18, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 5, 8, 15, 19] [0, 1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 5 [7, 9, 10, 12, 17, 18, 20, 21] [9, 20] [7, 10, 12, 17, 18, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 9, 11, 15, 20] [1, 4, 6, 7, 8, 10, 12, 13, 14, 16, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 5 [7, 10, 12, 17, 18, 21] [10, 21] [7, 12, 17, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 10, 13, 15, 21] [0, 4, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 20] (by decide)
    intro hK
    refine L_lib_29413.split hK 5 [7, 12, 17, 18] [12] [7, 17, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 5, 12, 15] [0, 1, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 5 [7, 17, 18] [17] [7, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 5, 8, 15, 17, 19] [0, 1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 5 [7, 18] [18] [7] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 9, 11, 15, 18, 20] [1, 4, 6, 7, 8, 10, 12, 13, 14, 16, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [0, 4, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0] [4, 8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 11, 15, 16] [1, 4, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [4, 8, 9, 10, 12, 17, 18, 19, 20, 21] [8, 19] [4, 9, 10, 12, 17, 18, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 5, 8, 15, 16, 19] [0, 1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [4, 9, 10, 12, 17, 18, 20, 21] [9, 20] [4, 10, 12, 17, 18, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 9, 11, 15, 16, 20] [1, 4, 6, 7, 8, 10, 12, 13, 14, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [4, 10, 12, 17, 18, 21] [10, 21] [4, 12, 17, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 10, 13, 15, 16, 21] [0, 4, 6, 7, 8, 9, 11, 12, 14, 17, 18, 19, 20] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [4, 12, 17, 18] [12] [4, 17, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 5, 12, 15, 16] [0, 1, 4, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [4, 17, 18] [17] [4, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 5, 8, 15, 16, 17, 19] [0, 1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 18, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [4, 18] [18] [4] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 9, 11, 15, 16, 18, 20] [1, 4, 6, 7, 8, 10, 12, 13, 14, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 12 [4, 6] [6] [4] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 16] [0, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 15 [0, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [0] [6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 3, 11, 15] [1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 15 [6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [6] [7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 6, 15] [0, 4, 5, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 15 [7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [7, 8, 9, 10, 12, 17, 18, 19, 20, 21] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 4, 5, 16] [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] (by decide)
    intro hK
    exact L_lib_29413.leaf M h hK [2, 3, 6, 15, 16] [0, 4, 5, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [5, 8, 15] [5] [8, 15] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29413.split hK 15 [0, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [0, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [6] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 4, 5, 6] [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 12 [4, 6, 8, 10, 17, 19, 21] [4] [6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [1, 2, 3, 6, 8, 10, 13, 15, 17, 19, 21] [0, 4, 5, 7, 9, 11, 12, 16, 18, 20] (by decide)
    intro hK
    refine L_lib_29413.split hK 12 [6, 8, 10, 17, 19, 21] [8, 10, 17, 19, 21] [6] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6] [0, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [0, 4, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0, 4] [8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 11, 16] [1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [8, 9, 10, 12, 17, 18, 19, 20, 21] [8, 10, 19, 21] [9, 12, 17, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [1, 2, 3, 4, 5, 8, 10, 13, 16, 19, 21] [0, 6, 7, 9, 11, 12, 15, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [9, 12, 17, 18, 20] [9, 20] [12, 17, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 9, 11, 16, 20] [1, 3, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [12, 17, 18] [12] [17, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 4, 5, 12, 16] [0, 1, 3, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 16 [17, 18] [17] [18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [1, 2, 3, 4, 5, 8, 10, 13, 16, 17, 19, 21] [0, 6, 7, 9, 11, 12, 15, 18, 20] (by decide)
    intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 9, 11, 16, 18, 20] [1, 3, 6, 7, 8, 10, 12, 13, 14, 15, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 6 [8, 15] [8] [15] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29413.split hK 18 [0, 2, 4, 6, 17, 20] [17] [0, 2, 4, 6, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13] [7, 16, 17, 18] (by decide)
    intro hK
    refine L_lib_29413.split hK 20 [2, 4, 6, 8, 17, 19] [17] [2, 4, 6, 8, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 19] [7, 9, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29413.split hK 7 [0, 2, 4, 6, 9, 17, 20] [17] [0, 2, 4, 6, 9, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13] [7, 16, 17] (by decide)
    intro hK
    refine L_lib_29413.split hK 9 [0, 2, 4, 6, 8, 17, 19] [17] [0, 2, 4, 6, 8, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 19] [7, 9, 16, 17, 18] (by decide)
    intro hK
    refine L_lib_29413.split hK 12 [4, 6, 8, 10, 17, 19, 21] [17] [4, 6, 8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [1, 2, 3, 4, 5, 6, 8, 10, 13, 19, 21] [0, 7, 9, 11, 12, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29413.split hK 0 [1, 2, 4, 6, 8, 10, 17, 19, 21] [17] [1, 2, 4, 6, 8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [1, 2, 3, 4, 5, 6, 8, 10, 13, 19, 21] [0, 7, 9, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29413.split hK 17 [3, 5, 15, 16] [3] [5, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29413.split hK 19 [3, 5, 7, 15, 16, 18] [5, 7, 15, 16, 18] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 6, 17] [5, 7, 8, 15, 16, 18, 19] (by decide)
      intro hK
      refine L_lib_29413.split hK 21 [3, 5, 7, 9, 15, 16, 18, 20] [5, 7, 9, 15, 16, 18, 20] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 6, 8, 19] [5, 7, 9, 10, 15, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 8 [3, 5, 7, 10, 15, 16, 18] [5, 7, 15, 16, 18] [3, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 6, 17] [5, 7, 8, 15, 16, 18] (by decide)
      intro hK
      refine L_lib_29413.split hK 10 [1, 3, 5, 7, 9, 15, 16, 18, 20] [5, 7, 9, 15, 16, 18, 20] [1, 3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 6, 8, 19] [5, 7, 9, 10, 15, 16, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29413.split hK 12 [4, 6, 8, 10, 19, 21] [8, 10, 19, 21] [4, 6] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6, 17] [0, 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 14 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21] [0, 1, 7, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21] [4, 5, 6, 8, 15, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6, 8, 19] [0, 1, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 14 [4, 5, 6, 8, 15, 19] [5, 15] [4, 6, 8, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 6, 8, 19] [0, 1, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 14 [4, 6, 8, 19] [8, 19] [4, 6] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6, 17] [0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 5 [0, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0] [7, 8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 11, 15] [1, 4, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 5 [7, 8, 9, 10, 12, 17, 18, 19, 20, 21] [8, 19] [7, 9, 10, 12, 17, 18, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 5, 8, 15, 19] [0, 1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 5 [7, 9, 10, 12, 17, 18, 20, 21] [9, 20] [7, 10, 12, 17, 18, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 9, 11, 15, 20] [1, 4, 6, 7, 8, 10, 12, 13, 14, 16, 17, 18, 19, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 5 [7, 10, 12, 17, 18, 21] [10, 21] [7, 12, 17, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 10, 13, 15, 21] [0, 4, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 20] (by decide)
      intro hK
      refine L_lib_29413.split hK 5 [7, 12, 17, 18] [12] [7, 17, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 5, 12, 15] [0, 1, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 5 [7, 17, 18] [17] [7, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 5, 15, 17] [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 5 [7, 18] [18] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 9, 11, 15, 18, 20] [1, 4, 6, 7, 8, 10, 12, 13, 14, 16, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [0, 4, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0] [4, 8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 11, 15, 16] [1, 4, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [4, 8, 9, 10, 12, 17, 18, 19, 20, 21] [8, 19] [4, 9, 10, 12, 17, 18, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 5, 8, 15, 16, 19] [0, 1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [4, 9, 10, 12, 17, 18, 20, 21] [9, 20] [4, 10, 12, 17, 18, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 9, 11, 15, 16, 20] [1, 4, 6, 7, 8, 10, 12, 13, 14, 17, 18, 19, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [4, 10, 12, 17, 18, 21] [10, 21] [4, 12, 17, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 10, 13, 15, 16, 21] [0, 4, 6, 7, 8, 9, 11, 12, 14, 17, 18, 19, 20] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [4, 12, 17, 18] [12] [4, 17, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 5, 12, 15, 16] [0, 1, 4, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [4, 17, 18] [17] [4, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 5, 15, 16, 17] [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [4, 18] [18] [4] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 3, 5, 9, 11, 15, 16, 18, 20] [1, 4, 6, 7, 8, 10, 12, 13, 14, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 12 [4, 6] [6] [4] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 16] [0, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 15 [0, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [0] [6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 3, 11, 15] [1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 15 [6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [6, 8, 19] [7, 9, 10, 12, 16, 17, 18, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 6, 8, 15, 19] [0, 4, 5, 7, 9, 10, 11, 12, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 15 [7, 9, 10, 12, 16, 17, 18, 20, 21] [7, 9, 10, 12, 17, 18, 20, 21] [16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 4, 5, 16] [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] (by decide)
      intro hK
      exact L_lib_29413.leaf M h hK [2, 3, 6, 8, 15, 16, 19] [0, 4, 5, 7, 9, 10, 11, 12, 17, 18, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 17 [5, 15, 16] [5] [15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29413.split hK 12 [4, 6, 8, 10, 19, 21] [8, 10, 19, 21] [4, 6] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6, 17] [0, 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 15 [0, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [0, 7, 8, 9, 10, 12, 16, 18, 19, 20, 21] [6, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 4, 5, 6, 17] [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 15 [6, 17] [17] [6] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [1, 2, 3, 8, 10, 13, 15, 17, 19, 21] [0, 4, 5, 6, 7, 9, 11, 12, 16, 18, 20] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [0, 4, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0, 4] [8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 11, 16] [1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [8, 9, 10, 12, 17, 18, 19, 20, 21] [8, 10, 19, 21] [9, 12, 17, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 8, 10, 13, 15, 16, 19, 21] [0, 4, 6, 7, 9, 11, 12, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [9, 12, 17, 18, 20] [9, 20] [12, 17, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 9, 11, 16, 20] [1, 3, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [12, 17, 18] [12] [17, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 4, 5, 12, 16] [0, 1, 3, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [17, 18] [17] [18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 5, 15, 16, 17] [0, 4, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20, 21] (by decide)
      intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 9, 11, 16, 18, 20] [1, 3, 6, 7, 8, 10, 12, 13, 14, 15, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 17 [15, 16] [15] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29413.split hK 3 [0, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [0, 7, 8, 9, 10, 12, 16, 18, 19, 20, 21] [5, 6, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 4, 5, 6, 15, 17] [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 3 [5, 6, 17] [5] [6, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 4, 6, 15, 17] [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 12 [4, 6, 8, 10, 19, 21] [8, 10, 19, 21] [4, 6] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6, 15, 17] [0, 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [0, 4, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0, 4] [8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 11, 16] [1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [8, 9, 10, 12, 17, 18, 19, 20, 21] [8, 10, 19, 21] [9, 12, 17, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 8, 10, 13, 15, 16, 19, 21] [0, 4, 6, 7, 9, 11, 12, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [9, 12, 17, 18, 20] [9, 20] [12, 17, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 9, 11, 16, 20] [1, 3, 6, 7, 8, 10, 12, 13, 14, 17, 18, 19, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [12, 17, 18] [12] [17, 18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [2, 4, 5, 12, 16] [0, 1, 3, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29413.split hK 16 [17, 18] [17] [18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 8, 10, 13, 15, 16, 17, 19, 21] [0, 4, 6, 7, 9, 11, 12, 18, 20] (by decide)
      intro hK
      exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 9, 11, 16, 18, 20] [1, 3, 6, 7, 8, 10, 12, 13, 14, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 5 [0, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0, 7, 8, 9, 10, 12, 18, 19, 20, 21] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [2, 4, 6, 16, 17] [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29413.split hK 12 [4, 6, 8, 10, 19, 21] [4, 6] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29413.leaf M h hK [1, 2, 3, 5, 8, 10, 13, 15, 17, 19, 21] [0, 4, 6, 7, 9, 11, 12, 16, 18, 20] (by decide)
    intro hK
    exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6, 16, 17] [0, 7, 8, 9, 10, 11, 12, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 3 [0, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [0, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21] [5, 6] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 5, 6, 15] [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 3 [5, 6] [5] [6] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 6, 15] [0, 1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 12 [4, 6, 8, 10, 17, 19, 21] [4] [6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 6, 8, 10, 13, 17, 19, 21] [0, 4, 5, 7, 9, 11, 12, 15, 16, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 12 [6, 8, 10, 17, 19, 21] [8, 10, 17, 19, 21] [6] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 3, 4, 5, 6, 15] [0, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 16 [0, 4, 8, 9, 10, 12, 17, 18, 19, 20, 21] [0, 4] [8, 9, 10, 12, 17, 18, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 11, 16] [1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 16 [8, 9, 10, 12, 17, 18, 19, 20, 21] [8, 10, 19, 21] [9, 12, 17, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 4, 5, 8, 10, 13, 16, 19, 21] [0, 6, 7, 9, 11, 12, 17, 18, 20] (by decide)
  intro hK
  refine L_lib_29413.split hK 16 [9, 12, 17, 18, 20] [9, 20] [12, 17, 18] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 9, 11, 16, 20] [1, 3, 6, 7, 8, 10, 12, 13, 14, 17, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 16 [12, 17, 18] [12] [17, 18] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [2, 4, 5, 12, 16] [0, 1, 3, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29413.split hK 16 [17, 18] [17] [18] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29413.leaf M h hK [1, 2, 3, 4, 5, 8, 10, 13, 16, 17, 19, 21] [0, 6, 7, 9, 11, 12, 18, 20] (by decide)
  intro hK
  exact L_lib_29413.leaf M h hK [0, 2, 4, 5, 9, 11, 16, 18, 20] [1, 3, 6, 7, 8, 10, 12, 13, 14, 17, 19, 21] (by decide)
