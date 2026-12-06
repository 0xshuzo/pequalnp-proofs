import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29334

def Nl : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [6, 18], [7, 19], [8, 20], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 24 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 24) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 24 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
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

def Y0 (v : ℕ) : List ℕ := (List.range 24).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 24).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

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
  X.all (fun v => (decide (v < 24) && (Nl.getD v []).any (fun w => X.contains w)) ||
    K.any (fun f => f.1 == v && f.2.all (fun w => X.contains w)))

theorem cl_ok (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (X : List ℕ)
    (hc : cl K X = true) : ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  have := List.all_eq_true.1 hc v hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem, List.all_eq_true, beq_iff_eq] at this
  rcases this with ⟨hv24, w, hwN, hwX⟩ | ⟨f, hf, rfl, hsub⟩
  · exact ⟨w, hwX, (h v hv24).1 w hwN⟩
  · obtain ⟨w, hwY, hwM⟩ := hK f hf
    exact ⟨w, hsub w hwY, hwM⟩

def chk (K : List (ℕ × List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 0 && B.contains 17 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 17 ∧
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
  have hp : ∀ i, f^[i] 0 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 17 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 0, fun i => g^[i] 17, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_29334

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_29334 : (
  let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [6, 18], [7, 19], [8, 20], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  have hK := L_lib_29334.init M h
  refine L_lib_29334.split hK 16 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23] [1, 3, 6, 8, 10, 11, 13, 14, 17, 19, 21, 23] [0, 2, 7, 9, 12, 15, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 12, 15, 18, 20, 22] [1, 3, 6, 8, 10, 11, 13, 14, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 16 [0, 2, 7, 9, 12, 15, 18, 20, 22] [15] [0, 2, 7, 9, 12, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 14, 18, 20, 22] [1, 3, 6, 8, 10, 13, 15, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 16 [0, 2, 7, 9, 12, 18, 20, 22] [12] [0, 2, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 14, 15, 18, 20, 22] [1, 3, 6, 8, 10, 12, 13, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [2, 4, 6, 8, 10, 11, 14, 15, 17, 19, 21] [3, 5, 7, 9, 12, 13, 16, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 12, 13, 16, 18, 20, 22] [2, 4, 6, 8, 10, 11, 14, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [3, 5, 7, 9, 12, 13, 16, 18, 20, 22] [12] [3, 5, 7, 9, 13, 16, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 13, 14, 16, 18, 20, 22] [2, 4, 6, 8, 10, 12, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 12 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [0, 3, 5, 7, 9, 11, 15, 16, 18, 20, 22] [4, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 3, 5, 7, 9, 11, 12, 15, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 12 [4, 6, 8, 10, 13, 14, 17, 19, 21, 23] [13, 14] [4, 6, 8, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 3, 5, 7, 9, 12, 13, 14, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 11, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 15 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23] [0, 2, 5, 7, 9, 11, 14, 16, 18, 20, 22] [1, 6, 8, 10, 12, 13, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 5, 7, 9, 11, 14, 15, 16, 18, 20, 22] [1, 3, 4, 6, 8, 10, 13, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 15 [1, 6, 8, 10, 12, 13, 17, 19, 21, 23] [12] [1, 6, 8, 10, 13, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 9, 11, 12, 14, 15, 20, 22] [1, 3, 4, 5, 6, 7, 8, 10, 13, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23] [1, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23] [0, 2, 5, 7, 9, 12, 14, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 12, 14, 16, 18, 20, 22] [1, 3, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 3 [0, 2, 5, 7, 9, 12, 14, 18, 20, 22] [14] [0, 2, 5, 7, 9, 12, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 12, 15, 16, 18, 20, 22] [1, 3, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 3 [0, 2, 5, 7, 9, 12, 18, 20, 22] [12] [0, 2, 5, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 14, 16, 18, 20, 22] [1, 3, 6, 8, 10, 12, 13, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [3, 5, 7, 9, 13, 16, 18, 20, 22] [16] [3, 5, 7, 9, 13, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 11, 14, 18, 20, 22] [4, 6, 8, 10, 15, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [1, 4, 6, 8, 10, 12, 17, 19, 21, 23] [0, 5, 7, 9, 11, 14, 15, 16, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 11, 14, 16, 18, 20, 22] [1, 4, 6, 8, 10, 12, 13, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [0, 5, 7, 9, 11, 14, 15, 16, 18, 20, 22] [15] [0, 5, 7, 9, 11, 14, 16, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 11, 12, 14, 16, 18, 20, 22] [1, 4, 6, 8, 10, 13, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [0, 5, 7, 9, 11, 14, 16, 18, 20, 22] [14] [0, 5, 7, 9, 11, 16, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 12, 15, 16, 18, 20, 22] [1, 4, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [0, 5, 7, 9, 11, 16, 18, 20, 22] [16] [0, 5, 7, 9, 11, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 11, 15, 18, 20, 22] [1, 4, 6, 8, 10, 13, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [0, 5, 7, 9, 11, 18, 20, 22] [5] [0, 7, 9, 11, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 7, 9, 11, 14, 16, 18, 20, 22] [1, 5, 6, 8, 10, 13, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [0, 7, 9, 11, 18, 20, 22] [11] [0, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22] [1, 4, 6, 8, 10, 11, 13, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [3, 5, 7, 9, 13, 18, 20, 22] [3] [5, 7, 9, 13, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 11, 13, 18, 20, 22] [2, 3, 4, 6, 8, 10, 12, 14, 15, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 10 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [2, 3, 5, 6, 8, 12, 14, 16, 17, 19, 21] [1, 4, 7, 9, 11, 13, 15, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 11, 13, 18, 20, 22, 23] [2, 3, 5, 6, 8, 10, 12, 14, 16, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 10 [1, 4, 7, 9, 11, 13, 15, 18, 20, 22] [4, 11, 15] [1, 7, 9, 13, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 12, 13, 16, 18, 20, 22, 23] [2, 4, 6, 8, 10, 11, 14, 15, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 15 [1, 6, 8, 10, 13, 17, 19, 21, 23] [23] [1, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 11, 14, 15, 23] [1, 3, 5, 6, 7, 9, 10, 12, 13, 16, 17, 18, 20, 21, 22] (by decide)
  intro hK
  refine L_lib_29334.split hK 1 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [4, 6, 8, 10, 11, 15, 17, 19, 21, 23] [0, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 12, 13, 14, 16, 18, 20, 22] [1, 4, 6, 8, 10, 11, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 1 [0, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22] [5, 14] [0, 3, 7, 9, 12, 16, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 7, 9, 11, 15, 16, 18, 20, 22] [1, 4, 5, 6, 8, 10, 14, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 10 [1, 7, 9, 13, 18, 20, 22] [13] [1, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 12, 15, 16, 18, 20, 22] [2, 4, 6, 8, 10, 13, 14, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 1 [0, 3, 7, 9, 12, 16, 18, 20, 22] [12] [0, 3, 7, 9, 16, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 13, 14, 16, 18, 20, 22] [1, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [5, 7, 9, 13, 18, 20, 22] [13] [5, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 15, 16, 18, 20, 22] [2, 4, 6, 8, 10, 12, 13, 14, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [0, 7, 9, 18, 20, 22] [0] [7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 11, 13] [2, 4, 5, 7, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 3 [0, 2, 5, 7, 9, 18, 20, 22] [0, 2] [5, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 11, 12, 13, 14] [4, 5, 7, 9, 10, 17, 18, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 16 [0, 2, 7, 9, 18, 20, 22] [0] [2, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 11, 13, 14, 16] [2, 4, 5, 6, 7, 9, 10, 15, 17, 18, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 15 [1, 6, 8, 10, 13, 17, 19, 21] [1, 13] [6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 11, 13, 15] [5, 7, 9, 10, 17, 18, 20, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 12 [4, 6, 8, 10, 17, 19, 21, 23] [4] [6, 8, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 4, 5, 7, 9, 12, 14, 16, 18, 20, 22] [1, 2, 6, 8, 10, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 1 [0, 3, 7, 9, 16, 18, 20, 22] [16] [0, 3, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 11, 13, 14, 15, 18, 20, 22] [1, 4, 6, 8, 10, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 4 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23] [0, 2, 7, 9, 11, 12, 14, 20, 22] [1, 3, 6, 8, 10, 13, 15, 16, 18, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 12, 14, 20, 22] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 15, 16, 18, 19, 21, 23] [15] [1, 3, 6, 8, 10, 13, 16, 18, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 20, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 18, 19, 21, 23] [18] [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 14, 18, 20, 22] [1, 3, 5, 6, 8, 10, 11, 13, 16, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [3, 5, 7, 9, 15, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 3, 5, 7, 9, 15, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 11, 13, 14, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 0 [1, 2, 4, 6, 8, 10, 13, 14, 17, 19, 21, 23] [4] [1, 2, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 3, 4, 5, 7, 9, 16, 18, 20, 22] [1, 2, 6, 8, 10, 11, 13, 14, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 14, 17, 19, 21, 23] [14] [1, 2, 6, 8, 10, 13, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 3, 5, 7, 9, 14, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 2 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23] [0, 5, 7, 9, 12, 16, 18, 20, 22] [1, 3, 4, 6, 8, 10, 11, 13, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 5, 7, 9, 12, 16, 18, 20, 22] [1, 3, 4, 6, 8, 10, 13, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 2 [1, 3, 4, 6, 8, 10, 11, 13, 17, 19, 21, 23] [11, 23] [1, 3, 4, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 11, 12, 23] [1, 3, 4, 6, 7, 9, 10, 13, 14, 17, 18, 20, 21, 22] (by decide)
  intro hK
  refine L_lib_29334.split hK 21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23] [2, 3, 5, 6, 8, 14, 16, 17, 19] [0, 1, 4, 7, 11, 12, 13, 15, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 11, 13, 18, 20, 22, 23] [2, 3, 5, 6, 8, 14, 16, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 21 [0, 1, 4, 7, 11, 12, 13, 15, 18, 20, 22, 23] [4, 12, 15] [0, 1, 7, 11, 13, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 14, 16, 18, 20, 22] [2, 4, 6, 8, 12, 15, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 21 [0, 1, 7, 11, 13, 18, 20, 22, 23] [11] [0, 1, 7, 13, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 12, 13, 15, 16, 18, 20, 22] [2, 4, 6, 8, 11, 14, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 21 [0, 1, 7, 13, 18, 20, 22, 23] [13] [0, 1, 7, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 14, 16, 18, 20, 22] [2, 4, 6, 8, 13, 15, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23] [2, 4, 6, 12, 13, 14, 17, 19] [0, 1, 3, 5, 7, 10, 11, 15, 16, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 15, 16, 18, 20, 22, 23] [2, 4, 6, 8, 12, 13, 14, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 8 [0, 1, 3, 5, 7, 10, 11, 15, 16, 18, 20, 22, 23] [15] [0, 1, 3, 5, 7, 10, 11, 16, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 9, 10, 11, 14, 16, 18, 20, 21] [4, 6, 8, 15, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 8 [0, 1, 3, 5, 7, 10, 11, 16, 18, 20, 22, 23] [11] [0, 1, 3, 5, 7, 10, 16, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 12, 13, 16, 18, 20, 21, 22] [2, 4, 6, 8, 11, 14, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 19 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23] [2, 4, 6, 14, 15, 16, 17] [0, 1, 3, 5, 9, 10, 11, 12, 13, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 5, 7, 9, 11, 12, 13, 18, 20, 21, 22] [2, 4, 6, 14, 15, 16, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 19 [0, 1, 3, 5, 9, 10, 11, 12, 13, 18, 20, 21, 22, 23] [12] [0, 1, 3, 5, 9, 10, 11, 13, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 8, 10, 11, 13, 16, 18, 20, 21, 22] [2, 4, 6, 12, 15, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 19 [0, 1, 3, 5, 9, 10, 11, 13, 18, 20, 21, 22, 23] [11] [0, 1, 3, 5, 9, 10, 13, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 8, 10, 12, 13, 15, 16, 18, 20, 21, 22, 23] [2, 4, 6, 11, 14, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 19 [0, 1, 3, 5, 9, 10, 13, 18, 20, 21, 22, 23] [5] [0, 1, 3, 9, 10, 13, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 7, 9, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23] [4, 5, 6, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 19 [0, 1, 3, 9, 10, 13, 18, 20, 21, 22, 23] [13] [0, 1, 3, 9, 10, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 16, 18, 20, 21, 22] [2, 4, 6, 13, 15, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 6 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23] [2, 3, 4, 12, 15, 17] [0, 1, 5, 8, 9, 10, 11, 13, 14, 16, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 8, 9, 11, 13, 18, 19, 20, 22, 23] [2, 3, 4, 6, 12, 15, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 6 [0, 1, 5, 8, 9, 10, 11, 13, 14, 16, 18, 20, 21, 22, 23] [11] [0, 1, 5, 8, 9, 10, 13, 14, 16, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 8, 9, 12, 13, 14, 16, 18, 20, 21, 22] [2, 4, 6, 11, 15, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 6 [0, 1, 5, 8, 9, 10, 13, 14, 16, 18, 20, 21, 22, 23] [14] [0, 1, 5, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 8, 10, 12, 13, 16, 18, 21, 22, 23] [4, 6, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 6 [0, 1, 5, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [5] [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 7, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23] [4, 5, 6, 15, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 17 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23] [2, 4, 12, 14, 15] [0, 1, 3, 7, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20, 23] [2, 4, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 17 [0, 1, 3, 7, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23] [11] [0, 1, 3, 7, 8, 9, 10, 13, 16, 18, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 20, 21, 22] [2, 4, 11, 15, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 17 [0, 1, 3, 7, 8, 9, 10, 13, 16, 18, 19, 20, 21, 22, 23] [3] [0, 1, 7, 8, 9, 10, 13, 16, 18, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 5, 6, 7, 9, 11, 12, 13, 16, 18, 20, 22, 23] [3, 4, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 13, 16, 18, 19, 20, 21, 22, 23] [13] [0, 1, 7, 8, 9, 10, 16, 18, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 21, 22] [2, 4, 12, 13, 15, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23] [4, 15, 16, 17] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 8, 9, 10, 11, 12, 13, 18, 20, 22] [4, 5, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [7, 9, 18, 20, 22] [22] [7, 9, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 23 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18, 20] [22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 12, 13, 22] [2, 3, 5, 6, 7, 9, 10, 14, 16, 17, 18, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 7, 9, 18, 20, 22] [7, 18] [1, 9, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 13, 20, 22] [2, 3, 5, 6, 7, 8, 10, 12, 15, 16, 17, 18, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 16 [2, 7, 9, 18, 20, 22] [2] [7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 12, 15, 16] [1, 4, 5, 6, 7, 8, 10, 13, 14, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 7, 18, 20, 22, 23] [7, 18] [0, 1, 20, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 13, 20, 22, 23] [2, 3, 5, 6, 7, 8, 14, 16, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [1, 3, 13, 16] [6, 8, 10, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 3, 5, 7, 10, 16, 18, 20, 22, 23] [5, 18, 20] [0, 1, 3, 7, 10, 16, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 12, 13, 22] [4, 5, 6, 8, 15, 17, 18, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 3, 7, 10, 16, 22, 23] [3] [0, 1, 7, 10, 16, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 11, 13, 20, 21, 22, 23] [2, 3, 4, 6, 8, 14, 17, 18, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [1, 3, 4, 6, 8, 10, 13, 17, 19, 21] [1, 13] [3, 4, 6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 11, 13] [4, 6, 7, 9, 10, 14, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [2, 3, 4, 5, 7, 8, 14, 17, 18, 19, 20, 21] [0, 1, 6, 11, 12, 13, 15, 16, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 10, 12, 13, 22] [2, 3, 4, 5, 7, 8, 9, 14, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 6, 11, 12, 13, 15, 16, 23] [0, 1, 11, 12, 13, 16] [6, 15, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20] [2, 4, 6, 8, 10, 15, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [6, 15, 23] [15] [6, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 7, 9, 11, 13, 15, 18, 20] [6, 8, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 8, 10, 19, 21, 23] [8, 10, 21] [6, 19, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 21, 22] [1, 3, 5, 6, 7, 9, 11, 13, 16, 17, 19, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21, 23] [23] [1, 2, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 23] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 1, 2, 3, 5, 11, 12, 13, 14, 16, 18] [4, 6, 9, 10, 15, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 16, 18] [6, 8, 9, 10, 17, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [4, 6, 9, 10, 15, 17, 19, 21, 22, 23] [4, 17, 19] [6, 9, 10, 15, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 8, 9, 10, 12, 13, 20, 21, 22, 23] [2, 3, 4, 5, 7, 11, 14, 16, 17, 18, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [6, 9, 10, 15, 21, 22, 23] [15] [6, 9, 10, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 11, 13, 15, 18] [6, 8, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23] [0, 1, 3, 12, 13, 14] [2, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 12, 13, 14, 16] [4, 6, 8, 9, 10, 15, 17, 18, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [2, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23] [2, 11] [7, 8, 9, 10, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 11, 14, 15, 16] [1, 6, 8, 10, 12, 13, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 3, 5, 7, 11, 13, 14, 16, 18] [1, 4, 6, 10, 12, 15, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 11, 13, 14, 16, 18, 20] [6, 8, 9, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 4, 6, 10, 12, 15, 17, 19, 21, 22, 23] [4, 6, 17, 19] [1, 10, 12, 15, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 10, 12, 13, 22, 23] [3, 4, 6, 7, 14, 17, 18, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 10, 12, 15, 21, 22, 23] [12, 15] [1, 10, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 11, 12, 15, 18, 20] [6, 8, 9, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [6, 23] [6] [23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 16, 18, 20, 21, 22, 23] [6, 8, 9, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 19, 23] [6, 19] [23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 9, 20, 22] [1, 20, 22] [9] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 8 [0, 1, 3, 5, 7, 10, 16, 18, 20, 22, 23] [3, 16] [0, 1, 5, 7, 10, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 5, 7, 9, 10, 12, 13, 18, 20, 23] [3, 4, 6, 8, 14, 16, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 19 [0, 1, 3, 9, 10, 18, 20, 21, 22, 23] [3] [0, 1, 9, 10, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 10, 12, 13, 18, 20, 21] [3, 4, 6, 16, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 5 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23] [0, 2, 3, 12, 14] [1, 7, 8, 9, 10, 11, 13, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 12, 14, 15, 16] [1, 4, 6, 7, 9, 10, 13, 17, 18, 19, 20, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [7, 9, 18, 20] [18] [7, 9, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 16 [2, 7, 9, 18, 20, 22] [2, 7, 9, 20, 22] [18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 7, 9, 11, 15, 16, 20, 22] [1, 4, 6, 8, 10, 13, 14, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [9, 20, 22] [5, 7, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 9, 11, 15, 20, 22] [1, 4, 6, 7, 8, 10, 13, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 23 [5, 7, 9, 18, 20, 22] [5] [7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 7, 9, 11, 13, 15, 16, 18, 20, 22] [4, 5, 6, 8, 10, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [1, 7, 8, 9, 10, 11, 13, 19, 20, 21, 22, 23] [7, 9, 11, 20, 22] [1, 8, 10, 13, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 12, 15, 20, 22] [1, 3, 6, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [6] [8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 7, 9, 12, 14, 15, 20, 22] [1, 3, 5, 8, 10, 13, 16, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6] [8, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 7, 9, 12, 18, 20, 22] [1, 2, 3, 4, 5, 8, 10, 11, 13, 14, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 5, 7, 10, 18, 20, 22, 23] [5] [0, 1, 7, 10, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 7, 9, 12, 13, 16, 18, 20, 21, 22, 23] [2, 4, 5, 6, 8, 15, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [1, 3, 4, 6, 8, 10, 13, 17, 19, 21] [1, 13] [3, 4, 6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 11, 13] [4, 6, 7, 9, 10, 14, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [16] [1, 3, 6, 8, 10, 13, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 19, 21, 23] [6] [1, 3, 8, 10, 13, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 7, 9, 12, 14, 18, 20, 22] [1, 3, 5, 8, 10, 13, 15, 16, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21, 23] [6] [1, 2, 8, 10, 13, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 7, 9, 18, 20, 22] [1, 3, 5, 8, 10, 13, 16, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [2, 4, 6, 7, 9, 12, 14, 17, 18, 20] [1, 3, 5, 8, 11, 13, 15, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 15, 16, 19, 21, 23] [2, 4, 6, 7, 9, 12, 14, 17, 18, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 16, 18, 19, 20, 21, 22, 23] [16] [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 8, 10, 12, 15, 18, 19, 20, 21, 22] [4, 16, 17] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [6, 7, 17, 18, 20] [0, 1, 2, 3, 4, 5, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 12, 13, 19, 21, 22, 23] [6, 7, 9, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [6, 7, 17, 18] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 13, 14, 19, 21, 22, 23] [6, 7, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [6, 17, 18] [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 5, 8, 10, 12, 13, 14, 15, 16, 19, 21, 22, 23] [6, 7, 17, 18] (by decide)
    intro hK
    refine L_lib_29334.split hK 15 [8, 10, 17, 19, 21] [8, 19, 21] [10, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 5 [1, 8, 10, 13, 19, 21, 23] [1, 10, 13, 23] [8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 11, 12, 15, 19, 20, 21, 22] [1, 3, 4, 5, 10, 13, 14, 17, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 7, 18, 20, 22, 23] [0, 23] [1, 7, 18, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 12, 15, 19, 21, 23] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 8, 11, 13, 15, 16, 19, 21, 23] [1, 3, 5, 13, 16] [8, 11, 15, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1] [0, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 7, 8, 9, 12, 15, 18, 19, 21, 22, 23] [1, 3, 4, 13, 14, 16, 17] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [16] [0, 1, 8, 9, 10, 13, 18, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 11, 14, 15, 19, 21] [4, 6, 16, 17] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] [4] [0, 1, 2, 3, 5, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 8, 10, 12, 14, 16, 19, 21, 22] [4, 6, 7, 9, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] [3, 4] [0, 1, 2, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 12, 15, 19, 21, 22] [3, 4, 6, 7, 17, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 19, 21, 23] [1, 3, 13, 23] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 10 [1, 7, 9, 18, 20, 22] [7, 9, 18, 20] [1, 22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 4 [1, 3, 13, 23] [23] [1, 3, 13] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 23 [7, 9, 18, 20, 22] [7, 9, 18, 20] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [8, 11, 15, 19, 21, 23] [11, 15, 23] [8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [8, 10, 19, 21] [10] [8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 7, 18, 20, 22] [22] [1, 7, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 13, 15, 18, 20, 23] [6, 8, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 1, 2, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] [0, 2, 5, 10, 11, 12, 13, 14, 15, 16] [1, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [1, 19, 21, 22, 23] [1, 23] [19, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 23] [4, 6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] [0, 2, 3, 4, 5, 10, 11, 12, 13, 15, 16, 23] [1, 9, 14, 19, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [1, 9, 14, 19, 21, 22] [1, 14] [9, 19, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 5, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] [1, 3, 5, 13, 14, 16, 23] [0, 2, 8, 11, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 8, 11, 12, 15, 19, 21] [11] [0, 2, 8, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 19, 21, 22] [1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 8, 12, 15, 19, 21] [12] [0, 2, 8, 15, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 0 [1, 2, 8, 10, 13, 17, 19, 21, 23] [23] [1, 2, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 23] [1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23] [0, 2, 3, 5, 11, 12, 14, 16, 23] [1, 4, 8, 9, 10, 13, 15, 17, 19, 20, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 11, 12, 14, 16, 18, 23] [4, 6, 7, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [1, 4, 8, 9, 10, 13, 15, 17, 19, 20, 21, 22] [1, 4, 13] [8, 9, 10, 15, 17, 19, 20, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 11, 13, 14, 18] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [19, 21, 22] [19] [21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 4 [8, 19, 21] [8, 21] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 15, 21] [1, 3, 5, 6, 7, 12, 13, 16, 17, 19, 20] (by decide)
        intro hK
        refine L_lib_29334.split hK 5 [8, 19, 21] [8, 21] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 12, 14, 19, 20, 22] [1, 3, 5, 8, 10, 13, 15, 16, 17, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 7 [9, 19, 21, 22] [21] [9, 19, 22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 15, 19, 22] [1, 3, 5, 7, 10, 12, 13, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 18 [8, 9, 10, 15, 17, 19, 20, 21, 22] [8, 9, 15, 21, 22] [10, 17, 19, 20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 9, 12, 13, 15, 16, 18, 21, 22, 23] [2, 4, 6, 7, 11, 14, 17, 19, 20] (by decide)
        intro hK
        refine L_lib_29334.split hK 18 [10, 17, 19, 20] [10, 17] [19, 20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 15, 19, 20, 22] [1, 3, 5, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [0, 9, 18, 20, 22] [1, 10, 21, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 15, 18, 19, 20, 22] [1, 3, 5, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 15 [8, 19, 21] [8] [19, 21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 7, 8, 9, 12, 15, 22] [1, 3, 4, 5, 6, 10, 13, 17, 18, 19, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [1, 10, 21, 23] [10, 23] [1, 21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 10, 12, 14, 15, 19, 22, 23] [1, 3, 5, 7, 8, 11, 13, 16, 17, 18, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 18, 20, 21, 22, 23] [1, 8, 10, 13, 21, 23] [0, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 14, 18, 19, 20, 22] [1, 3, 5, 6, 8, 10, 13, 16, 17, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 6 [0, 9, 18, 20, 22] [18] [0, 9, 20, 22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 23] [4, 6, 17, 18] (by decide)
        intro hK
        refine L_lib_29334.split hK 17 [0, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [7, 8, 10, 18, 19, 21, 23] [0, 9, 20, 22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 6, 9, 11, 14, 20, 22] [1, 3, 7, 8, 10, 12, 13, 15, 16, 17, 18, 19, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [21] [8, 10, 17, 19, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 9, 11, 12, 21, 22] [1, 2, 3, 5, 7, 10, 14, 16, 17, 18, 19, 20, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 12 [8, 10, 17, 19, 23] [8] [10, 17, 19, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 8, 9, 12, 22] [1, 2, 4, 5, 7, 10, 15, 17, 18, 19, 20, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [8, 10, 21] [3, 4, 6, 17, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 10, 12, 21, 22] [1, 3, 4, 6, 7, 13, 17, 19, 20, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 2 [3, 4, 6, 17, 19] [6] [3, 4, 17, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 12, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 15, 16, 17, 18, 19, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 8 [0, 1, 7, 10, 18, 20, 22, 23] [0, 22] [1, 7, 10, 18, 20, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 11, 14, 19, 22] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [1, 21] [21] [1] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 16, 17, 18, 20, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 15 [19, 21] [21] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 10, 11, 14, 15, 20, 21] [1, 3, 4, 6, 12, 13, 16, 17, 18, 19, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 22 [8, 19, 21] [8, 21] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 10, 12, 14, 15, 19, 23] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 18 [19, 20] [20] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 18, 20, 21, 23] [6, 7, 9, 17, 19, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 23 [7, 9, 18, 20, 22] [7, 9, 18, 20] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 13, 14, 15, 19] [6, 7, 9, 10, 17, 18, 20, 21, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14, 16, 18, 19] [6, 7, 8, 10, 17, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 8, 15, 19, 21] [2, 8, 15, 19] [0, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 22, 23] [2, 4, 6, 8, 9, 15, 17, 19] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [21, 22] [22] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 9 [0, 21] [21] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 10, 11, 14, 16, 18, 20, 22] [6, 8, 9, 17, 19, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 4 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 19] [1, 3, 5, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 22 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 10, 11, 12, 13, 21] [6, 8, 9, 17, 18, 19, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 21 [1, 7, 18, 20] [7, 18, 20] [1] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 23] [2, 4, 6, 8, 9, 14, 15, 17, 19, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 12, 14, 19, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 7, 18, 20] [7, 18, 20] [1] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 15 [10, 17] [10] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 21 [0, 1, 7, 18, 20, 22, 23] [1, 7, 18, 20] [0, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 9, 10, 12, 15, 22, 23] [1, 3, 4, 5, 7, 8, 11, 13, 16, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 22, 23] [23] [0, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 9, 10, 12, 14, 15, 22] [1, 3, 4, 6, 8, 13, 16, 17, 18, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [1, 8, 10, 13, 19, 21, 23] [1, 13, 23] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 11, 14, 15, 21] [1, 3, 4, 5, 12, 13, 16, 17, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 8, 11, 13, 15, 16, 19, 21, 23] [1, 3, 5, 13, 16, 19] [8, 11, 15, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 11, 14, 15, 21, 23] [1, 3, 5, 6, 7, 9, 12, 13, 16, 17, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [8, 11, 15, 21, 23] [8, 21] [11, 15, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 12, 13, 15, 23] [4, 5, 6, 8, 9, 14, 16, 17, 18, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [11, 15, 23] [23] [11, 15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 10, 11, 15, 21] [1, 3, 4, 6, 7, 9, 12, 13, 17, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 19, 21, 23] [8, 10, 19, 21] [1, 3, 13, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 7, 9, 18, 20, 22] [7, 9, 18, 20] [1, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 13, 23] [23] [1, 3, 13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 22] [0] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [11, 15] [15] [11] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20, 23] [2, 4, 6, 8, 14, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 23 [7, 9, 18, 20, 22] [7, 9, 18, 20] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 19, 21, 23] [1, 3, 13, 23] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 10 [1, 7, 9, 18, 20, 22] [7, 9, 18, 20] [1, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 13, 23] [23] [1, 3, 13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 23 [7, 9, 18, 20, 22] [7, 9, 18, 20] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 8, 11, 13, 15, 16, 19, 21, 23] [1, 3, 5, 11, 13, 15, 16, 23] [8, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 10, 19, 21] [10] [8, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [1, 8, 10, 13, 19, 21, 23] [1, 10, 13, 23] [8, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 11, 14, 15, 18, 19, 20, 21, 22] [1, 3, 5, 10, 13, 16, 17, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 7, 18, 20, 22, 23] [0] [1, 7, 18, 20, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 11, 12, 14, 15, 19, 21] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 7, 18, 20, 22, 23] [22] [1, 7, 18, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 13, 15, 18, 20, 23] [6, 8, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] [0, 2, 3, 4, 5, 10, 11, 12, 13, 15, 16, 23] [1, 9, 14, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 9, 14, 19, 21, 22] [1, 14] [9, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] [0, 2, 4, 5, 10, 11, 12, 13, 14, 15, 16] [1, 3, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 3, 19, 21, 22, 23] [1, 3, 23] [19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 23] [4, 6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 8, 10, 13, 17, 19, 21, 23] [23] [1, 2, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 23] [1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] [1, 3, 5, 13, 14, 16, 23] [0, 2, 4, 8, 11, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 2, 4, 8, 11, 12, 15, 19, 21] [4] [0, 2, 8, 11, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 8, 10, 12, 14, 16, 19, 21, 22] [4, 6, 7, 9, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 2, 8, 11, 12, 15, 19, 21] [11] [0, 2, 8, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 19, 21, 22] [1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 2, 8, 12, 15, 19, 21] [12] [0, 2, 8, 15, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23] [0, 2, 3, 5, 11, 12, 14, 16, 23] [1, 4, 8, 9, 10, 13, 15, 17, 19, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 11, 12, 14, 16, 18, 23] [4, 6, 7, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [1, 4, 8, 9, 10, 13, 15, 17, 19, 20, 21, 22] [1, 4, 13] [8, 9, 10, 15, 17, 19, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 11, 13, 14, 18] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [19, 21, 22] [19] [21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 4 [8, 19, 21] [8, 21] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 15, 21] [1, 3, 5, 6, 7, 12, 13, 16, 17, 19, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [8, 19, 21] [8, 21] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 12, 14, 19, 20, 22] [1, 3, 5, 8, 10, 13, 15, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [9, 19, 21, 22] [21] [9, 19, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 15, 19, 22] [1, 3, 5, 7, 10, 12, 13, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 9, 10, 15, 17, 19, 20, 21, 22] [8, 9, 15, 21, 22] [10, 17, 19, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 9, 12, 13, 15, 16, 18, 21, 22, 23] [2, 4, 6, 7, 11, 14, 17, 19, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [10, 17, 19, 20] [10, 17] [19, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 15, 19, 20, 22] [1, 3, 5, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [0, 9, 18, 20, 22] [1, 10, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 15, 18, 19, 20, 22] [1, 3, 5, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 8, 10, 13, 16, 21, 23] [0, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 14, 18, 19, 20, 22] [1, 3, 5, 6, 8, 10, 13, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 9, 18, 20, 22] [18] [0, 9, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 23] [4, 6, 17, 18] (by decide)
      intro hK
      refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1, 7, 8, 10, 18, 19, 21, 23] [0, 9, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 6, 9, 11, 14, 20, 22] [1, 3, 7, 8, 10, 12, 13, 15, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [21] [8, 10, 17, 19, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 9, 11, 12, 21, 22] [1, 2, 3, 5, 7, 10, 14, 16, 17, 18, 19, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 10, 17, 19, 23] [8] [10, 17, 19, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 8, 9, 12, 22] [1, 2, 4, 5, 7, 10, 15, 17, 18, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [8, 10, 21] [3, 4, 6, 17, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 10, 12, 21, 22] [1, 3, 4, 6, 7, 13, 17, 19, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 17, 19] [6] [3, 4, 17, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 12, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 15, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 1, 7, 10, 18, 20, 22, 23] [0, 22] [1, 7, 10, 18, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 11, 14, 19, 22] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 10, 21, 23] [21] [1, 10, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [8, 19, 21] [8, 21] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 10, 12, 14, 15, 19, 23] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [19, 20] [20] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 18, 20, 21, 23] [6, 7, 9, 17, 19, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [10, 17, 19, 23] [10] [17, 19, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 10, 11, 12] [1, 2, 4, 6, 7, 9, 13, 14, 16, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 7, 18, 20, 23] [7, 18] [1, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 10, 12, 13, 15, 16, 19, 22, 23] [5, 7, 8, 17, 18, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 8, 15, 19, 21] [15] [0, 2, 8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 8, 10, 11, 13, 14, 16, 18, 19, 21, 22, 23] [4, 6, 7, 9, 15, 17, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 8, 19, 21] [2] [0, 8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 0 [1, 2, 8, 10, 13, 17, 19, 21] [10, 21] [1, 2, 8, 13, 17, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 9, 10, 21] [1, 2, 4, 5, 7, 11, 12, 13, 14, 17, 18, 19, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 10, 23] [10, 23] [1] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 21 [1, 20, 23] [1, 20] [23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 10, 12, 14, 15, 19, 22, 23] [1, 3, 5, 7, 8, 11, 13, 16, 17, 18, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [10, 23] [10] [23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 10 [1, 7, 9, 18, 20, 22] [1, 7, 9, 18, 20] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 19, 23] [1, 3, 5, 7, 8, 9, 10, 13, 16, 17, 18, 20, 21] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 8, 11, 13, 18, 19, 21, 23] [6, 7, 9, 10, 17, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 23 [7, 9, 18, 20, 22] [7, 9, 18, 20] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 13, 14, 15, 19] [6, 7, 9, 10, 17, 18, 20, 21, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14, 16, 18, 19] [6, 7, 8, 10, 17, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 2, 8, 15, 19, 21] [2, 8, 15, 19] [0, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 22, 23] [2, 4, 6, 8, 9, 15, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [21, 22] [22] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 9 [0, 21] [21] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 10, 11, 14, 16, 18, 20, 22] [6, 8, 9, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 19] [1, 3, 5, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 10, 11, 12, 13, 21] [6, 8, 9, 17, 18, 19, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 1, 7, 10, 18, 20, 22, 23] [1, 10, 18, 20, 22, 23] [0, 7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 12, 14, 21] [1, 3, 5, 6, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 7] [7] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 7, 18, 20, 23] [7, 18, 20] [1, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 23] [23] [1] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 23] [2, 4, 6, 8, 9, 14, 15, 17, 19, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 12, 14, 19, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 18, 20, 22, 23] [1, 10, 18, 20, 22, 23] [0, 7] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 12, 14, 21] [1, 3, 5, 6, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 7] [7] [0] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 7, 18, 20, 23] [7, 18, 20] [1, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 23] [23] [1] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [5, 7, 9, 18, 20, 22] [18] [5, 7, 9, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 12, 13, 20, 22] [6, 8, 10, 17, 18, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 10 [1, 7, 9, 18, 20, 22] [18] [1, 7, 9, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 11, 12, 13, 20, 22, 23] [3, 4, 6, 8, 10, 15, 17, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 21 [0, 1, 7, 18, 20, 22, 23] [18] [0, 1, 7, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 10, 11, 12, 13, 20, 22, 23] [2, 3, 5, 6, 8, 15, 16, 17, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 8 [0, 1, 5, 7, 10, 18, 20, 22, 23] [18] [0, 1, 5, 7, 10, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 7, 9, 11, 13, 20, 21, 22, 23] [2, 3, 4, 6, 8, 14, 17, 18, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 18 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23] [0, 2, 3, 5, 11, 12, 14, 15, 16] [1, 4, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 11, 12, 14, 15, 16, 18] [1, 4, 6, 7, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 16, 18, 19, 20, 21, 22, 23] [16] [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 5, 6, 7, 9, 10, 11, 13, 20, 21, 22, 23] [2, 3, 4, 12, 14, 16, 17] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [7, 9, 20] [9] [7, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 23 [5, 7, 9, 20, 22] [5, 7, 20] [9, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 13, 22] [3, 4, 5, 6, 7, 8, 10, 14, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 7, 9, 20, 22] [7] [1, 9, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 13, 20, 22] [2, 3, 5, 6, 7, 8, 10, 12, 15, 16, 17, 18, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 7, 20, 22, 23] [7] [0, 1, 20, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 13, 20, 22, 23] [2, 3, 5, 6, 7, 8, 14, 16, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 5, 7, 10, 20, 22, 23] [5, 20] [0, 1, 7, 10, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 12, 13, 22] [4, 5, 6, 8, 15, 17, 18, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [1, 3, 13] [6, 8, 10, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 15] [6, 8, 9, 10, 17, 18, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 8, 10, 16, 19, 21, 23] [16] [6, 8, 10, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 14, 16] [1, 6, 8, 9, 10, 13, 17, 18, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [1, 3, 4, 6, 8, 10, 13, 17, 19, 21] [1, 13] [3, 4, 6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 11, 13] [4, 6, 7, 9, 10, 14, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [18] [0, 1, 9, 10, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 7, 8, 9, 10, 11, 13] [3, 5, 6, 14, 16, 17, 18, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [1, 4, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] [1, 4, 13] [8, 9, 10, 17, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 11, 13, 16, 18] [6, 7, 8, 9, 10, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 9, 10, 17, 19, 20, 21, 22, 23] [17] [8, 9, 10, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 6, 8, 9, 11, 12, 13, 19, 20, 21, 22, 23] [2, 4, 5, 14, 17, 18] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [1, 7, 8, 9, 10, 11, 13, 19, 20, 21, 22, 23] [1, 11, 13] [7, 8, 9, 10, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14] [6, 7, 9, 10, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21, 23] [23] [1, 2, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 23] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 3, 5, 7, 11, 12, 15, 16, 18, 22] [1, 4, 6, 10, 13, 14, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 11, 12, 15, 16, 18, 20, 22] [1, 4, 6, 8, 9, 10, 13, 14, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 4, 6, 10, 13, 14, 17, 19, 21, 23] [4, 6, 14, 17, 19] [1, 10, 13, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 11, 13, 21, 23] [4, 5, 6, 7, 14, 16, 17, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 8, 10, 19, 21, 23] [6, 8, 19] [10, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 12, 14, 19, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 10, 13, 21, 23] [13] [1, 10, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 11, 13, 14, 16, 18, 20] [6, 8, 9, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [8] [6, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 8, 9, 12, 22] [1, 2, 4, 5, 7, 10, 15, 17, 18, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [8] [3, 4, 6, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 11, 22] [1, 3, 4, 6, 7, 10, 13, 14, 16, 17, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [8, 19] [1, 2, 6, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 8, 9, 19, 22] [1, 2, 3, 5, 7, 10, 11, 12, 14, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 1, 2, 3, 5, 11, 12, 13, 14, 16, 18] [4, 6, 9, 10, 15, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 16, 18] [6, 8, 9, 10, 17, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [4, 6, 9, 10, 15, 17, 19, 21, 22, 23] [4, 6, 17, 19] [9, 10, 15, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 8, 9, 10, 11, 13, 20, 21, 23] [4, 6, 7, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [9, 10, 15, 21, 22, 23] [15, 22] [9, 10, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 12, 14, 15, 16, 18, 22] [1, 4, 6, 8, 9, 10, 13, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [2, 4, 6, 8, 9, 14, 15, 17, 19] [1, 3, 5, 7, 11, 12, 13, 16, 18, 20, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 23] [2, 4, 6, 8, 9, 14, 15, 17, 19, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [2, 4, 6, 8, 11, 14, 17, 19] [0, 1, 3, 5, 7, 12, 13, 15, 16, 18, 20, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 15, 16, 18, 20, 21, 23] [2, 4, 6, 8, 9, 11, 14, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 5, 7, 12, 13, 15, 16, 18, 20, 21, 23] [7, 18, 20] [0, 1, 3, 5, 12, 13, 15, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 12, 13, 19, 21, 22, 23] [6, 7, 9, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 5, 12, 13, 15, 16, 21, 23] [15] [0, 1, 3, 5, 12, 13, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 22, 23] [2, 4, 6, 8, 9, 15, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 21, 23] [23] [10, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 10 [1, 9, 20, 22] [1, 20, 22] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 10, 21, 23] [1, 23] [10, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 11, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 16, 18, 20, 21, 23] [1, 3, 5, 7, 11, 13, 16, 18, 20, 23] [12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 11, 13, 14, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [12, 21] [12] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [9, 10, 21, 23] [10, 23] [9, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 20, 22] [1, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 23] [23] [1] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 16 [2, 7, 9, 18, 20, 22] [2] [7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 12, 15, 16] [1, 4, 5, 6, 7, 8, 10, 13, 14, 17, 18, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [5, 7, 9, 20, 22] [5] [7, 9, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 7, 9, 11, 13, 15, 16, 18, 20, 22] [4, 5, 6, 8, 10, 17, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 8 [0, 1, 5, 7, 10, 20, 22, 23] [5] [0, 1, 7, 10, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 7, 9, 12, 13, 16, 18, 20, 21, 22, 23] [2, 4, 5, 6, 8, 15, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 2 [1, 3, 4, 6, 8, 10, 13, 17, 19, 21] [1, 13] [3, 4, 6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 11, 13] [4, 6, 7, 9, 10, 14, 17, 18, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 18 [1, 4, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] [1, 4, 13] [8, 9, 10, 17, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 11, 13, 16, 18] [6, 7, 8, 9, 10, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 18 [8, 9, 10, 17, 19, 20, 21, 22, 23] [9, 22] [8, 10, 17, 19, 20, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 9, 11, 12, 15, 16, 18, 22] [1, 6, 7, 8, 10, 13, 17, 20, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 5 [1, 7, 8, 9, 10, 11, 13, 19, 20, 21, 22, 23] [1, 11, 13] [7, 8, 9, 10, 19, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14] [6, 7, 9, 10, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 5 [7, 8, 9, 10, 19, 20, 21, 22, 23] [9, 22] [7, 8, 10, 19, 20, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 9, 12, 14, 16, 22] [1, 6, 7, 8, 10, 11, 13, 17, 20, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 13 [7, 20] [7] [20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 16 [7, 9, 18, 20, 22] [9, 20, 22] [7, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 9, 11, 12, 14, 15, 16, 20, 22] [1, 4, 5, 7, 8, 10, 13, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [9, 20, 22] [5, 7, 18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 9, 11, 15, 20, 22] [1, 4, 6, 7, 8, 10, 13, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 10, 17, 19, 20, 21, 23] [20] [8, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 9, 11, 12, 15, 16, 18, 20, 22] [1, 6, 7, 8, 10, 13, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6] [8, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 7, 9, 11, 12, 20, 22] [1, 2, 3, 5, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [18] [0, 1, 9, 10, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 7, 8, 9, 10, 11, 13] [3, 5, 6, 14, 16, 17, 18, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [6] [1, 3, 8, 10, 13, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 7, 9, 11, 12, 15, 20, 22] [1, 3, 5, 8, 10, 13, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 16, 19, 21, 23] [16] [1, 3, 8, 10, 13, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [6, 7, 17, 18, 20] [0, 1, 2, 3, 4, 5, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 12, 13, 19, 21, 22, 23] [6, 7, 9, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [6, 7, 17, 18] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 13, 14, 19, 21, 22, 23] [6, 7, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 7, 9, 20, 22] [7, 9, 20] [1, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 19, 21, 23] [1, 3, 13, 23] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 22] [3, 7, 9, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 11, 22] [3, 4, 6, 7, 9, 10, 13, 14, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [23] [8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 12, 23] [3, 4, 5, 7, 9, 10, 13, 14, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [1, 3, 5, 7, 9, 11, 13, 14, 16, 17, 18, 20, 23] [2, 4, 6, 8, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 11, 13, 14, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 7, 20, 22, 23] [22] [0, 1, 7, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20] [2, 4, 6, 8, 12, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [2, 4, 6, 8, 12, 15, 19, 21] [6] [2, 4, 8, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 12, 13, 19, 21] [6, 7, 9, 17, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [2, 4, 8, 12, 15, 19, 21] [15] [2, 4, 8, 12, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] [1, 3, 5, 11, 13, 14, 16, 23] [0, 2, 4, 10, 12, 15, 19, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 11, 13, 14, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] [1, 3, 5, 13, 14, 16, 23] [0, 2, 4, 8, 11, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 4, 8, 11, 12, 15, 19, 21] [11] [0, 2, 4, 8, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 19, 21, 22] [1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 4, 8, 12, 15, 19, 21] [12] [0, 2, 4, 8, 15, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [8, 10, 19, 21] [19] [8, 10, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 18 [8, 10, 17, 19, 21, 23] [8, 10, 17, 21, 23] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 15, 19, 20, 22] [1, 3, 5, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 21 [0, 1, 7, 20, 23] [0, 1, 23] [7, 20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 8, 11, 13, 18, 19, 21, 23] [6, 7, 9, 10, 17, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [8, 10, 21, 23] [7, 19, 20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 12, 14, 19, 20, 22] [1, 3, 5, 8, 10, 13, 15, 16, 17, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [0, 1, 9, 10, 20, 21, 22, 23] [0, 9, 20, 22] [1, 10, 21, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 14, 15, 19, 20, 22] [1, 3, 5, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [1, 10, 21, 23] [1, 23] [10, 21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 12, 13, 15, 19, 23] [3, 5, 7, 9, 10, 16, 17, 18, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 10, 12, 14, 15, 19, 22, 23] [1, 3, 5, 7, 8, 11, 13, 16, 17, 18, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 7, 10, 20, 23] [0, 22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 16, 17, 18, 20, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 11, 14, 19, 22] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [2, 4, 8, 12, 19, 21] [12, 19] [2, 4, 8, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 10, 17, 19, 21, 23] [17] [8, 10, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 7, 8, 9, 10, 11, 12, 15, 20, 21, 22, 23] [1, 3, 5, 13, 16, 17, 18] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [2, 4, 8, 21] [2, 4] [8, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 12, 13, 15, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [8, 10, 21] [10] [8, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 2, 4, 10, 12, 15, 19, 21, 22] [0, 2, 4, 10, 12, 15] [19, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [19, 21, 22] [19] [21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 15, 21] [1, 3, 5, 6, 7, 12, 13, 16, 17, 19, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 4, 8, 15, 19, 21] [2, 4, 8, 15, 19] [0, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 22, 23] [2, 4, 6, 8, 9, 15, 17, 19] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 7, 20, 23] [0, 1] [7, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 8, 11, 15, 16, 19, 21] [5, 6, 7, 9, 10, 17, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 10, 19, 21, 23] [23] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 11, 12, 14, 16, 18, 23] [4, 6, 7, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 1, 9, 10, 20, 21, 22, 23] [1, 10, 23] [0, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 16, 17, 18, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [10] [6, 8, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 12, 13, 15, 23] [4, 5, 6, 8, 9, 14, 16, 17, 18, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [10, 23] [7, 8, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 11, 14, 15, 18, 19, 20, 21, 22] [1, 3, 5, 10, 13, 16, 17, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 10, 13, 16, 23] [0, 8, 9, 18, 20, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 14, 16, 17, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [10] [3, 4, 6, 8, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 11, 13] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 3, 4, 5, 10, 11, 12, 13, 15, 16, 18, 23] [1, 6, 9, 14, 17, 19, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [1, 6, 9, 14, 17, 19, 21, 22] [1, 14] [6, 9, 17, 19, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [6, 9, 17, 19, 21, 22] [6, 17] [9, 19, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 13, 15, 16, 21] [6, 7, 17] (by decide)
      intro hK
      refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21, 23] [23] [1, 2, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 23] [1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [21, 22] [22] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 9 [0, 21] [21] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 10, 11, 14, 16, 18, 20, 22] [6, 8, 9, 17, 19, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 4 [8, 21] [8] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 12, 14] [1, 3, 5, 6, 7, 10, 13, 16, 17, 18, 20, 21, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 22 [8, 21] [8] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 10, 11, 12, 13, 21] [6, 8, 9, 17, 18, 19, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 21 [7, 20, 23] [7, 20] [23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [8, 21] [8] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 23] [2, 4, 6, 8, 9, 14, 15, 17, 19, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [8, 21] [8] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 12, 14, 19, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [7, 20, 23] [7, 20] [23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 19, 21, 23] [23] [1, 3, 8, 10, 13, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21, 23] [23] [1, 2, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 23] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] [5, 16] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 8, 10, 12, 13, 19, 21, 22] [5, 7, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] [5] [0, 1, 2, 3, 4, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 15, 16, 19, 21] [5, 7, 9, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [6, 7, 9, 17, 20] [1, 2, 3, 4, 5, 8, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 12, 13, 19, 21] [6, 7, 9, 17, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 19, 21] [1, 3, 13] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 23 [7, 9, 20, 22] [7, 9, 20] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 2, 3, 4, 5, 8, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23] [1, 3, 5, 11, 13, 14, 16, 18, 23] [2, 4, 8, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 11, 13, 14, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 7, 20, 22, 23] [22] [0, 1, 7, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20] [2, 4, 6, 8, 12, 15, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [2, 4, 8, 12, 15, 19, 21] [15] [2, 4, 8, 12, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23] [1, 3, 11, 13, 14, 23] [0, 2, 4, 10, 12, 15, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 11, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 8, 11, 12, 13, 14, 15, 16, 19, 21, 23] [1, 3, 13, 14, 16, 23] [0, 2, 4, 8, 11, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 2, 4, 8, 11, 12, 15, 19, 21] [11] [0, 2, 4, 8, 12, 15, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 19, 21, 22] [1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 2, 4, 8, 12, 15, 19, 21] [12] [0, 2, 4, 8, 15, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 10, 19, 21] [19] [8, 10, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 18 [8, 10, 17, 19, 21, 23] [8, 10, 17, 21, 23] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 15, 19, 20, 22] [1, 3, 5, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [8, 10, 21, 23] [7, 19, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 12, 14, 19, 20, 22] [1, 3, 5, 8, 10, 13, 15, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 7, 20, 23] [0, 1] [7, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 8, 11, 15, 16, 19, 21] [5, 6, 7, 9, 10, 17, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 1, 9, 10, 20, 21, 22, 23] [0, 9, 20, 22] [1, 10, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 14, 15, 19, 20, 22] [1, 3, 5, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 10, 21, 23] [23] [1, 10, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 19, 23] [1, 3, 5, 6, 7, 8, 10, 13, 16, 17, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [2, 4, 8, 12, 19, 21] [2, 4] [8, 12, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 12, 13, 15, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 4, 8, 15, 19, 21] [4, 15] [0, 2, 8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 8, 10, 11, 13, 14, 16, 18, 19, 21, 22, 23] [4, 6, 7, 9, 15, 17, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 8, 19, 21] [2] [0, 8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 8, 10, 13, 16, 21, 23] [0, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 14, 18, 19, 20, 22] [1, 3, 5, 6, 8, 10, 13, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [8] [6, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 7, 8, 9, 12, 15, 22] [1, 3, 4, 5, 6, 10, 13, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [0, 22] [1, 7, 10, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 11, 14, 19, 22] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 10, 21] [21] [1, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [7, 20, 23] [7] [20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 10, 12, 13, 15, 16, 19, 22, 23] [5, 7, 8, 17, 18, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [8, 12, 19, 21] [8, 21] [12, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 10, 12, 14, 15, 19, 23] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [6, 10, 17, 19, 21] [10, 21] [6, 17, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 11, 14, 15, 21, 23] [1, 3, 5, 6, 7, 9, 12, 13, 16, 17, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 2, 4, 10, 12, 15, 19, 21, 22] [10, 15, 21] [0, 2, 4, 12, 19, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 12, 14, 19, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [8, 21] [3, 4, 6, 10, 17, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 5, 7, 8, 9, 11, 12, 18, 21, 22] [1, 3, 4, 6, 10, 13, 14, 15, 16, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [1, 3, 5, 10, 12, 13, 14, 16, 17, 18, 21, 23] [0, 2, 4, 6, 9, 11, 15, 19, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 15, 19, 20, 22] [1, 3, 5, 7, 10, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 16 [7, 18] [18] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 5 [7, 19, 20] [7, 20] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 12, 15, 20, 22] [1, 3, 6, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 21 [20, 23] [20] [23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 10, 11, 13, 15, 16, 19, 22] [6, 7, 8, 17, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 22 [12, 19] [12] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 15, 16, 19, 21, 23] [2, 4, 6, 7, 9, 12, 14, 17, 18, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 10 [1, 22] [22] [1] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 8, 11, 13, 18, 19, 21, 23] [6, 7, 9, 10, 17, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [1, 10] [10] [1] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 23 [7, 9, 20, 22] [7, 9, 20] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14, 16, 18, 19] [6, 7, 8, 10, 17, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 19, 20] [20] [7, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 9, 11, 14, 20, 22] [1, 3, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 9, 18, 20, 22] [18] [0, 9, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 7, 8, 9, 11, 13, 14, 15, 16, 19, 21, 22] [5, 6, 17, 18] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [6, 17, 19] [6] [17, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 15, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1, 7, 8, 10, 18, 19, 21, 23] [0, 9, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 6, 9, 11, 14, 20, 22] [1, 3, 7, 8, 10, 12, 13, 15, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 10, 17, 19] [6] [3, 4, 10, 17, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 12, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 15, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [18] [0, 3, 7, 9, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 7, 9, 11, 14, 16, 20, 22] [1, 4, 6, 8, 10, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 19] [19] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 21 [20, 23] [20] [23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 10, 11, 13, 15, 16, 19, 22] [6, 7, 8, 17, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 22 [12, 19] [12] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 15, 16, 19, 21, 23] [2, 4, 6, 7, 9, 12, 14, 17, 18, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 15 [17, 19] [19] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 8, 12, 15, 19, 21, 23] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 10 [1, 22] [22] [1] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 8, 11, 13, 18, 19, 21, 23] [6, 7, 9, 10, 17, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [1, 10] [10] [1] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 23 [7, 9, 20, 22] [7, 9, 20] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14, 16, 18, 19] [6, 7, 8, 10, 17, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 8, 19, 21] [8, 19, 21] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 20 [0, 2, 4, 12, 19, 22] [0, 2, 4, 12, 22] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 12, 14, 16, 18, 20, 22] [6, 8, 9, 17, 19, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [10, 23] [8, 17, 19, 21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 10, 12, 22, 23] [1, 2, 4, 5, 6, 8, 9, 11, 14, 16, 17, 18, 19, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 12 [8, 17, 19, 21] [21] [8, 17, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 9, 11, 12, 21, 22] [1, 2, 3, 5, 7, 10, 14, 16, 17, 18, 19, 20, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 12 [8, 17, 19] [8] [17, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 8, 9, 12, 22] [1, 2, 4, 5, 7, 10, 15, 17, 18, 19, 20, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 7 [0, 2, 4, 6, 9, 11, 15, 19, 22] [0, 2, 4, 15, 22] [6, 9, 11, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 7, 10, 12, 14, 15, 18, 22] [6, 8, 9, 17, 19, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 7 [6, 9, 11, 19] [11] [6, 9, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 15, 16, 18, 22, 23] [2, 4, 6, 8, 9, 12, 14, 17, 19, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 2 [3, 4, 10, 17, 19] [10] [3, 4, 17, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 10, 12, 21, 22] [1, 3, 4, 6, 7, 13, 17, 19, 20, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [10, 21] [1, 2, 6, 8, 13, 17, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 9, 10, 21] [1, 2, 4, 5, 7, 11, 12, 13, 14, 17, 18, 19, 20, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 15 [17, 19] [19] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_29334.split hK 21 [20, 23] [23] [20] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_29334.leaf M h hK [0, 2, 8, 12, 15, 19, 21, 23] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 22] (by decide)
          intro hK
          refine L_lib_29334.split hK 19 [1, 10] [10] [1] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 10, 12, 14, 15, 19, 22, 23] [1, 3, 5, 7, 8, 11, 13, 16, 17, 18, 20, 21] (by decide)
          intro hK
          refine L_lib_29334.split hK 23 [7, 9, 20, 22] [7, 9, 20] [22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
          intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14, 16, 18, 19] [6, 7, 8, 10, 17, 21, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 22 [12, 19] [12] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_29334.split hK 6 [0, 9, 20, 22] [9, 20, 22] [0] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 8, 10, 11, 13, 15, 16, 18, 19, 21, 23] [2, 4, 6, 9, 12, 14, 17, 20, 22] (by decide)
          intro hK
          refine L_lib_29334.split hK 17 [0, 9, 20, 22] [9, 20, 22] [0] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 6, 10, 11, 13, 16, 18] [2, 4, 8, 9, 12, 14, 17, 20, 22] (by decide)
          intro hK
          refine L_lib_29334.split hK 2 [3, 4, 17, 19] [19] [3, 4, 17] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 10, 11, 19, 21] [1, 3, 4, 5, 7, 9, 12, 13, 15, 17, 18, 20, 22, 23] (by decide)
          intro hK
          refine L_lib_29334.split hK 19 [1, 10] [10] [1] (by decide) (by decide) ?_ ?_
          · intro hK
            refine L_lib_29334.split hK 21 [20, 23] [20] [23] (by decide) (by decide) ?_ ?_
            · intro hK
              exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 10, 12, 14, 15, 19, 22, 23] [1, 3, 5, 7, 8, 11, 13, 16, 17, 18, 20, 21] (by decide)
            intro hK
            exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
          intro hK
          refine L_lib_29334.split hK 23 [7, 9, 20, 22] [7, 9, 20] [22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
          intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14, 16, 18, 19] [6, 7, 8, 10, 17, 21, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [1, 10] [10] [1] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_29334.split hK 21 [20, 23] [20] [23] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 10, 12, 14, 15, 19, 22, 23] [1, 3, 5, 7, 8, 11, 13, 16, 17, 18, 20, 21] (by decide)
          intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 23 [7, 9, 20, 22] [7, 9, 20] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 11, 13, 14, 16, 18, 19] [6, 7, 8, 10, 17, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 22] [22] [1] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20, 23] [2, 4, 6, 8, 10, 14, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 23 [7, 9, 20, 22] [22] [7, 9, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20] [2, 4, 6, 8, 10, 15, 17, 19, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 10] [1] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [20, 23] [20] [23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 10, 12, 14, 15, 19, 22, 23] [1, 3, 5, 7, 8, 11, 13, 16, 17, 18, 20, 21] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [2, 4, 8, 12, 19, 21] [12, 19] [2, 4, 8, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 10, 17, 19, 21, 23] [17] [8, 10, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 7, 8, 9, 10, 11, 12, 15, 20, 21, 22, 23] [1, 3, 5, 13, 16, 17, 18] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [2, 4, 8, 21] [2, 4] [8, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 12, 13, 15, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 10, 21] [10] [8, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 2, 4, 10, 12, 15, 19, 21, 22] [0, 2, 4, 10, 12, 15] [19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [19, 21, 22] [19] [21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 15, 21] [1, 3, 5, 6, 7, 12, 13, 16, 17, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 2, 4, 8, 15, 19, 21] [2, 4, 8, 15, 19] [0, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 22, 23] [2, 4, 6, 8, 9, 15, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 7, 20, 23] [0, 1] [7, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 8, 11, 15, 16, 19, 21] [5, 6, 7, 9, 10, 17, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 10, 19, 21, 23] [23] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 11, 12, 14, 16, 18, 23] [4, 6, 7, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 1, 9, 10, 20, 21, 22, 23] [1, 10, 23] [0, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 16, 17, 18, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [10] [6, 8, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 12, 13, 15, 23] [4, 5, 6, 8, 9, 14, 16, 17, 18, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [10, 23] [7, 8, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 11, 14, 15, 18, 19, 20, 21, 22] [1, 3, 5, 10, 13, 16, 17, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0] [3, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 12] [2, 4, 5, 7, 8, 9, 11, 15, 17, 18, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 10, 13, 16, 23] [0, 8, 9, 18, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 14, 16, 17, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [10] [3, 4, 6, 8, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 11, 13] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 3, 4, 5, 10, 11, 12, 13, 15, 16, 18, 23] [1, 6, 9, 14, 17, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 6, 9, 14, 17, 19, 21, 22] [1, 14] [6, 9, 17, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [6, 9, 17, 19, 21, 22] [6, 17] [9, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 13, 15, 16, 21] [6, 7, 17] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 21] [0] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 10 [1, 22] [22] [1] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20, 23] [2, 4, 6, 8, 10, 14, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [8, 21] [8] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 12, 14] [1, 3, 5, 6, 7, 10, 13, 16, 17, 18, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [8, 21] [8] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 10, 11, 12, 13, 21] [6, 8, 9, 17, 18, 19, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [7, 20, 23] [7, 20] [23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [21, 22] [22] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 10, 11, 14, 16, 18, 20, 22] [6, 8, 9, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [8, 21] [8] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 16, 18, 20, 21, 23] [2, 4, 6, 8, 9, 14, 15, 17, 19, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 21] [8] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 12, 14, 19, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [7, 20, 23] [7, 20] [23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
  intro hK
  refine L_lib_29334.split hK 16 [7, 9, 18, 20, 22] [9, 22] [7, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 3, 9, 12, 14, 16, 22] [1, 4, 5, 6, 8, 10, 13, 17, 19, 20, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 10 [1, 7, 9, 20, 22] [7] [1, 9, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 13, 20, 22] [2, 3, 5, 6, 7, 8, 10, 12, 15, 16, 17, 18, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 21 [0, 1, 7, 20, 22, 23] [7] [0, 1, 20, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 9, 11, 13, 20, 22, 23] [2, 3, 5, 6, 7, 8, 14, 16, 17, 18, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 18 [8, 10, 17, 19, 20, 21, 23] [17] [8, 10, 19, 20, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 6, 8, 9, 11, 12, 13, 19, 20, 21, 22, 23] [2, 4, 5, 14, 17, 18] (by decide)
  intro hK
  refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21, 23] [23] [1, 2, 6, 8, 10, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 23] [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22] (by decide)
  intro hK
  refine L_lib_29334.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [2, 3, 4, 5, 11, 14, 16, 17, 18, 19] [0, 1, 6, 9, 10, 12, 13, 15, 21, 22, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 8, 9, 10, 12, 13, 20, 21, 22, 23] [2, 3, 4, 5, 7, 11, 14, 16, 17, 18, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 7 [0, 1, 6, 9, 10, 12, 13, 15, 21, 22, 23] [0, 9, 22] [1, 6, 10, 12, 13, 15, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 14, 16, 18, 22] [1, 6, 8, 10, 13, 17, 19, 20, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 7 [1, 6, 10, 12, 13, 15, 21, 23] [6] [1, 10, 12, 13, 15, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 8, 9, 10, 11, 13, 20, 21, 23] [4, 6, 7, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [2, 4, 6, 8, 9, 14, 17, 19] [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 12, 13, 15, 16, 18, 21, 23] [2, 4, 6, 8, 9, 14, 17, 19, 22] (by decide)
  intro hK
  refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [6, 8, 17, 19] [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23] [6, 8, 9, 17, 19] (by decide)
  intro hK
  refine L_lib_29334.split hK 16 [7, 18, 20] [20] [7, 18] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 23 [7, 9, 20, 22] [7] [9, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 9, 12, 14, 16, 20, 22] [6, 7, 8, 10, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [7, 18] [0, 3, 9, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 9, 11, 13, 14, 15, 16, 20, 22] [1, 4, 5, 6, 7, 8, 10, 12, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [18] [0, 1, 8, 9, 10, 13, 16, 20, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 7, 8, 9, 10, 12, 13, 15, 16, 20, 21] [2, 4, 6, 14, 17, 18] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 9, 20, 22] [0, 22] [3, 9, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 23 [9, 20, 22] [9, 20] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 11, 12, 22] [2, 3, 4, 5, 7, 9, 10, 15, 16, 17, 18, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 9, 20, 22] [9, 20] [1, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 11, 22] [3, 4, 6, 7, 9, 10, 13, 14, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [1, 13, 15] [10, 12, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 11, 13, 15, 18] [6, 8, 10, 17, 19, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [10, 12, 21, 23] [12] [10, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 16, 18] [6, 8, 9, 10, 17, 19, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [6, 8, 19] [10, 17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 9, 11, 14, 15, 19, 20, 22] [1, 3, 4, 5, 7, 10, 13, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [20] [0, 1, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 12, 22, 23] [2, 3, 4, 5, 6, 7, 8, 11, 15, 17, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6, 8, 19] [10, 17, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 12, 19, 22] [1, 2, 4, 5, 7, 10, 14, 15, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [0, 1, 3, 5, 7, 11, 12, 13, 16, 18, 20] [2, 4, 14, 15, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20] [2, 4, 6, 8, 10, 15, 17, 19, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [2, 4, 14, 15, 21, 23] [2, 4, 15] [14, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 7, 9, 11, 13, 15, 18, 20] [6, 8, 10, 17, 19, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [14, 21, 23] [14] [21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 18, 20] [6, 8, 10, 17, 19, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [21, 23] [21] [23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 12, 22, 23] [3, 5, 6, 7, 9, 13, 15, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 22] [22] [1] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20, 23] [2, 4, 6, 8, 10, 14, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [10, 17, 21] [10, 21] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 10, 12, 14, 15, 21, 22] [1, 3, 4, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [10, 17, 21, 23] [10, 21] [17, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 6, 8, 10, 11, 12, 19, 21] [1, 3, 4, 5, 7, 9, 13, 14, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [17, 23] [23] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 5, 7, 9, 12, 18, 20, 22, 23] [1, 3, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [6, 8, 10, 19, 21] [1, 3, 13, 16, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 13, 16, 23] [1, 3, 13, 16] [23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 23 [9, 20, 22] [20] [9, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [1, 12, 13, 15] [10, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 12, 13, 14, 15, 16, 18] [4, 6, 8, 10, 17, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [6, 8, 19] [10, 17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 9, 11, 14, 15, 19, 20, 22] [1, 3, 4, 5, 7, 10, 13, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6, 8, 19] [10, 17, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 12, 19, 22] [1, 2, 4, 5, 7, 10, 14, 15, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [1, 3, 13, 16] [6, 8, 10, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [6, 8, 10, 19, 21, 23] [6, 8, 19] [10, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 15, 19, 20, 22] [1, 3, 5, 7, 10, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 19, 22] [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [7, 18, 20] [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 16, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 12, 13, 19, 21, 22, 23] [6, 7, 9, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 16, 21, 23] [4] [0, 1, 2, 3, 5, 11, 12, 13, 14, 15, 16, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 10, 11, 15, 16, 18, 21, 22, 23] [4, 6, 8, 9, 17, 19] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [6, 7, 17, 18] [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 13, 14, 19, 21, 22, 23] [6, 7, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 21, 23] [23] [10, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 10 [1, 9, 20, 22] [1, 20, 22] [9] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [1, 3, 5, 7, 11, 13, 15, 16, 18, 20, 23] [12, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [12, 21] [12] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [10, 21, 23] [10, 23] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [10, 17, 21] [10] [17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 12, 13, 15, 23] [4, 5, 6, 8, 9, 14, 16, 17, 18, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [10, 17, 21, 23] [10] [17, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 10, 11, 12] [1, 2, 4, 6, 7, 9, 13, 14, 16, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 7, 20, 23] [0, 10, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 10, 22] [10] [0, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 14, 18, 20, 21, 22] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 22] [1, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 15, 18, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 16, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 20, 23] [23] [1, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 20] [1] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [17, 21, 23] [23] [17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 10, 12, 23] [2, 4, 5, 7, 8, 13, 15, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 9, 20] [9] [3, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 12, 22, 23] [2, 3, 4, 5, 6, 7, 8, 11, 15, 17, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [9, 22] [5, 7, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 9, 10, 11, 13, 14, 22, 23] [4, 6, 7, 8, 15, 17, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 10, 19, 20, 21, 23] [10, 23] [8, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 15, 21, 22] [1, 3, 5, 10, 11, 13, 16, 17, 18, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [1, 9, 10, 22, 23] [0, 18, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 11, 12, 15, 18, 20, 21] [1, 3, 5, 6, 9, 10, 13, 16, 17, 19, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 18, 20, 21] [18] [0, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 16, 17, 18, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [10, 23] [7, 8, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 9, 10, 11, 14, 15, 16, 23] [6, 7, 8, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 8, 19, 20, 21] [8] [7, 19, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 8, 12, 13, 15, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23] [0, 2, 4, 5, 10, 11, 12, 13, 14, 15, 16] [1, 3, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [1, 3, 19, 21, 22, 23] [1, 3, 19, 23] [21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [1, 12, 13] [10, 15, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 16, 18] [6, 8, 9, 10, 17, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6, 8, 19] [10, 17, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 12, 19, 22] [1, 2, 4, 5, 7, 10, 14, 15, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [1, 3, 13] [6, 8, 10, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 15] [6, 8, 9, 10, 17, 18, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 8, 10, 16, 19, 21, 23] [8] [6, 10, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 12, 14, 20, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 3, 5, 7, 11, 13, 14, 16, 18] [1, 4, 6, 10, 12, 15, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 11, 13, 14, 16, 18, 20] [6, 8, 9, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 4, 6, 10, 12, 15, 17, 19, 21, 22, 23] [4, 12, 15] [1, 6, 10, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 11, 12, 15, 18, 20] [6, 8, 9, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [4] [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 10, 11, 15, 16, 18, 21, 22, 23] [4, 6, 8, 9, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [10, 15, 21, 23] [15] [10, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 23 [9, 22] [22] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 11, 13, 15, 18] [6, 8, 10, 17, 19, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [10, 17, 21, 23] [10, 21, 23] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 8, 9, 10, 12, 19, 21, 23] [3, 4, 5, 6, 7, 13, 15, 16, 17] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 9, 20] [9] [3, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 12, 13, 15, 18, 22] [1, 6, 8, 9, 10, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 10, 19, 20, 21, 23] [10, 20, 21, 23] [8, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 9, 10, 11, 13, 14, 16, 18, 20, 21, 23] [2, 4, 6, 7, 15, 17, 19] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 9, 20, 22] [20] [1, 9, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 12, 13, 14, 15, 16, 18, 22, 23] [6, 8, 10, 17, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [20] [0, 1, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 14, 15, 16, 18, 22] [6, 8, 17, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [6, 10, 16, 19, 21, 23] [6] [10, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 7, 9, 11, 12, 15, 20, 22] [1, 3, 5, 8, 10, 13, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [1, 6, 10, 17, 19, 21, 22, 23] [1, 22] [6, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 12, 13, 16, 18, 20, 22] [2, 4, 6, 8, 9, 10, 14, 17, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [8] [3, 4, 6, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 11, 22] [1, 3, 4, 6, 7, 10, 13, 14, 16, 17, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 10, 17, 19, 21] [21] [3, 4, 6, 10, 17, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 9, 11, 12, 20, 21, 22] [1, 3, 4, 5, 7, 10, 13, 15, 17, 18, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [7, 20] [1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 12, 13, 15, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] [21] [1, 3, 5, 11, 12, 13, 15, 16, 18, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [2, 7, 14, 20] [0, 1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] [12, 21] [0, 1, 3, 5, 11, 13, 15, 16, 18, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 15, 16, 18, 22, 23] [2, 4, 6, 8, 9, 12, 14, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 13, 15, 16, 18, 23] [15] [0, 1, 3, 5, 11, 13, 16, 18, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 8, 10, 11, 13, 14, 16, 18, 19, 21, 22, 23] [4, 6, 7, 9, 15, 17, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 9, 22] [22] [1, 9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20, 23] [2, 4, 6, 8, 10, 14, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 9] [9] [1] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 21 [0, 1, 22, 23] [0, 1, 23] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 8, 11, 13, 18, 19, 21, 23] [6, 7, 9, 10, 17, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 4 [10, 16, 19, 21, 23] [16, 23] [10, 19, 21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 23] [1, 3, 5, 11, 13, 15, 16, 18, 23] [12] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20] [2, 4, 6, 8, 12, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 16, 19, 21, 23] [23] [10, 16, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 13, 16, 18, 23] [5, 18] [0, 1, 3, 11, 13, 16, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 15, 16, 19, 21] [5, 7, 9, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 16, 19, 21] [10, 19, 21] [16] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 23] [1, 3, 5, 11, 13, 15, 16, 18, 23] [12] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 4 [10, 19, 21] [10, 21] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 18 [8, 19] [8] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 15, 19, 20, 22] [1, 3, 5, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 9 [0, 1, 3, 11, 13, 16, 23] [1, 3, 13, 16, 23] [0, 11] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 9 [0, 11] [11] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 19, 21, 22] [1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 20] (by decide)
        intro hK
        refine L_lib_29334.split hK 20 [6, 10, 17, 19, 21, 23] [6, 10, 17, 21, 23] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 19] [1, 3, 5, 6, 7, 10, 11, 13, 14, 16, 17, 20, 21, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [8, 10, 19, 21, 23] [7, 20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 15, 16, 19, 21, 23] [2, 4, 6, 7, 9, 12, 14, 17, 18, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 21 [0, 1, 22, 23] [0, 1] [22, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 8, 11, 15, 16, 19, 21] [5, 6, 7, 9, 10, 17, 20, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 21 [22, 23] [22] [23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20] [2, 4, 6, 8, 12, 15, 17, 19, 21, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [8, 10, 21] [6, 17, 19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 11, 14, 15, 21, 23] [1, 3, 5, 6, 7, 9, 12, 13, 16, 17, 19, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 15 [6, 17, 19] [19] [6, 17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 8, 12, 15, 19, 21, 23] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 2 [3, 4, 6, 10, 17, 19] [6, 10, 19] [3, 4, 17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 10, 11, 19, 21] [1, 3, 4, 5, 7, 9, 12, 13, 15, 17, 18, 20, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 20, 21, 22, 23] [1, 8, 10, 13, 16, 21, 23] [0, 9, 20, 22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 11, 14, 18, 19, 20, 22] [1, 3, 5, 6, 8, 10, 13, 16, 17, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 15 [6, 17] [6] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 15, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 6 [0, 9, 20, 22] [9, 20, 22] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 8, 10, 11, 13, 15, 16, 18, 19, 21, 23] [2, 4, 6, 9, 12, 14, 17, 20, 22] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [0, 9, 10, 20, 22] [1, 18, 21, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [1, 18, 21, 23] [18] [1, 21, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 11, 12, 14, 18, 19] [1, 3, 6, 7, 9, 10, 13, 15, 16, 17, 20, 21, 22, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [1, 21, 23] [1] [21, 23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
        intro hK
        refine L_lib_29334.split hK 19 [21, 23] [23] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 19, 23] [1, 3, 5, 7, 8, 9, 10, 13, 16, 17, 18, 20, 21] (by decide)
        intro hK
        refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 7, 10, 20, 23] [0, 22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 16, 17, 18, 20, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 11, 14, 19, 22] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 20] [20] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 12, 13, 14, 15, 16, 22] [1, 5, 6, 7, 9, 10, 11, 17, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [6, 8, 19] [10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 9, 11, 14, 15, 19, 20, 22] [1, 3, 4, 5, 7, 10, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 10, 16, 19, 21, 23] [6, 19] [10, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 15, 19, 20, 22] [1, 3, 5, 7, 10, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 19, 22] [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 16, 21, 23] [23] [10, 16, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 10 [1, 9, 20, 22] [1, 20, 22] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [5, 7, 18, 20] [0, 1, 2, 3, 11, 12, 13, 14, 15, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 15, 16, 19, 21] [5, 7, 9, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 16, 21] [16] [10, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 23 [9, 22] [22] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 9, 20] [9, 20] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 12, 13, 14, 15, 16, 22] [1, 5, 6, 7, 9, 10, 11, 17, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 9, 20, 22] [9, 20] [1, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [1, 3, 5, 7, 11, 13, 15, 16, 18, 20, 23] [12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [12, 21] [12] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [10, 21, 23] [10, 23] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 15 [10, 17, 21] [10] [17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 12, 13, 15, 23] [4, 5, 6, 8, 9, 14, 16, 17, 18, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 6, 10, 17, 19, 21, 22, 23] [1, 6, 10, 17, 19, 23] [21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 20, 22] [1, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 23] [23] [1] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 15 [6, 8, 10, 17, 19, 21] [6, 8, 19] [10, 17, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [1, 10, 13, 21, 23] [12, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 9, 11, 14, 15, 19, 20, 22] [1, 3, 4, 5, 7, 10, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 9, 20, 22] [20] [1, 9, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 12, 13, 14, 15, 16, 18, 22, 23] [6, 8, 10, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 23 [7, 9, 20, 22] [20] [7, 9, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 12, 13, 14, 15, 16, 18] [4, 6, 8, 10, 17, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [1, 3, 5, 7, 13, 16, 18, 20] [11, 12, 15, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [11, 12, 15, 21, 23] [21] [11, 12, 15, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [0, 22] [1, 7, 10, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 11, 14, 15, 19, 22] [1, 3, 5, 7, 9, 10, 12, 13, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [9] [0, 3, 7, 18, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 12, 13, 15, 18, 22] [1, 6, 8, 9, 10, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [21] [3, 4, 6, 8, 10, 17, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 9, 12, 21, 22] [1, 3, 4, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [4, 14, 20] [0, 1, 2, 3, 5, 7, 11, 12, 13, 15, 16, 18, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 10, 12, 15, 16, 18, 21, 22] [4, 6, 8, 9, 14, 17, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 5, 7, 11, 12, 13, 15, 16, 18, 21, 23] [21] [0, 1, 2, 3, 5, 7, 11, 12, 13, 15, 16, 18, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 7, 10, 12, 14, 15, 18, 22] [6, 8, 9, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [12, 15] [12] [15] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 23 [7, 9, 22] [9, 22] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 16, 18] [6, 8, 9, 10, 17, 19, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 9, 22] [9] [1, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 12, 14, 16, 18, 22, 23] [6, 8, 9, 10, 17, 19] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [11, 12, 15, 23] [15] [11, 12, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [0, 3, 7, 18, 20, 22] [0, 22] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 11, 12, 22] [2, 3, 4, 5, 7, 9, 10, 15, 16, 17, 18, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [1, 7, 10, 20, 23] [20] [1, 7, 10, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 10, 11, 12, 13, 14, 18, 22] [6, 8, 17, 19, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 10, 19, 20, 21, 23] [20] [8, 10, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 9, 12, 13, 14, 16, 18, 20, 22] [2, 4, 6, 7, 8, 10, 11, 15, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [20] [7, 8, 10, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 9, 12, 13, 14, 15, 20, 22] [6, 7, 8, 10, 17, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6] [8, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 6, 7, 9, 11, 12, 20, 22] [1, 2, 3, 5, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 19, 22] [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [6, 8, 19] [1, 3, 10, 13, 16, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 15, 19, 20, 22] [1, 3, 5, 7, 10, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16, 21, 23] [1, 3, 13] [10, 16, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 16, 21, 23] [23] [10, 16, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 5, 7, 11, 12, 13, 15, 16, 18, 23] [5, 7, 18] [0, 1, 2, 3, 11, 12, 13, 15, 16, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 15, 16, 19, 21] [5, 7, 9, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 11, 12, 13, 15, 16, 23] [2, 11, 15] [0, 1, 3, 12, 13, 16, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 16, 18, 22, 23] [2, 4, 6, 8, 9, 11, 14, 15, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 22] [22] [1] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20, 23] [2, 4, 6, 8, 10, 14, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [23] [8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 5, 7, 9, 12, 18, 20, 22, 23] [1, 3, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 16, 21] [10, 21] [16] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 22 [11, 12, 23] [11, 23] [12] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 7, 18, 20] [7, 18] [3, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 9, 12, 13, 14, 16, 22] [1, 6, 7, 8, 10, 11, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 20] [20] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 12, 13, 14, 15, 16, 22] [1, 5, 6, 7, 9, 10, 11, 17, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 23 [7, 9, 22] [22] [7, 9] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 11, 13, 15, 18] [6, 8, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 10, 19, 20, 21, 23] [10, 20, 21, 23] [8, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 9, 10, 11, 13, 14, 16, 18, 20, 21, 23] [2, 4, 6, 7, 15, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [8, 10, 19, 21, 23] [6, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 8, 9, 10, 12, 19, 21, 23] [3, 4, 5, 6, 7, 13, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 17] [6] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 7, 9, 11, 12, 20, 22] [1, 2, 3, 5, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 18, 20, 22] [0, 22] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 11, 12, 22] [2, 3, 4, 5, 7, 9, 10, 15, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [20] [0, 1, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 14, 15, 16, 18, 22] [6, 8, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [1, 3, 13] [6, 8, 10, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 8, 10, 16, 19, 21, 23] [8] [6, 10, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 12, 14, 20, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 10, 16, 19, 21, 23] [6] [10, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 7, 9, 11, 12, 15, 20, 22] [1, 3, 5, 8, 10, 13, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 5, 7, 11, 12, 13, 15, 16, 18, 23] [7, 15] [0, 1, 2, 3, 5, 11, 12, 13, 16, 18, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 8, 10, 11, 13, 14, 16, 18, 19, 21, 22, 23] [4, 6, 7, 9, 15, 17, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 5, 11, 12, 13, 16, 18, 23] [2, 12] [0, 1, 3, 5, 11, 13, 16, 18, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 11, 13, 15, 16, 18, 22, 23] [2, 4, 6, 8, 9, 12, 14, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 9, 22] [22] [1, 9] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20, 23] [2, 4, 6, 8, 10, 14, 15, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 9] [9] [1] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 21 [0, 1, 22, 23] [0, 1, 23] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 8, 11, 13, 18, 19, 21, 23] [6, 7, 9, 10, 17, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [11, 12, 15, 23] [12, 15] [11, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20] [2, 4, 6, 8, 12, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 16, 19, 21, 23] [10, 19, 21] [16, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 11, 13, 14, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 16, 19, 21, 23] [23] [10, 16, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 13, 16, 18, 23] [5, 18] [0, 1, 3, 11, 13, 16, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 15, 16, 19, 21] [5, 7, 9, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 16, 19, 21] [10, 19, 21] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 22 [11, 12, 15, 23] [11, 15, 23] [12] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 19, 21] [10, 21] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 19] [8] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 15, 19, 20, 22] [1, 3, 5, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [6, 8, 19] [8] [6, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 11, 14, 15, 21, 23] [1, 3, 5, 6, 7, 9, 12, 13, 16, 17, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 3, 11, 13, 16, 23] [1, 3, 13, 16, 23] [0, 11] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 11] [11] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 19, 21, 22] [1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [8, 10, 19, 21, 23] [7, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 15, 16, 19, 21, 23] [2, 4, 6, 7, 9, 12, 14, 17, 18, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 16 [7, 18] [18] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 12, 15, 20, 22] [1, 3, 6, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 20] [20] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 9, 11, 14, 20, 22] [1, 3, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 22, 23] [0, 1] [22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 8, 11, 15, 16, 19, 21] [5, 6, 7, 9, 10, 17, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [22, 23] [22] [23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20] [2, 4, 6, 8, 12, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 15 [6, 19] [19] [6] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 8, 12, 15, 19, 21, 23] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19] [6, 8, 10, 19] [3, 4, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 10, 11, 19, 21] [1, 3, 4, 5, 7, 9, 12, 13, 15, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 7, 18, 20] [18] [3, 7, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 7, 9, 11, 14, 16, 20, 22] [1, 4, 6, 8, 10, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [1, 7, 10, 20, 23] [1] [7, 10, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 6, 8, 12, 13, 14, 15, 19] [5, 7, 9, 10, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [0, 9, 10, 20, 22] [1, 18, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 18, 21, 23] [18] [1, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 11, 12, 14, 18, 19] [1, 3, 6, 7, 9, 10, 13, 15, 16, 17, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 21, 23] [1] [21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [21, 23] [23] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 19, 23] [1, 3, 5, 7, 8, 9, 10, 13, 16, 17, 18, 20, 21] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [3, 7, 18, 20] [7, 18] [3, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 9, 12, 13, 14, 16, 22] [1, 6, 7, 8, 10, 11, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [3, 20] [20] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 12, 13, 14, 15, 16, 22] [1, 5, 6, 7, 9, 10, 11, 17, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 15 [10, 17, 21] [10] [17, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [1, 20, 23] [0, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 9, 10, 12, 14, 15, 22] [1, 3, 4, 6, 8, 13, 16, 17, 18, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [1, 3, 5, 7, 12, 13, 16, 20] [11, 15, 18, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 11, 14, 15, 21, 23] [1, 3, 5, 6, 7, 9, 12, 13, 16, 17, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [11, 15, 18, 21, 23] [18, 21] [11, 15, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 12, 13, 15, 23] [4, 5, 6, 8, 9, 14, 16, 17, 18, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [11, 15, 23] [23] [11, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 10, 11, 15, 21] [1, 3, 4, 6, 7, 9, 12, 13, 17, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [6, 8, 10, 19, 21] [1, 3, 13, 16, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 9, 20, 22] [9, 20] [1, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 13, 16, 23] [23] [1, 3, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 22] [0] [22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [11, 15] [15] [11] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20, 23] [2, 4, 6, 8, 14, 15, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 23 [7, 9, 20, 22] [20, 22] [7, 9] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 13, 16] [1, 3, 13] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 15 [17, 21] [21] [17] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 23] [1, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 12, 15, 19, 21, 23] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 10, 23] [0, 7, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 5, 7, 9, 12, 15, 16, 18, 20, 21, 22] [1, 3, 4, 6, 8, 10, 11, 13, 14, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [10, 23] [7, 8, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 12, 15, 20, 21, 22] [1, 3, 4, 5, 10, 11, 13, 14, 16, 17, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [1, 3, 5, 7, 12, 13, 16, 20] [11, 15, 18, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 11, 14, 15, 21, 23] [1, 3, 5, 6, 7, 9, 12, 13, 16, 17, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [11, 15, 18, 21, 23] [18] [11, 15, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 10, 11, 12, 13, 15, 19, 21] [3, 4, 5, 7, 9, 17, 18, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [11, 15, 21, 23] [23] [11, 15, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 10, 11, 15, 21] [1, 3, 4, 6, 7, 9, 12, 13, 17, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0] [3, 7, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 12] [2, 4, 5, 7, 8, 9, 11, 15, 17, 18, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [1, 3, 4, 5, 7, 11, 13, 16, 18, 20, 23] [0, 2, 12, 14, 15, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 10, 12, 14, 15, 21, 22] [1, 3, 4, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 10, 13, 16, 18, 23] [0, 8, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 7, 8, 9, 12, 15, 21, 22] [1, 3, 4, 6, 10, 11, 13, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [1, 18, 23] [0, 9, 10, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 10, 11, 14, 15, 20, 21] [1, 3, 4, 6, 12, 13, 16, 17, 18, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 9, 10, 20, 21, 22] [10] [0, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 7, 9, 11, 14, 15, 18, 20, 21, 22] [1, 3, 4, 5, 6, 10, 12, 13, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1, 10, 23] [0, 7, 8, 9, 18, 19, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 7, 8, 9, 11, 15, 20, 21, 22] [1, 3, 4, 10, 13, 14, 16, 17, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [3, 4, 6, 7, 17] [0, 1, 2, 5, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 10, 12, 15, 19, 21, 22] [3, 4, 6, 7, 17, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 20, 22] [22] [1, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 22 [11, 15, 21] [15, 21] [11] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20, 23] [2, 4, 6, 8, 14, 15, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 17 [0, 7, 8, 9, 18, 19, 20, 21, 22] [7, 9, 18, 20, 22] [0, 8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 6, 8, 10, 12, 13, 16, 19, 21, 23] [2, 4, 7, 9, 11, 14, 17, 18, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [6, 8, 10, 19, 21] [1, 3, 13, 16, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 11, 13, 14, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 10 [1, 9, 20, 22] [9, 20] [1, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 13, 16, 23] [23] [1, 3, 13, 16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 23 [7, 9, 20, 22] [20, 22] [7, 9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 13, 16] [1, 3, 13] [16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [10] [1, 3, 6, 8, 13, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 10, 11, 14, 22] [1, 3, 5, 6, 7, 8, 12, 13, 16, 17, 18, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 20] [1] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 23 [7, 9, 20, 22] [9, 22] [7, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 12, 15, 21] [6, 8, 9, 10, 17, 19, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [1, 3, 6, 8, 13, 16, 19, 21, 23] [1, 3, 13, 16, 21] [6, 8, 19, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [6, 8, 19, 23] [8, 19] [6, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 8, 11, 15, 16, 19, 21] [5, 6, 7, 9, 10, 17, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 9, 20, 21, 22] [0, 22] [9, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 10, 12, 14, 15, 19, 22, 23] [1, 3, 5, 7, 8, 11, 13, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 7, 9, 18, 20, 22] [22] [3, 7, 9, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 11, 12, 22] [2, 3, 4, 5, 7, 9, 10, 15, 16, 17, 18, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [10] [6, 8, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 5, 7, 9, 10, 12, 16, 18, 20] [1, 3, 4, 6, 8, 13, 14, 15, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [10] [3, 4, 6, 8, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 7, 9, 10, 12, 20] [1, 3, 4, 6, 8, 13, 14, 17, 18, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [10] [1, 2, 6, 8, 13, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 5, 7, 9, 10, 16, 18, 20] [1, 2, 4, 6, 8, 11, 12, 13, 14, 17, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [6, 23] [23] [6] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29334.split hK 10 [1, 9, 20, 22] [1, 20, 22] [9] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
        intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 10, 19, 20, 21, 23] [8, 10, 19, 21, 23] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 7, 9, 11, 12, 15, 20, 22] [1, 3, 5, 8, 10, 13, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 16 [7, 18] [7] [18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 9, 11, 14, 18, 20, 22] [1, 3, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 23 [7, 20] [7] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 9, 12, 13, 14, 16, 18, 20, 22] [2, 4, 6, 7, 8, 10, 11, 15, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [9, 20, 21] [9, 20] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 11, 12, 15, 19, 20, 22] [1, 3, 5, 7, 8, 10, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [11, 15, 21] [11, 15] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 7, 20, 22] [0, 7, 20] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 8, 11, 13, 14, 16, 18, 20, 23] [6, 9, 17, 19, 21, 22] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 11, 14, 19, 22] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [9, 22] [5, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 9, 10, 11, 13, 14, 22, 23] [4, 6, 7, 8, 15, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [3, 7, 9, 18, 20, 22] [9, 22] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 12, 22, 23] [2, 3, 4, 5, 6, 7, 8, 11, 15, 17, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [10, 23] [6, 8, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 10, 12, 23] [2, 4, 5, 7, 8, 13, 15, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [10, 15] [1, 12, 13, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 14, 15, 16, 18, 22] [6, 8, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 7, 20, 22] [20] [0, 7, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 9, 12, 13, 14, 18, 21, 22, 23] [6, 8, 17, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 13, 16, 19, 21, 23] [1, 3, 13] [6, 8, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 10, 12, 13, 15] [5, 6, 7, 8, 16, 17, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 8, 16, 19, 21, 23] [6, 8, 19] [16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 15, 19, 20, 22] [1, 3, 5, 7, 10, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 19, 22] [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 5, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23] [0, 2, 11, 14, 15, 18, 21] [1, 5, 10, 12, 13, 16, 19, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 7, 11, 14, 15, 18, 20, 21] [1, 3, 4, 5, 6, 8, 9, 10, 13, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [16, 21, 23] [23] [16, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 10 [1, 9, 20, 22] [1, 20, 22] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [16, 21] [21] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 22 [11, 15, 21] [11, 15] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [1, 5, 10, 12, 13, 16, 19, 22, 23] [1, 5, 10, 12, 13, 16, 19, 23] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 18, 20] [5, 7, 18] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 10 [1, 9, 20, 22] [20] [1, 9, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [12, 13, 15, 23] [1, 10, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 12, 13, 14, 15, 16, 18, 22, 23] [6, 8, 10, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6, 8, 19] [10, 17, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 12, 19, 22] [1, 2, 4, 5, 7, 10, 14, 15, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [10, 17, 21, 23] [23] [10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 11, 12, 23] [3, 4, 6, 8, 9, 10, 16, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 22] [3, 7, 9, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 11, 22] [3, 4, 6, 7, 9, 10, 13, 14, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [1, 3, 13, 16, 23] [6, 8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [1, 3, 5, 7, 11, 13, 15, 16, 18, 20, 23] [12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [6, 8, 10, 19, 21] [6, 8, 19] [10, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 15, 19, 20, 22] [1, 3, 5, 7, 10, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [12, 21] [12] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 21] [1, 10] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [10, 17, 21] [10] [17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 10, 11, 12] [1, 2, 4, 6, 7, 9, 13, 14, 16, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 7, 20, 23] [0, 10, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 10, 22] [10] [0, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 14, 18, 20, 21, 22] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 22] [1, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 15, 18, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 16, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 20, 23] [23] [1, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 20] [1] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [9, 22] [5, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 9, 10, 11, 13, 14, 22, 23] [4, 6, 7, 8, 15, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 10, 19, 20, 21, 23] [10, 23] [8, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 15, 21, 22] [1, 3, 5, 10, 11, 13, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [3, 7, 9, 18, 20] [9] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 12, 22, 23] [2, 3, 4, 5, 6, 7, 8, 11, 15, 17, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [1, 9, 10, 22, 23] [0, 18, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 11, 12, 15, 18, 20, 21] [1, 3, 5, 6, 9, 10, 13, 16, 17, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 18, 20, 21] [18] [0, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 16, 17, 18, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [10, 23] [7, 8, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 9, 10, 11, 14, 15, 16, 23] [6, 7, 8, 17, 18, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 19, 22] [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 13, 16, 18, 23] [0, 8, 9, 10, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 10, 11, 14, 21, 22] [1, 3, 5, 6, 13, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 8, 9, 10, 20, 21, 22] [10] [0, 8, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 14, 16, 17, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [1, 3, 5, 7, 13, 14, 16, 18, 20, 23] [0, 2, 4, 11, 12, 15, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 2, 4, 11, 12, 15, 21] [2, 4, 15] [0, 11, 12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18, 21] [2, 4, 6, 8, 9, 15, 17, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 22] [22] [0] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 12, 14, 21] [1, 3, 5, 6, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 20, 21] [21] [0, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 8, 11, 13, 14, 16, 18, 20, 23] [6, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 11, 12, 21] [11] [0, 12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 7, 8, 9, 11, 13, 15, 16, 17, 18] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 12, 21] [12] [0, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1, 7, 8, 10, 18, 21, 23] [0, 9, 19, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 6, 9, 11, 12, 15, 19, 20, 22] [1, 3, 7, 8, 10, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 17 [0, 9, 19, 20, 22] [9, 20, 22] [0, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 5, 7, 8, 12, 15, 16, 18] [9, 10, 17, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [6, 19] [3, 4, 8, 10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 19, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 8, 10, 17, 21] [10] [3, 4, 8, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 11, 13] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18] [1, 3, 6, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 3, 6, 17, 19, 21, 22, 23] [1, 3, 6, 17, 19, 23] [21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 18 [8, 10, 19, 20, 21, 23] [23] [8, 10, 19, 20, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 10 [1, 9, 22] [9, 22] [1] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 11, 12, 13, 14, 18, 23] [6, 8, 9, 10, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [23] [6, 8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 5, 7, 9, 12, 18, 20, 22, 23] [1, 3, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21] [19] [6, 8, 10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 7, 9, 12, 19, 20, 22] [1, 2, 4, 5, 8, 10, 13, 15, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 21] [6] [8, 10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 7, 9, 11, 12, 20, 22] [1, 2, 3, 5, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [15] [1, 10, 12, 13, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 9, 10, 11, 13, 14, 16, 18, 20, 21, 23] [2, 4, 6, 7, 15, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [6, 19] [3, 4, 8, 10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 7, 9, 12, 19, 20, 22] [1, 3, 5, 8, 10, 13, 15, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [7] [0, 1, 10, 20, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 9, 11, 12, 13, 15, 16, 18, 20, 22, 23] [6, 7, 8, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 19, 22] [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [6, 8, 19] [1, 3, 10, 13, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 12, 14, 19, 20, 22] [1, 3, 5, 10, 13, 15, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16, 21, 23] [23] [1, 3, 10, 13, 16, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16, 21] [21] [1, 3, 10, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 15, 21, 22] [1, 3, 5, 10, 11, 13, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [2, 4, 7, 14, 20, 21] [0, 1, 3, 5, 11, 12, 13, 15, 16, 18, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 11, 12, 13, 15, 16, 18, 22, 23] [2, 4, 6, 7, 9, 14, 17, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 12, 13, 15, 16, 18, 23] [5, 18] [0, 1, 3, 11, 12, 13, 15, 16, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 10, 11, 12, 13, 16, 22, 23] [5, 7, 8, 9, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 11, 12, 13, 15, 16, 23] [15] [0, 1, 3, 11, 12, 13, 16, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 8, 10, 11, 13, 14, 16, 18, 19, 21, 22, 23] [4, 6, 7, 9, 15, 17, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 11, 12, 13, 16, 23] [11] [0, 1, 3, 12, 13, 16, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 10, 12, 13, 15, 16, 18, 21, 22, 23] [2, 4, 6, 7, 9, 11, 14, 17, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [7, 21] [1, 3, 5, 11, 12, 13, 15, 16, 18, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 11, 12, 14, 16, 18, 23] [4, 6, 7, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 20, 23] [20] [1, 3, 5, 11, 12, 13, 15, 16, 18, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 12, 13, 15, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [2, 4, 6, 7, 11, 14, 17, 19] [0, 1, 3, 5, 10, 12, 13, 15, 16, 18, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 9, 12, 13, 15, 16, 18, 21, 22, 23] [2, 4, 6, 7, 11, 14, 17, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 23 [7, 9, 20, 22] [20, 22] [7, 9] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16] [1, 3, 13, 16] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 23] [1, 3, 5, 11, 13, 15, 16, 18, 23] [12] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16] [1, 3, 13] [10, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 22] [3, 7, 9, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 11, 12, 22] [2, 3, 4, 5, 7, 9, 10, 15, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 16] [10] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 23] [1, 3, 5, 11, 13, 15, 16, 18, 23] [12] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 18 [8, 10, 19, 20, 21] [20] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 16 [7, 18] [7] [18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 9, 11, 14, 18, 20, 22] [1, 3, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 23 [7, 9, 20, 22] [7] [9, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 9, 12, 13, 14, 16, 18, 20, 22] [2, 4, 6, 7, 8, 10, 11, 15, 17, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [7, 20] [8, 10, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 12, 15, 20, 22] [1, 3, 6, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [7] [5, 9, 18, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 9, 11, 14, 15, 18, 20, 22] [1, 3, 6, 7, 8, 10, 13, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6] [8, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 7, 9, 12, 18, 20, 22] [1, 2, 3, 4, 5, 8, 10, 11, 13, 14, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [15] [1, 10, 12, 13, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 9, 10, 11, 13, 14, 16, 18, 20, 21, 23] [2, 4, 6, 7, 15, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [7] [0, 1, 10, 20, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 9, 11, 12, 13, 15, 16, 18, 20, 22, 23] [6, 7, 8, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 19, 22] [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [6, 8, 19] [1, 3, 10, 13, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 15, 19, 20, 22] [1, 3, 5, 7, 10, 12, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [7, 12, 18, 20] [1, 3, 5, 11, 13, 15, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 15, 16, 19, 21, 23] [2, 4, 6, 7, 9, 12, 14, 17, 18, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 10 [1, 9, 22] [9] [1, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16, 21, 23] [1, 3, 13, 16, 23] [10, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 11, 13, 15, 16, 21, 23] [1, 3, 5, 11, 13, 15, 16, 23] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [1, 10, 12, 13, 21, 23] [10, 12, 13, 23] [1, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [1, 21] [1] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [8, 10, 19, 21, 23] [10, 23] [8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 11, 14, 15, 18, 19, 20, 21, 22] [1, 3, 5, 10, 13, 16, 17, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 1, 10, 20, 22, 23] [1, 10, 23] [0, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 14, 18, 20, 21, 22] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 20, 22] [20] [0, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 22] [1, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 15, 18, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 16, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 20, 23] [23] [1, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 20] [1] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 3 [5, 9, 18, 20, 22] [9, 22] [5, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 9, 10, 11, 13, 14, 22, 23] [4, 6, 7, 8, 15, 17, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [10, 23] [8, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 10, 12, 23] [2, 4, 5, 7, 8, 13, 15, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 17, 19, 21] [8, 19] [17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 8, 12, 19, 22] [1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 16, 17, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 9, 22] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 12, 22, 23] [2, 3, 4, 5, 6, 7, 8, 11, 15, 17, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [1, 9, 10, 22, 23] [0, 18, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 11, 12, 15, 18, 20, 21] [1, 3, 5, 6, 9, 10, 13, 16, 17, 19, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 18, 20, 21] [18] [0, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 16, 17, 18, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 13, 16, 18, 23] [0, 8, 9, 10, 20, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 10, 11, 14, 21, 22] [1, 3, 5, 6, 13, 16, 17, 18, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 8, 9, 10, 20, 21, 22] [10] [0, 8, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 14, 16, 17, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [1, 3, 5, 7, 13, 14, 16, 18, 20, 23] [0, 2, 4, 11, 12, 15, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 4, 11, 12, 15, 21] [2, 4, 15] [0, 11, 12, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18, 21] [2, 4, 6, 8, 9, 15, 17, 19, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 22] [22] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 12, 14, 21] [1, 3, 5, 6, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 20, 21] [21] [0, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 8, 11, 13, 14, 16, 18, 20, 23] [6, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 11, 12, 21] [11] [0, 12, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 7, 8, 9, 11, 13, 15, 16, 17, 18] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 12, 21] [12] [0, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1, 7, 8, 10, 18, 21, 23] [0, 9, 19, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 6, 9, 11, 12, 15, 19, 20, 22] [1, 3, 7, 8, 10, 13, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 17 [0, 9, 19, 20, 22] [9, 20, 22] [0, 19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 5, 7, 8, 12, 15, 16, 18] [9, 10, 17, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [6, 19] [3, 4, 8, 10, 17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 19, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 8, 10, 17, 21] [10] [3, 4, 8, 17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 11, 13] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18] [1, 3, 6, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [1, 3, 6, 17, 19, 21, 22, 23] [1, 3, 6, 17, 19, 23] [21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16, 21, 23] [23] [1, 3, 10, 13, 16, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [5, 7, 18, 20] [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 15, 16, 19, 21] [5, 7, 9, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 23 [9, 20, 22] [20, 22] [9] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16, 21] [1, 3, 13, 16] [10, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 11, 13, 15, 16, 21, 23] [1, 3, 5, 11, 13, 15, 16, 23] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [1, 10, 12, 13, 21, 23] [10, 12, 13, 23] [1, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [1, 21] [1] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [8, 10, 19, 21, 23] [10, 23] [8, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 11, 14, 15, 18, 19, 20, 21, 22] [1, 3, 5, 10, 13, 16, 17, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 1, 10, 20, 22, 23] [1, 10, 23] [0, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 14, 18, 20, 21, 22] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 20, 22] [20] [0, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 22] [1, 20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 15, 18, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 16, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 20, 23] [23] [1, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [1, 20] [1] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 3 [5, 9, 18, 20, 22] [9, 22] [5, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 9, 10, 11, 13, 14, 22, 23] [4, 6, 7, 8, 15, 17, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [10, 23] [8, 17, 19, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 10, 12, 23] [2, 4, 5, 7, 8, 13, 15, 17, 18, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 17, 19, 21] [8, 19] [17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 8, 12, 19, 22] [1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 16, 17, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 9, 22] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 12, 22, 23] [2, 3, 4, 5, 6, 7, 8, 11, 15, 17, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [1, 9, 10, 22, 23] [0, 18, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 11, 12, 15, 18, 20, 21] [1, 3, 5, 6, 9, 10, 13, 16, 17, 19, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 18, 20, 21] [18] [0, 20, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 16, 17, 18, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 13, 16, 18, 23] [0, 8, 9, 10, 20, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 10, 11, 14, 21, 22] [1, 3, 5, 6, 13, 16, 17, 18, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 6 [0, 8, 9, 10, 20, 21, 22] [10] [0, 8, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 14, 16, 17, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 21, 23] [1, 3, 13, 14, 16, 23] [0, 2, 4, 11, 12, 15, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 2, 4, 11, 12, 15, 21] [2, 4, 15] [0, 11, 12, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18, 21] [2, 4, 6, 8, 9, 15, 17, 19, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 22] [22] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 12, 14, 21] [1, 3, 5, 6, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 20, 21] [21] [0, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 8, 11, 13, 14, 16, 18, 20, 23] [6, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 11, 12, 21] [11] [0, 12, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 7, 8, 9, 11, 13, 15, 16, 17, 18] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 12, 21] [12] [0, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
      intro hK
      refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1, 7, 8, 10, 18, 21, 23] [0, 9, 19, 20, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 6, 9, 11, 12, 15, 19, 20, 22] [1, 3, 7, 8, 10, 13, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 17 [0, 9, 19, 20, 22] [9, 22] [0, 19, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 6, 7, 8, 10, 12, 13, 19, 23] [9, 17, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [6, 19] [3, 4, 8, 10, 17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 19, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 8, 10, 17, 21] [10] [3, 4, 8, 17, 21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 11, 13] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18] [1, 3, 6, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [1, 3, 6, 17, 19, 21, 22, 23] [1, 3, 6, 17, 19, 23] [21, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 10, 13, 16, 21] [1, 3, 13] [10, 16, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 15] [6, 8, 9, 10, 17, 18, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 21, 23] [1, 12, 13] [10, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 11, 12, 13, 14, 16, 18] [6, 8, 9, 10, 17, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [8, 19] [10, 17, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 9, 12, 19, 22] [1, 2, 4, 5, 7, 10, 14, 15, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 22] [3, 7, 9, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 11, 12, 22] [2, 3, 4, 5, 7, 9, 10, 15, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 3, 5, 7, 11, 13, 14, 16, 18] [1, 4, 6, 10, 12, 15, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 11, 13, 14, 16, 18, 20] [6, 8, 9, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 4, 6, 10, 12, 15, 17, 19, 21, 22, 23] [1, 12, 22] [4, 6, 10, 15, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 12, 13, 16, 18, 20, 22] [2, 4, 6, 8, 9, 10, 14, 17, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [4, 6, 10, 15, 17, 19, 21, 23] [4, 15] [6, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 11, 12, 15, 18, 20] [6, 8, 9, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [8] [3, 4, 6, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 11, 22] [1, 3, 4, 6, 7, 10, 13, 14, 16, 17, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 21, 23] [4] [0, 1, 2, 3, 11, 12, 13, 14, 15, 16, 21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 10, 11, 15, 16, 18, 21, 22, 23] [4, 6, 8, 9, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 16, 21] [10, 21] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 22 [1, 3, 5, 11, 13, 15, 16, 21, 23] [1, 3, 5, 11, 13, 15, 16, 23] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [10, 21, 23] [10, 23] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 20 [6, 10, 17, 19, 21, 23] [6, 10, 17, 19, 23] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 1, 20] [22, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 12, 13, 16, 18, 20, 21] [4, 6, 8, 9, 10, 15, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [22, 23] [22] [23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 13, 15, 18, 20, 23] [6, 8, 17, 19, 21, 22] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 9, 18, 20, 22] [5, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 12 [6, 8, 10, 17, 19, 21, 23] [6] [8, 10, 17, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 6, 7, 9, 11, 12, 20, 22] [1, 2, 3, 5, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 4 [1, 3, 6, 8, 10, 13, 16, 19, 21, 23] [6] [1, 3, 8, 10, 13, 16, 19, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 7, 9, 11, 12, 15, 20, 22] [1, 3, 5, 8, 10, 13, 16, 17, 18, 19, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 22 [1, 3, 5, 7, 11, 12, 13, 15, 16, 18, 20, 21, 23] [7, 20] [1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 12, 13, 15, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20, 22] (by decide)
  intro hK
  refine L_lib_29334.split hK 9 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23] [2, 4, 7, 14, 20] [0, 1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 16, 18, 19, 21, 23] [2, 4, 6, 7, 9, 14, 17, 20] (by decide)
  intro hK
  refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] [15] [0, 1, 3, 5, 11, 12, 13, 16, 18, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 8, 10, 11, 13, 14, 16, 18, 19, 21, 22, 23] [4, 6, 7, 9, 15, 17, 20] (by decide)
  intro hK
  refine L_lib_29334.split hK 10 [1, 9, 22] [22] [1, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 12, 13, 16, 18, 21, 23] [0, 1, 3, 5, 11, 12, 13, 16, 18, 23] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20, 23] [2, 4, 6, 8, 10, 14, 15, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [1, 10, 12, 13, 23] [15, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 16, 18, 22, 23] [2, 4, 6, 8, 9, 11, 14, 15, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [15, 21] [15] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 7, 10, 12, 14, 15, 18, 22] [6, 8, 9, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 16, 19, 21, 23] [1, 3, 10, 13, 16, 23] [8, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 10, 11, 12, 13, 16, 22, 23] [5, 7, 8, 9, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 19, 21] [8, 19] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 15, 19, 22] [1, 3, 5, 7, 10, 12, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] [1, 3, 5, 11, 13, 15, 16, 18, 23] [12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14, 21] [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [12, 21] [12] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 10, 20, 22, 23] [0, 7] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 12, 14, 21] [1, 3, 5, 6, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 7] [7] [0] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 10, 19, 21] [10] [8, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 15, 21, 22] [1, 3, 5, 10, 11, 13, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 1, 23] [20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 8, 11, 13, 18, 19, 21, 23] [6, 7, 9, 10, 17, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [20, 22] [22] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 13, 15, 18, 20, 23] [6, 8, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [10, 23] [8, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 10, 12, 22, 23] [1, 2, 4, 5, 6, 8, 9, 11, 14, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [8, 17, 19, 21] [8, 19] [17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 8, 12, 19] [1, 2, 4, 6, 7, 9, 10, 11, 13, 14, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [9, 22] [5, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 9, 10, 11, 13, 14, 22, 23] [4, 6, 7, 8, 15, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 9, 22] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 12, 22, 23] [2, 3, 4, 5, 6, 7, 8, 11, 15, 17, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [1, 9, 10, 22, 23] [0, 18, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 11, 12, 15, 18, 20, 21] [1, 3, 5, 6, 9, 10, 13, 16, 17, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 18, 20, 21] [18] [0, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 16, 17, 18, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 20, 21] [21] [0, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 8, 11, 13, 14, 16, 18, 20, 23] [6, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [8, 19, 23] [7, 10, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 8, 11, 13, 14, 16, 19, 22, 23] [6, 7, 9, 17, 18, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 10, 20, 21] [10] [7, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 5, 10, 11, 13, 15] [6, 8, 9, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1, 7, 8, 10, 18, 21, 23] [0, 9, 19, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 6, 9, 11, 12, 15, 19, 20, 22] [1, 3, 7, 8, 10, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 17 [0, 9, 19, 20, 22] [9, 20, 22] [0, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 5, 7, 8, 12, 15, 16, 18] [9, 10, 17, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [6, 19] [3, 4, 8, 10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 19, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 8, 10, 17, 21] [10] [3, 4, 8, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 11, 13] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 19] [1, 3, 5, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 13, 16, 18, 23] [0, 8, 9, 10, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 10, 11, 14, 21, 22] [1, 3, 5, 6, 13, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 8, 9, 10, 20, 21, 22] [10] [0, 8, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 14, 16, 17, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18] [1, 3, 6, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 3, 6, 17, 19, 21, 22, 23] [1, 3, 6, 17, 19, 23] [21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 10 [1, 9] [9] [1] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 16, 19, 21, 23] [1, 3, 13, 16, 23] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 12, 13, 14, 15, 16, 22, 23] [5, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] [1, 3, 5, 11, 13, 15, 16, 18, 23] [12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 12, 13, 16, 18, 21, 23] [1, 3, 5, 13, 16, 18, 23] [0, 11, 12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 11, 12, 21] [11] [0, 12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 19, 21, 22] [1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 12, 21] [12] [0, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [22] [0, 1, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20] [2, 4, 6, 8, 12, 15, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 22] [3, 7, 9, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 11, 22] [3, 4, 6, 7, 9, 10, 13, 14, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [12, 23] [1, 10, 13, 15, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 12, 14, 16, 18, 22, 23] [6, 8, 9, 10, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 10, 19, 21] [8] [10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 12, 14, 20, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 19, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [23] [8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 11, 12, 23] [3, 4, 6, 8, 9, 10, 16, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [23] [7, 8, 10, 19, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 12, 13, 14, 15, 16, 23] [6, 7, 8, 9, 10, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 3, 4, 5, 7, 11, 12, 15, 16, 18, 23] [1, 6, 10, 13, 14, 17, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 11, 12, 15, 16, 18, 20, 23] [6, 8, 9, 10, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 6, 10, 13, 14, 17, 19, 21, 22] [1, 13, 14, 17] [6, 10, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 11, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [6, 10, 19, 21, 22] [6] [10, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 13, 14, 19, 21, 22, 23] [6, 7, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [10, 19, 21, 22] [22] [10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 11, 12, 13, 18, 20, 22] [6, 8, 9, 10, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [10, 19, 21] [21] [10, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 12, 13, 16, 18, 20, 21, 23] [2, 4, 6, 8, 9, 10, 15, 17, 19] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 19, 21] [21] [10, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21] [21] [8, 10, 17, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 9, 11, 12, 21, 22] [1, 2, 3, 5, 7, 10, 14, 16, 17, 18, 19, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [8, 10, 17, 19] [8] [10, 17, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 8, 9, 12, 22] [1, 2, 4, 5, 7, 10, 15, 17, 18, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [8] [3, 4, 6, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 8, 9, 11, 22] [1, 3, 4, 6, 7, 10, 13, 14, 16, 17, 19, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [10, 19] [10] [19] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 9 [0, 21] [21] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 5, 7, 10, 11, 14, 16, 18, 20, 22] [6, 8, 9, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 22 [12, 21] [21] [12] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 4 [10, 19] [10] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 12, 14, 19, 22] [1, 3, 5, 7, 10, 13, 15, 16, 17, 18, 20, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 19] [10] [19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 15, 21] [1, 3, 5, 6, 7, 12, 13, 16, 17, 19, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 10, 19, 21] [8, 10, 21] [19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 15, 19, 20, 22] [1, 3, 5, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 13, 15, 21] [1, 10, 13, 21] [15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 15, 19, 22] [1, 3, 5, 7, 10, 12, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [12, 21] [21] [12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 21] [21] [0] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 7, 10, 12, 14, 15, 18, 22] [6, 8, 9, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [10, 17, 19] [10, 19] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 8, 9, 10, 12, 19, 21, 23] [3, 4, 5, 6, 7, 13, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 23] [0, 1, 23] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 8, 11, 13, 18, 19, 21, 23] [6, 7, 9, 10, 17, 20, 22] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 14, 15, 16, 18, 22] [6, 8, 17, 19, 20, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21, 23] [23] [8, 10, 17, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 5, 7, 9, 12, 18, 20, 22, 23] [1, 3, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21] (by decide)
  intro hK
  refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 16, 19, 21, 23] [23] [1, 3, 8, 10, 13, 16, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 23] [1, 3, 5, 6, 8, 10, 13, 15, 16, 17, 19, 20, 21, 22] (by decide)
  intro hK
  refine L_lib_29334.split hK 9 [0, 1, 3, 5, 11, 12, 13, 16, 18, 21, 23] [5, 18] [0, 1, 3, 11, 12, 13, 16, 21, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 6, 8, 10, 11, 12, 13, 15, 16, 19, 21] [5, 7, 9, 17, 18, 20] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [7, 9, 20, 22] [22] [7, 9, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 11, 12, 13, 16, 21, 23] [0, 1, 3, 11, 12, 13, 16] [21, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 16, 18, 20] [2, 4, 6, 8, 10, 15, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 16, 19, 21] [1, 3, 13, 16] [8, 10, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [21, 23] [23] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] [1, 3, 5, 11, 13, 15, 16, 18, 23] [12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [1, 10, 12, 13, 23] [15, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 16, 18, 22, 23] [2, 4, 6, 8, 9, 11, 14, 15, 17, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [15, 21] [15] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 7, 11, 13, 15, 18] [6, 8, 10, 17, 19, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 10, 19, 21] [8, 19] [10, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 15, 19, 22] [1, 3, 5, 7, 10, 12, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 10, 11, 12, 13, 16, 22, 23] [5, 7, 8, 9, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [12, 21] [12] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 10, 20, 22, 23] [0, 7] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 12, 14, 21] [1, 3, 5, 6, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 7] [7] [0] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21] [8, 19] [10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 8, 12, 19] [1, 2, 4, 6, 7, 9, 10, 11, 13, 14, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 12 [10, 17, 21] [10] [17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 10, 12, 22, 23] [1, 2, 4, 5, 6, 8, 9, 11, 14, 16, 17, 18, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 18 [8, 10, 19, 21] [10] [8, 19, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 15, 21, 22] [1, 3, 5, 10, 11, 13, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [0, 22] [1, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 15, 18, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 16, 17, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 20, 23] [23] [1, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 20] [1] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [9, 22] [5, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 9, 10, 11, 13, 14, 22, 23] [4, 6, 7, 8, 15, 17, 19, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 9, 22] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 9, 10, 12, 22, 23] [2, 3, 4, 5, 6, 7, 8, 11, 15, 17, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [1, 9, 10, 22, 23] [0, 18, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 11, 12, 15, 18, 20, 21] [1, 3, 5, 6, 9, 10, 13, 16, 17, 19, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 18, 20, 21] [18] [0, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 16, 17, 18, 19, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 19 [0, 20, 21] [21] [0, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 7, 8, 11, 13, 14, 16, 18, 20, 23] [6, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [8, 19, 23] [7, 10, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 5, 8, 11, 13, 14, 16, 19, 22, 23] [6, 7, 9, 17, 18, 20, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 5 [7, 10, 20, 21] [10] [7, 20, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 5, 10, 11, 13, 15] [6, 8, 9, 17, 18, 19, 21] (by decide)
    intro hK
    refine L_lib_29334.split hK 17 [0, 1, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23] [1, 7, 8, 10, 18, 21, 23] [0, 9, 19, 20, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 6, 9, 11, 12, 15, 19, 20, 22] [1, 3, 7, 8, 10, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 17 [0, 9, 19, 20, 22] [9, 22] [0, 19, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 5, 6, 7, 8, 10, 12, 13, 19, 23] [9, 17, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [6, 19] [3, 4, 8, 10, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 6, 9, 11, 19, 20, 22] [1, 3, 4, 5, 7, 8, 10, 13, 14, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 2 [3, 4, 8, 10, 17, 21] [10] [3, 4, 8, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 10, 11, 13] [5, 6, 7, 8, 9, 17, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 0 [1, 2, 6, 8, 10, 13, 17, 19, 21] [6, 8, 19] [1, 2, 10, 13, 17, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 6, 8, 19] [1, 3, 5, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 1, 8, 9, 10, 13, 16, 18, 20, 21, 22, 23] [1, 13, 16, 18, 23] [0, 8, 9, 10, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 10, 11, 14, 21, 22] [1, 3, 5, 6, 13, 16, 17, 18, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 6 [0, 8, 9, 10, 20, 21, 22] [10] [0, 8, 9, 20, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 8, 9, 12, 15, 21, 22] [1, 3, 5, 6, 10, 13, 14, 16, 17, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18] [1, 3, 6, 17, 19, 21, 22, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [1, 3, 6, 17, 19, 21, 22, 23] [1, 3, 6, 17, 19, 23] [21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 12, 14, 20, 21, 22] [1, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 1 [0, 3, 7, 9, 18, 20, 22] [0, 22] [3, 7, 9, 18, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 11, 12, 22] [2, 3, 4, 5, 7, 9, 10, 15, 16, 17, 18, 20, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 4 [1, 3, 8, 10, 13, 16, 19, 21] [1, 3, 13] [8, 10, 16, 19, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 11, 13, 14, 22] [6, 7, 9, 10, 17, 18, 19, 20, 21, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 4 [8, 10, 16, 19, 21] [8, 10, 19, 21] [16] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29334.split hK 22 [1, 3, 5, 11, 12, 13, 15, 16, 18, 21, 23] [1, 3, 5, 11, 13, 15, 16, 18, 23] [12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 14, 19, 21] [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 1, 3, 11, 12, 13, 16, 21, 23] [1, 3, 13, 16, 23] [0, 11, 12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 9, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 11, 12, 21] [11] [0, 12, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 12, 14, 19, 21, 22] [1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 9 [0, 12, 21] [12] [0, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 14, 15, 19, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 22, 23] [22] [0, 1, 20, 23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 9, 10, 11, 13, 16, 18, 20] [2, 4, 6, 8, 12, 15, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [1, 3, 5, 7, 11, 13, 14, 16, 17, 18, 23] [0, 2, 4, 6, 10, 12, 15, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 15, 19, 21] [1, 3, 5, 7, 11, 13, 14, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 2, 4, 6, 10, 12, 15, 19, 21, 22] [6] [0, 2, 4, 10, 12, 15, 19, 21, 22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 8, 10, 11, 13, 14, 19, 21, 22, 23] [6, 7, 17, 18, 20] (by decide)
    intro hK
    refine L_lib_29334.split hK 22 [12, 21] [12] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29334.split hK 4 [8, 10, 19, 21] [8, 10, 21] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 10, 11, 14, 21] [1, 3, 5, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 18 [8, 10, 19, 21] [8, 10, 21] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 9, 12, 15, 19, 20, 22] [1, 3, 5, 8, 10, 11, 13, 14, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [1, 10, 12, 13, 21, 23] [15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 15, 19, 22] [1, 3, 5, 7, 10, 12, 13, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 9 [0, 21] [21] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 5, 7, 10, 12, 14, 15, 18, 22] [6, 8, 9, 17, 19, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 12 [8, 10, 17, 19, 21] [8, 10, 19, 21] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 8, 9, 10, 12, 19, 21, 23] [3, 4, 5, 6, 7, 13, 15, 16, 17] (by decide)
      intro hK
      refine L_lib_29334.split hK 23 [7, 9, 20] [20] [7, 9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 12, 13, 14, 15, 16, 18] [4, 6, 8, 10, 17, 19, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 8, 10, 19, 20, 21, 23] [8, 10, 19, 21, 23] [7, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 8, 10, 11, 13, 15, 16, 19, 21, 23] [2, 4, 6, 7, 9, 12, 14, 17, 18, 20, 22] (by decide)
      intro hK
      refine L_lib_29334.split hK 16 [7, 18] [18] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 12, 15, 20, 22] [1, 3, 6, 8, 10, 13, 14, 16, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 5 [7, 20] [20] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 9, 11, 14, 20, 22] [1, 3, 6, 7, 8, 10, 13, 16, 17, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [0, 1, 20, 23] [0, 1] [20, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 2, 4, 8, 11, 15, 16, 19, 21] [5, 6, 7, 9, 10, 17, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 21 [20, 23] [20] [23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 11, 14, 15, 16, 18, 22] [6, 8, 17, 19, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 2 [3, 4, 6, 8, 10, 17, 19, 21] [6, 8, 10, 19, 21] [3, 4, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 6, 8, 10, 11, 19, 21] [1, 3, 4, 5, 7, 9, 12, 13, 15, 17, 18, 20, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 7, 9, 18, 20] [9] [3, 7, 18, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 12, 13, 15, 18, 22] [1, 6, 8, 9, 10, 17, 19, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 1 [3, 7, 18, 20] [18] [3, 7, 20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 3, 7, 9, 11, 14, 16, 20, 22] [1, 4, 6, 8, 10, 17, 18, 19, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [0, 1, 9, 10, 18, 20, 21, 22, 23] [0, 9, 10, 20, 22] [1, 18, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 14, 19, 20, 22] [1, 3, 5, 7, 8, 12, 13, 16, 17, 18, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 18, 21, 23] [18] [1, 21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 5, 11, 12, 14, 18, 19] [1, 3, 6, 7, 9, 10, 13, 15, 16, 17, 20, 21, 22, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [1, 21, 23] [1] [21, 23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 19, 22] [6, 7, 9, 10, 17, 20, 21, 23] (by decide)
      intro hK
      refine L_lib_29334.split hK 19 [21, 23] [23] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 19, 23] [1, 3, 5, 7, 8, 9, 10, 13, 16, 17, 18, 20, 21] (by decide)
      intro hK
      refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 7, 10, 20, 23] [0, 22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 12, 14, 19, 21, 22] [1, 3, 5, 7, 8, 10, 13, 16, 17, 18, 20, 23] (by decide)
      intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 6, 8, 11, 14, 19, 22] [1, 3, 5, 7, 9, 10, 13, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 10, 12, 13, 15, 21, 23] [10, 12, 13, 15, 23] [1, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 18, 23] [6, 8, 9, 17, 19, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 7 [1, 21] [1] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 3, 5, 7, 10, 12, 13, 14, 16, 18] [2, 4, 6, 8, 9, 15, 17, 19, 20, 21, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [8, 10, 19, 21] [8, 19] [10, 21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 15, 19, 22] [1, 3, 5, 7, 10, 12, 13, 16, 17, 18, 21, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 4 [10, 21] [10] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 12, 14] [1, 3, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [0, 1, 20, 23] [0, 23] [1, 20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 15, 21, 23] [1, 3, 5, 7, 9, 10, 13, 14, 16, 17, 18, 19, 20, 22] (by decide)
    intro hK
    refine L_lib_29334.split hK 21 [1, 20] [1] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 1, 2, 3, 4, 12, 13, 15, 16, 21] [6, 7, 9, 10, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 1, 7, 10, 20, 22, 23] [1, 10, 20, 22, 23] [0, 7] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 9, 11, 12, 14, 21] [1, 3, 5, 6, 8, 10, 13, 16, 17, 18, 19, 20, 22, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 8 [0, 7] [7] [0] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 10, 11, 12, 15, 21, 22] [1, 3, 5, 6, 7, 8, 13, 16, 17, 18, 20, 23] (by decide)
    intro hK
    refine L_lib_29334.split hK 20 [0, 2, 4, 10, 12, 15, 19, 21, 22] [0, 2, 4, 12, 15, 21, 22] [10, 19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29334.leaf M h hK [0, 2, 4, 7, 11, 12, 15, 18, 20, 21, 22] [1, 3, 5, 6, 8, 9, 10, 13, 14, 16, 17, 19, 23] (by decide)
    intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 8, 9, 11, 14, 21, 22] [1, 3, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 20, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 23 [7, 9, 20] [20] [7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 1, 3, 4, 11, 12, 13, 16] [5, 6, 8, 10, 17, 19, 20, 21, 22, 23] (by decide)
  intro hK
  refine L_lib_29334.split hK 3 [5, 7, 9, 18, 20, 22] [5, 7, 9, 18] [20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 23] (by decide)
  intro hK
  exact L_lib_29334.leaf M h hK [0, 2, 4, 11, 12, 15, 16] [1, 3, 6, 8, 9, 10, 13, 17, 19, 20, 21, 22, 23] (by decide)
