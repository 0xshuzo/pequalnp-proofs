import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29311

def Nl : List (List ℕ) := [[1, 9], [2, 11], [3, 4], [4, 5], [5, 6], [6, 13], [7, 14], [8, 16], [0, 17], [1, 10], [1, 2], [2, 12], [2, 3], [6, 7], [7, 15], [7, 8], [0, 8], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 18 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 18) :
    ∃ w, w < 18 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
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
    refine (List.toFinset_card_le _).trans ?_
    interval_cases v <;> decide
  omega

def Y0 (v : ℕ) : List ℕ := (List.range 18).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := (List.range 18).map (fun v => (v, Y0 v))

theorem init (M : List (List ℕ)) (h : Hyp M) : AK M K0 := by
  intro x hx
  simp only [K0, List.mem_map, List.mem_range] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h v hv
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
  X.all (fun v => (decide (v < 18) && (Nl.getD v []).any (fun w => X.contains w)) ||
    K.any (fun f => f.1 == v && f.2.all (fun w => X.contains w)))

theorem cl_ok (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (X : List ℕ)
    (hc : cl K X = true) : ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  have := List.all_eq_true.1 hc v hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem, List.all_eq_true, beq_iff_eq] at this
  rcases this with ⟨hv18, w, hwN, hwX⟩ | ⟨f, hf, rfl, hsub⟩
  · exact ⟨w, hwX, (h v hv18).1 w hwN⟩
  · obtain ⟨w, hwY, hwM⟩ := hK f hf
    exact ⟨w, hsub w hwY, hwM⟩

def chk (K : List (ℕ × List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 5 && B.contains 12 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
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
  have hp : ∀ i, f^[i] 5 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 12 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 5, fun i => g^[i] 12, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_29311

theorem PEqualNP.Outside.L_lib_29311 : (
  let N : List (List ℕ) := [[1, 9], [2, 11], [3, 4], [4, 5], [5, 6], [6, 13], [7, 14], [8, 16], [0, 17], [1, 10], [1, 2], [2, 12], [2, 3], [6, 7], [7, 15], [7, 8], [0, 8], [0, 1]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by

  intro N M hlen h
  have hK := L_lib_29311.init M h
  refine L_lib_29311.split hK 3 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 11, 12, 17] [0, 2, 6, 7, 8, 9, 10, 13, 14, 15, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 8, 9, 10] [1, 3, 11, 12, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 3 [0, 2, 6, 7, 8, 9, 10, 13, 14, 15, 16] [6, 8, 14, 15] [0, 2, 7, 9, 10, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 13, 16] [1, 3, 6, 8, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 11 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] [1, 5, 6, 8, 14, 15, 17] [0, 3, 4, 7, 9, 10, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 11, 14, 15, 17] [0, 2, 3, 7, 9, 10, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 11 [0, 3, 4, 7, 9, 10, 13, 16] [4] [0, 3, 7, 9, 10, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 4, 5, 6, 8, 11, 14, 15, 17] [0, 2, 3, 7, 9, 10, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 12 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17] [1, 11, 17] [0, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] [1, 11, 12, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 12 [0, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16] [4, 6, 8, 14, 15] [0, 5, 7, 9, 10, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 3, 5, 7, 9, 10, 13, 16] [1, 4, 6, 8, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 1 [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17] [4, 5, 6, 8, 14, 15, 17] [0, 3, 7, 9, 10, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 4, 5, 6, 8, 14, 15, 17] [0, 2, 3, 7, 9, 10, 11, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 2 [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [0, 5, 7, 9, 10, 13, 16] [1, 6, 8, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 5, 7, 9, 10, 13, 16] [1, 3, 4, 6, 8, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 10 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17] [0, 5, 7, 9, 13, 16] [3, 4, 6, 8, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 7, 9, 10, 13, 16] [1, 2, 3, 4, 6, 8, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 10 [3, 4, 6, 8, 11, 12, 14, 15, 17] [3, 4] [6, 8, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 3, 4, 5, 7, 9, 10, 13, 16] [1, 2, 6, 8, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 9 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] [0, 5, 7, 13, 16] [2, 3, 4, 6, 8, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 7, 9, 13, 16] [1, 2, 3, 4, 6, 8, 10, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 9 [2, 3, 4, 6, 8, 11, 12, 14, 15, 17] [3, 4] [2, 6, 8, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 3, 4, 5, 7, 9, 13, 16] [1, 2, 6, 8, 10, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 0 [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17] [3, 4, 5, 7, 13, 16] [2, 6, 8, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 3, 4, 5, 7, 13, 16] [1, 2, 6, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 17 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] [4, 5, 6, 8, 14, 15] [2, 3, 7, 9, 10, 11, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [4, 5, 6, 8, 14, 15, 17] [0, 1, 2, 3, 7, 9, 10, 11, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 8 [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16] [4, 5, 6, 14, 15] [1, 2, 3, 7, 9, 10, 11, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [4, 5, 6, 8, 14, 15] [0, 1, 2, 3, 7, 9, 10, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 16 [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17] [3, 4, 5, 7, 13] [1, 2, 6, 9, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [3, 4, 5, 7, 13, 16] [0, 1, 2, 6, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17] [3, 4, 5, 13] [0, 1, 2, 6, 9, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [3, 4, 5, 7, 13] [0, 1, 2, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 15 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17] [4, 5, 6, 14] [0, 1, 2, 3, 9, 10, 11, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [4, 5, 6, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 13 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 16, 17] [3, 4, 5] [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [3, 4, 5, 13] [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17] [4, 5, 6] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [4, 5, 6, 14] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [3, 4] [0, 1, 2, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [3, 4, 5] [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 6 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 15, 16, 17] [4, 5] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [4, 5, 6] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 3 [0, 2, 7, 9, 10, 13, 16] [0] [2, 7, 9, 10, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29311.split hK 17 [2, 3, 7, 9, 10, 11, 12, 13, 16] [2, 7] [3, 9, 10, 11, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 7, 8, 17] [0, 1, 3, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 9, 10, 11, 12, 13, 16] [9, 10] [3, 11, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 7, 8, 9, 10, 17] [0, 1, 3, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 11, 12, 13, 16] [11] [3, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 11, 14, 15, 17] [0, 1, 3, 7, 9, 10, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 12, 13, 16] [13] [3, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 13, 17] [0, 1, 2, 3, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 12, 16] [16] [3, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 16, 17] [0, 1, 2, 3, 9, 10, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [0, 3, 7, 9, 10, 13, 16] [0, 7, 13, 16] [3, 9, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 11, 13, 16] [2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [3, 9, 10] [9] [3, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 9, 11, 13, 16] [2, 3, 4, 6, 8, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [3, 10] [10] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 10, 11, 13, 16] [2, 3, 4, 6, 8, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [1, 2, 6, 9, 10, 11, 12, 14, 15, 17] [1, 2] [6, 9, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 7, 13, 16] [0, 3, 6, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [6, 9, 10, 11, 12, 14, 15, 17] [6] [9, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [9, 10, 11, 12, 14, 15, 17] [9, 10] [11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 7, 9, 10, 16] [0, 1, 3, 8, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [11, 12, 14, 15, 17] [11] [12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 5, 7, 11, 13, 16] [0, 1, 2, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [12, 14, 15, 17] [14] [12, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 14, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [12, 15, 17] [15] [12, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 15, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [12, 17] [17] [12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 11, 13, 16, 17] [0, 2, 4, 6, 8, 9, 10, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 12] [12] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 11, 13, 16] [2, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 12 [0, 5, 7, 9, 10, 13, 16] [0, 9, 10, 16] [5, 7, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 4, 5, 6, 7, 8, 17] [0, 1, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 12 [5, 7, 13] [7, 13] [5] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 3, 5, 6, 8, 14, 15] [7, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [0, 3, 7, 9, 10, 12, 13, 16] [0, 7, 13, 16] [3, 9, 10, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 13, 16] [2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 9, 10, 12] [9] [3, 10, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 9, 13, 16] [2, 3, 4, 6, 8, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 10, 12] [10] [3, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 10, 13, 16] [2, 3, 4, 6, 8, 9, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 1, 2, 6, 9, 10, 11, 12, 14, 15, 17] [1, 2] [0, 6, 9, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 7, 13] [0, 3, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 6, 9, 10, 11, 12, 14, 15, 17] [6] [0, 9, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 9, 10, 11, 12, 14, 15, 17] [9, 10] [0, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 7, 9, 10] [0, 1, 3, 8, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 11, 12, 14, 15, 17] [11] [0, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 7, 11] [0, 1, 3, 8, 9, 10, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 12, 14, 15, 17] [14] [0, 12, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 14] [0, 1, 2, 3, 8, 9, 10, 11, 12, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 12, 15, 17] [15] [0, 12, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 15] [0, 1, 2, 3, 8, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 12, 17] [17] [0, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 11, 13, 17] [0, 2, 4, 6, 8, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 16, 17] [0, 1, 11] [2, 8, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 11, 13] [2, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [2, 8, 9, 10, 12, 14, 15, 16, 17] [2] [8, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 13] [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [8, 9, 10, 12, 14, 15, 16, 17] [8] [9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 8, 11, 13] [2, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [9, 10, 12, 14, 15, 16, 17] [9] [10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 9, 11, 13] [2, 4, 6, 7, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [10, 12, 14, 15, 16, 17] [10] [12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 10, 11, 13] [2, 4, 6, 7, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [12, 14, 15, 16, 17] [14, 15] [12, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 8, 11, 13, 14, 15] [2, 4, 6, 7, 9, 10, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [12, 16, 17] [16, 17] [12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 8, 11, 13, 16, 17] [0, 2, 4, 6, 7, 9, 10, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [0, 1, 2, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [0, 1, 11] [2, 7, 8, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 11] [2, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [2, 7, 8, 9, 10, 12, 14, 15, 16, 17] [2] [7, 8, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5] [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 8, 9, 10, 12, 14, 15, 16, 17] [8] [7, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 8, 11] [2, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 9, 10, 12, 14, 15, 16, 17] [9] [7, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 9, 11] [2, 4, 6, 7, 10, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 10, 12, 14, 15, 16, 17] [10] [7, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 10, 11] [2, 4, 6, 7, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 12, 14, 15, 16, 17] [14, 15] [7, 12, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 8, 11, 14, 15] [2, 4, 6, 7, 9, 10, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 12, 16, 17] [16, 17] [7, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 8, 11, 16, 17] [0, 2, 4, 6, 7, 9, 10, 12, 13, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 2, 3, 7, 9, 10, 11, 12, 13, 16] [2, 7] [1, 3, 9, 10, 11, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 7, 8] [0, 1, 3, 9, 10, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 9, 10, 11, 12, 13, 16] [9, 10] [1, 3, 11, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 7, 8, 9, 10] [0, 1, 3, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 11, 12, 13, 16] [11] [1, 3, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 7, 8, 11] [0, 1, 3, 9, 10, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 12, 13, 16] [12] [1, 3, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 11, 13, 16] [2, 4, 6, 8, 9, 10, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 13, 16] [13] [1, 3, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 13] [0, 1, 2, 3, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 16] [16] [1, 3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 16] [0, 1, 2, 3, 9, 10, 11, 12, 13, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [0, 1, 2, 3, 9, 10, 11, 12, 13, 16, 17] [0, 2, 9, 10, 12, 16] [1, 3, 11, 13, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 8, 11, 13, 17] [0, 2, 4, 6, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [1, 3, 11, 13, 17] [1, 11] [3, 13, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 5, 7, 8, 13, 17] [0, 1, 2, 4, 6, 9, 10, 11, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [3, 13, 17] [13] [3, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [1, 6, 8, 11, 12, 14, 15, 17] [1, 11, 12] [6, 8, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 4, 5, 6, 7, 8, 17] [0, 1, 2, 9, 10, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 8, 14, 15, 17] [8] [6, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 5, 7, 8, 13] [3, 4, 6, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 14, 15, 17] [17] [6, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 5, 7, 9, 10, 13, 16, 17] [1, 3, 4, 6, 8, 11, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [6, 8, 11, 12, 14, 15, 17] [8] [6, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 7, 8, 9, 10, 13] [1, 2, 3, 4, 6, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [6, 11, 12, 14, 15, 17] [11, 12] [6, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 7, 8, 17] [0, 3, 9, 10, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [6, 14, 15, 17] [17] [6, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 7, 9, 10, 13, 16, 17] [1, 2, 3, 4, 6, 8, 11, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3] [1] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 7, 8, 13] [0, 3, 6, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [3, 17] [3] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 7, 8, 13, 17] [0, 3, 6, 9, 10, 11, 12, 14, 15, 16] (by decide)
    intro hK
    exact L_lib_29311.leaf M h hK [3, 4, 5, 7, 8, 13] [0, 1, 2, 6, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 3 [2, 7, 9, 10, 13, 16] [2] [7, 9, 10, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29311.split hK 11 [0, 3, 7, 9, 10, 13, 16] [0, 7] [3, 9, 10, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 11] [2, 3, 9, 10, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [3, 9, 10, 13, 16] [9] [3, 10, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 9, 11] [2, 3, 10, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [3, 10, 13, 16] [10] [3, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 10, 11] [2, 3, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [3, 13, 16] [13] [3, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 11, 13] [2, 3, 9, 10, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [3, 16] [16] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 11, 16] [2, 3, 9, 10, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [6, 8, 11, 12, 14, 15, 17] [6, 8] [11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10] [1, 2, 3, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [11, 12, 14, 15, 17] [11] [12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 3, 5, 7, 9, 10, 11, 13, 16] [1, 2, 4, 6, 8, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [12, 14, 15, 17] [14] [12, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 14] [1, 2, 3, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [12, 15, 17] [15] [12, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 15] [1, 2, 3, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [12, 17] [17] [12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 17] [1, 2, 3, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 12 [0, 5, 7, 9, 10, 13, 16] [0, 9, 10, 16] [5, 7, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 3, 5, 6, 7, 8, 17] [0, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 12 [5, 7, 13] [7, 13] [5] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 3, 5, 6, 8, 14, 15, 17] [0, 7, 9, 10, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [0, 3, 7, 9, 10, 12, 13, 16] [0, 7] [3, 9, 10, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8] [2, 3, 9, 10, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 9, 10, 12, 13, 16] [9] [3, 10, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 10, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 10, 12, 13, 16] [10] [3, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 10] [2, 3, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 12, 13, 16] [13] [3, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 13] [2, 3, 9, 10, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 12, 16] [16] [3, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 16] [2, 3, 9, 10, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 9 [2, 6, 8, 11, 12, 14, 15, 17] [6, 8] [2, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9] [1, 2, 3, 10, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 9 [2, 11, 12, 14, 15, 17] [11] [2, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 3, 5, 7, 9, 11, 13, 16] [1, 2, 4, 6, 8, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 9 [2, 12, 14, 15, 17] [14] [2, 12, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 14] [1, 2, 3, 10, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 9 [2, 12, 15, 17] [15] [2, 12, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 15] [1, 2, 3, 10, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 9 [2, 12, 17] [17] [2, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 17] [1, 2, 3, 10, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [2, 3, 7, 9, 10, 11, 12, 13, 16] [2, 9, 10, 12] [3, 7, 11, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 11, 13, 16] [2, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 7, 11, 13, 16] [7] [3, 11, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 17] [0, 1, 2, 3, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 11, 13, 16] [13] [3, 11, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 13, 17] [0, 1, 2, 3, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 11, 16] [16] [3, 11] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 16, 17] [0, 1, 2, 3, 9, 10, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 0 [2, 6, 8, 10, 11, 12, 14, 15, 17] [6, 8] [2, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8] [1, 2, 3, 9, 10, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 0 [2, 10, 11, 12, 14, 15, 17] [11] [2, 10, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 3, 5, 7, 11, 13, 16] [1, 2, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 0 [2, 10, 12, 14, 15, 17] [14] [2, 10, 12, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 14] [1, 2, 3, 9, 10, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 0 [2, 10, 12, 15, 17] [15] [2, 10, 12, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 15] [1, 2, 3, 9, 10, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 0 [2, 10, 12, 17] [17] [2, 10, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 17] [1, 2, 3, 9, 10, 11, 12] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [1, 2, 6, 9, 10, 11, 12, 14, 15, 17] [1, 11] [2, 6, 9, 10, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 11, 13, 16] [0, 2, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 6, 9, 10, 12, 14, 15, 17] [6] [2, 9, 10, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 9, 10, 12, 14, 15, 17] [9] [2, 10, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 9, 11, 13, 16] [0, 2, 4, 6, 8, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 10, 12, 14, 15, 17] [10] [2, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 10, 11, 13, 16] [0, 2, 4, 6, 8, 9, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 12, 14, 15, 17] [14] [2, 12, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 14, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 12, 15, 17] [15] [2, 12, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 15, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 12, 17] [17] [2, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 11, 13, 16, 17] [0, 2, 4, 6, 8, 9, 10, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 1, 2, 6, 9, 10, 11, 12, 14, 15, 17] [1, 11] [0, 2, 6, 9, 10, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 11, 13] [0, 2, 4, 6, 8, 9, 10, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 2, 6, 9, 10, 12, 14, 15, 17] [6] [0, 2, 9, 10, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 2, 9, 10, 12, 14, 15, 17] [9] [0, 2, 10, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 9, 11, 13] [0, 2, 4, 6, 8, 10, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 2, 10, 12, 14, 15, 17] [10] [0, 2, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 10, 11, 13] [0, 2, 4, 6, 8, 9, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 2, 12, 14, 15, 17] [14] [0, 2, 12, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 14] [0, 1, 2, 3, 8, 9, 10, 11, 12, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 2, 12, 15, 17] [15] [0, 2, 12, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 15] [0, 1, 2, 3, 8, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 2, 12, 17] [17] [0, 2, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 11, 13, 17] [0, 2, 4, 6, 8, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 16, 17] [0, 1, 11] [2, 8, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 11, 13] [2, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [2, 8, 9, 10, 12, 14, 15, 16, 17] [8] [2, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 8, 11, 13] [2, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [2, 9, 10, 12, 14, 15, 16, 17] [9] [2, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 9, 11, 13] [0, 2, 4, 6, 7, 8, 10, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [2, 10, 12, 14, 15, 16, 17] [10] [2, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 10, 11, 13] [0, 2, 4, 6, 7, 8, 9, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [2, 12, 14, 15, 16, 17] [14, 15] [2, 12, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 8, 11, 13, 14, 15] [2, 4, 6, 7, 9, 10, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [2, 12, 16, 17] [16, 17] [2, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 8, 11, 13, 16, 17] [0, 2, 4, 6, 7, 9, 10, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [0, 1, 2, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [0, 1, 11] [2, 7, 8, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 11] [2, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [2, 7, 8, 9, 10, 12, 14, 15, 16, 17] [8] [2, 7, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 8, 11] [2, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [2, 7, 9, 10, 12, 14, 15, 16, 17] [9] [2, 7, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 9, 11] [0, 2, 4, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [2, 7, 10, 12, 14, 15, 16, 17] [10] [2, 7, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 10, 11] [0, 2, 4, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [2, 7, 12, 14, 15, 16, 17] [14, 15] [2, 7, 12, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 8, 11, 14, 15] [2, 4, 6, 7, 9, 10, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [2, 7, 12, 16, 17] [16, 17] [2, 7, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 8, 11, 16, 17] [0, 2, 4, 6, 7, 9, 10, 12, 13, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 2, 3, 7, 9, 10, 11, 12, 13, 16] [2, 9, 10, 12] [1, 3, 7, 11, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 11, 13, 16] [2, 4, 6, 8, 9, 10, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 7, 11, 13, 16] [7] [1, 3, 11, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8] [0, 1, 2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 11, 13, 16] [13] [1, 3, 11, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 13] [0, 1, 2, 3, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 11, 16] [16] [1, 3, 11] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 16] [0, 1, 2, 3, 9, 10, 11, 12, 13, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [1, 6, 8, 11, 12, 14, 15, 17] [1] [6, 8, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 5, 7, 13, 16] [3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 8, 11, 12, 14, 15, 17] [11] [6, 8, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 5, 7, 9, 10, 11, 13, 16] [1, 3, 4, 6, 8, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 8, 12, 14, 15, 17] [12] [6, 8, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 4, 5, 6, 7, 8, 11] [2, 9, 10, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 8, 14, 15, 17] [17] [6, 8, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 5, 7, 9, 10, 13, 16, 17] [1, 3, 4, 6, 8, 11, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [0, 1, 2, 3, 9, 10, 11, 12, 13, 16, 17] [0, 2, 9, 10, 12, 16] [1, 3, 11, 13, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 8, 11, 13, 17] [0, 2, 4, 6, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [1, 3, 11, 13, 17] [13] [1, 3, 11, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 8, 14, 15] [8] [6, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 5, 7, 8, 9, 10, 13] [1, 3, 4, 6, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 16, 17] [0, 2, 9, 10, 12, 16] [1, 3, 8, 11, 13, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 8, 11, 13, 17] [0, 2, 4, 6, 9, 10, 12, 14, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [1, 3, 8, 11, 13, 17] [13] [1, 3, 8, 11, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13, 14] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 14, 15] [15] [6, 14] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 5, 7, 9, 10, 13, 15, 16] [1, 3, 4, 6, 8, 11, 12, 14, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17] [0, 2, 9, 10, 12, 16] [1, 3, 8, 11, 13, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 7, 8, 11, 13, 17] [0, 2, 4, 6, 9, 10, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [1, 3, 8, 11, 13, 15, 17] [13] [1, 3, 8, 11, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 14] [14] [6] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 5, 7, 9, 10, 13, 14, 16] [1, 3, 4, 6, 8, 11, 12, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [0, 3, 9, 10, 11, 12, 16] [1, 2, 7, 8, 13, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 5, 6, 7, 8, 17] [0, 3, 4, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 4 [1, 2, 7, 8, 13, 14, 15, 17] [1, 14, 15, 17] [2, 7, 8, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 4 [2, 7, 8, 13] [2, 13] [7, 8] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 6, 7, 8, 11] [2, 4, 9, 10, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 4 [7, 8] [7] [8] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 6, 8, 11, 14, 15] [2, 4, 7, 9, 10, 12, 13, 16] (by decide)
    intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 5, 6, 7, 16] [3, 4, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 10 [6, 8, 11, 12, 14, 15, 17] [11, 12] [6, 8, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 8, 14, 15, 17] [0, 3, 7, 9, 10, 11, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 17 [2, 3, 7, 9, 10, 11, 12, 13, 16] [2] [3, 7, 9, 10, 11, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 14, 15, 17] [0, 1, 3, 7, 9, 10, 11, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 17 [3, 7, 9, 10, 11, 12, 13, 16] [11] [3, 7, 9, 10, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 11, 14, 15, 17] [0, 1, 3, 7, 9, 10, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 8 [1, 2, 3, 7, 9, 10, 11, 12, 13, 16] [2] [1, 3, 7, 9, 10, 11, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 14, 15] [0, 1, 3, 7, 9, 10, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 8 [1, 3, 7, 9, 10, 11, 12, 13, 16] [11] [1, 3, 7, 9, 10, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 11, 14, 15] [0, 1, 3, 7, 9, 10, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 5 [0, 1, 2, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [0, 1, 2] [7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5] [3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 5 [7, 8, 9, 10, 11, 12, 14, 15, 16, 17] [11] [7, 8, 9, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 11] [0, 1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 15 [0, 1, 2, 3, 9, 10, 11, 12, 13, 16, 17] [2] [0, 1, 3, 9, 10, 11, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 14, 15] [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 15 [0, 1, 3, 9, 10, 11, 12, 13, 16, 17] [11] [0, 1, 3, 9, 10, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 11, 14, 15] [0, 1, 3, 7, 8, 9, 10, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 14 [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 16, 17] [2] [0, 1, 3, 8, 9, 10, 11, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 14] [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 14 [0, 1, 3, 8, 9, 10, 11, 12, 13, 16, 17] [11] [0, 1, 3, 8, 9, 10, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 11, 14] [0, 1, 3, 7, 8, 9, 10, 12, 13, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 6 [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17] [2] [0, 1, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6] [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 6 [0, 1, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17] [11] [0, 1, 3, 8, 9, 10, 12, 13, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 11] [0, 1, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 3 [7, 9, 10, 13, 16] [7] [9, 10, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29311.split hK 15 [0, 1, 3, 9, 10, 12, 13, 16, 17] [0, 9, 10] [1, 3, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 14, 15] [1, 3, 7, 8, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [1, 3, 12, 13, 16, 17] [13] [1, 3, 12, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [1, 3, 12, 16, 17] [16] [1, 3, 12, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 14, 15, 16] [1, 3, 7, 8, 11, 12, 13, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 7, 9, 10, 12, 13, 16] [7, 13] [1, 3, 9, 10, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 7, 8, 13] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 9, 10, 12, 16] [9, 10] [1, 3, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 9, 10, 14, 15] [0, 1, 3, 7, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 12, 16] [16] [1, 3, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 7, 8, 13, 16] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [6, 8, 14, 15, 17] [8] [6, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 7, 8, 9, 10, 13] [1, 2, 3, 4, 6, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [6, 14, 15, 17] [17] [6, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 7, 9, 10, 13, 16, 17] [1, 2, 3, 4, 6, 8, 11, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 16, 17] [0, 2, 9, 10] [1, 8, 11, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 9, 10, 13] [1, 3, 6, 7, 8, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [1, 8, 11, 12, 14, 15, 16, 17] [1] [8, 11, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 13] [0, 3, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [8, 11, 12, 14, 15, 16, 17] [8, 17] [11, 12, 14, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 8, 13, 17] [0, 3, 6, 7, 9, 10, 11, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [11, 12, 14, 15, 16] [11] [12, 14, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 11, 13] [0, 3, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [12, 14, 15, 16] [16] [12, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 9, 10, 13, 16] [1, 3, 6, 7, 8, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [1, 3, 12, 17] [17] [1, 3, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 14, 15, 17] [1, 3, 7, 8, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 7, 9, 10, 12, 13, 16] [7, 13] [3, 9, 10, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 7, 8, 13, 17] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 9, 10, 12, 16] [9, 10] [3, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 9, 10, 14, 15, 17] [0, 1, 3, 7, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 12, 16] [16] [3, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 7, 8, 13, 16, 17] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [0, 3, 7, 9, 10, 13, 16] [0, 7, 13, 16] [3, 9, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 11, 13, 16] [2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [3, 9, 10] [9] [3, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 9, 11, 13, 16] [2, 3, 4, 6, 8, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [3, 10] [10] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 10, 11, 13, 16] [2, 3, 4, 6, 8, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [12, 14, 15] [14, 15] [12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 8, 11, 13, 14, 15, 17] [0, 2, 4, 6, 7, 9, 10, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [1, 3, 12] [1] [3, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 14, 15] [3, 7, 8, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [3, 12] [12] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 8, 11, 13] [2, 4, 6, 9, 10, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 12 [0, 5, 7, 9, 10, 13, 16] [0, 7, 9, 10, 13, 16] [5] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 4, 5, 6, 14, 15] [0, 1, 7, 8, 9, 10, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 12] [12] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 11, 13, 16] [2, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [0, 3, 7, 9, 10, 12, 13, 16] [0, 7, 13] [3, 9, 10, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 13] [2, 3, 4, 6, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 9, 10, 12, 16] [9] [3, 10, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 9, 13] [2, 3, 4, 6, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 10, 12, 16] [10] [3, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 10, 13] [2, 3, 4, 6, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [3, 12, 16] [16] [3, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 13, 16] [2, 3, 4, 6, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 8, 9, 10, 12, 14, 15, 16, 17] [8, 17] [7, 9, 10, 12, 14, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 8, 17] [0, 3, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 9, 10, 12, 14, 15, 16] [9] [7, 10, 12, 14, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 9] [3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 10, 12, 14, 15, 16] [10] [7, 12, 14, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 10] [3, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 12, 14, 15, 16] [14, 15] [7, 12, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 5, 14, 15] [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 12, 16] [16] [7, 12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 16] [3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 12] [12] [1, 3] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 11, 13, 16] [2, 4, 6, 8, 9, 10, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [0, 1, 3, 8, 9, 10, 12, 13, 16, 17] [0, 1] [3, 8, 9, 10, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 6, 14] [3, 7, 8, 11, 12, 13, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [3, 8, 9, 10, 12, 13, 16, 17] [9] [3, 8, 10, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 9, 14] [3, 7, 8, 11, 12, 13, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [3, 8, 10, 12, 13, 16, 17] [10] [3, 8, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 10, 14] [3, 7, 8, 11, 12, 13, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [3, 8, 12, 13, 16, 17] [12] [3, 8, 13, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 8, 11, 13] [2, 4, 6, 9, 10, 12, 14] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [3, 8, 13, 16, 17] [13] [3, 8, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13, 14] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [3, 8, 16, 17] [16] [3, 8, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 6, 14, 16] [3, 7, 8, 11, 12, 13, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [3, 8, 17] [17] [3, 8] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 14, 17] [1, 3, 7, 8, 11, 12, 13, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [1, 6, 8, 11, 12, 14, 15, 17] [1, 11, 12] [6, 8, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 4, 5, 6, 7, 8, 17] [0, 1, 2, 9, 10, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 8, 14, 15, 17] [8, 17] [6, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 4, 5, 6, 14, 15] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 14, 15] [15] [6, 14] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 5, 7, 13, 15, 16] [3, 4, 6, 8, 11, 12, 14, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [6, 14, 15] [15] [6, 14] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 7, 9, 10, 13, 15, 16] [1, 2, 3, 4, 6, 8, 11, 12, 14, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [0, 2, 9, 10, 12, 13, 16] [1, 3, 7, 8, 11, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 6, 7, 8, 11, 17] [0, 2, 4, 9, 10, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 4 [1, 3, 7, 8, 11, 14, 15, 17] [1, 11] [3, 7, 8, 14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 5, 6, 7, 8, 17] [0, 1, 2, 4, 9, 10, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 4 [3, 7, 8, 14, 15, 17] [7, 8, 17] [3, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 5, 6, 14, 15] [0, 1, 2, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [6, 14] [6] [14] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [0, 1, 3, 8, 9, 10, 12, 13, 15, 16, 17] [0, 1] [3, 8, 9, 10, 12, 13, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 6] [3, 7, 8, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [3, 8, 9, 10, 12, 13, 15, 16, 17] [3] [8, 9, 10, 12, 13, 15, 16, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 4, 5, 6] [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [8, 9, 10, 12, 13, 15, 16, 17] [8, 17] [9, 10, 12, 13, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 4, 5, 6, 8, 11, 17] [0, 2, 7, 9, 10, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [9, 10, 12, 13, 15, 16] [9] [10, 12, 13, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 9] [3, 7, 8, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [10, 12, 13, 15, 16] [10] [12, 13, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 10] [3, 7, 8, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [12, 13, 15, 16] [12, 15] [13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 5, 7, 8, 13, 14] [3, 4, 6, 11, 12, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [13, 16] [13] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13] [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 6, 16] [3, 7, 8, 11, 12, 13, 14, 15, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 7 [0, 1, 2, 6, 9, 10, 11, 12, 14, 15, 17] [6] [0, 1, 2, 9, 10, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 3 [9, 10, 13, 16] [9] [10, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29311.split hK 17 [3, 7, 9, 10, 12, 13, 16] [3, 9, 10, 12] [7, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 7, 13, 16] [3, 6, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [7, 13, 16] [7] [13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 17] [0, 1, 2, 3, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [13, 16] [13] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 13, 17] [0, 1, 2, 3, 9, 10, 11, 12, 16] (by decide)
    intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 16, 17] [0, 1, 2, 3, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_29311.split hK 3 [10, 13, 16] [10] [13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29311.split hK 17 [3, 7, 9, 10, 12, 13, 16] [3, 9, 10, 12] [7, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 7, 13, 16] [3, 6, 8, 9, 10, 11, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [7, 13, 16] [7] [13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 17] [0, 1, 2, 3, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [13, 16] [13] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 13, 17] [0, 1, 2, 3, 9, 10, 11, 12, 16] (by decide)
    intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 16, 17] [0, 1, 2, 3, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_29311.split hK 17 [3, 7, 9, 10, 12, 13, 16] [9, 10] [3, 7, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 9, 10, 14, 15, 17] [0, 1, 3, 7, 11, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 15 [0, 1, 3, 9, 10, 12, 13, 16, 17] [0, 1] [3, 9, 10, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 6, 14, 15] [3, 7, 8, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 15 [3, 9, 10, 12, 13, 16, 17] [9] [3, 10, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 9, 14, 15] [3, 7, 8, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 15 [3, 10, 12, 13, 16, 17] [10] [3, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 10, 14, 15] [3, 7, 8, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 8 [1, 3, 7, 9, 10, 12, 13, 16] [9, 10] [1, 3, 7, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 6, 8, 9, 10, 14, 15] [0, 1, 3, 7, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 15 [3, 12, 13, 16, 17] [17] [3, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 14, 15, 17] [1, 3, 7, 8, 11, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 14 [0, 1, 3, 8, 9, 10, 12, 13, 16, 17] [0, 1] [3, 8, 9, 10, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 6, 14] [3, 7, 8, 11, 12, 13, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 14 [3, 8, 9, 10, 12, 13, 16, 17] [9] [3, 8, 10, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 9, 14] [3, 7, 8, 11, 12, 13, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 14 [3, 8, 10, 12, 13, 16, 17] [10] [3, 8, 12, 13, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 10, 14] [3, 7, 8, 11, 12, 13, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 14 [3, 8, 12, 13, 16, 17] [17] [3, 8, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 14, 17] [1, 3, 7, 8, 11, 12, 13, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 5 [7, 8, 9, 10, 12, 14, 15, 16, 17] [9] [7, 8, 10, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 9] [3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 5 [7, 8, 10, 12, 14, 15, 16, 17] [10] [7, 8, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 10] [3, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 5 [7, 8, 12, 14, 15, 16, 17] [17] [7, 8, 12, 14, 15, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 9, 10, 17] [1, 3, 6, 7, 8, 11, 12, 13, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 6 [0, 1, 3, 8, 9, 10, 12, 13, 15, 16, 17] [0, 1] [3, 8, 9, 10, 12, 13, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 6] [3, 7, 8, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 6 [3, 8, 9, 10, 12, 13, 15, 16, 17] [9] [3, 8, 10, 12, 13, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 9] [3, 7, 8, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 6 [3, 8, 10, 12, 13, 15, 16, 17] [10] [3, 8, 12, 13, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 10] [3, 7, 8, 11, 12, 13, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 6 [3, 8, 12, 13, 15, 16, 17] [17] [3, 8, 12, 13, 15, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 17] [1, 3, 7, 8, 11, 12, 13, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 9 [2, 6, 8, 11, 12, 14, 15, 17] [11, 12] [2, 6, 8, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 8, 14, 15, 17] [0, 3, 7, 9, 11, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 16 [1, 2, 6, 9, 10, 11, 12, 14, 15, 17] [1, 11, 12, 17] [2, 6, 9, 10, 14, 15] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 8, 9, 10, 14, 15] [1, 3, 7, 11, 12, 13, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 0 [2, 6, 8, 10, 11, 12, 14, 15, 17] [11, 12] [2, 6, 8, 10, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 6, 8, 14, 15, 17] [0, 3, 7, 11, 12, 13, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 3 [13, 16] [13] [16] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29311.split hK 15 [3, 12, 13, 16] [16] [3, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 14, 15, 16] [1, 3, 7, 8, 11, 12, 13, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [7, 8, 12, 14, 15, 16] [7, 8] [12, 14, 15, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 7, 8] [3, 6, 11, 12, 13, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [12, 14, 15, 16] [16] [12, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 16] [3, 6, 11, 12, 13, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [3, 8, 12, 13, 16] [16] [3, 8, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 14, 16] [1, 3, 7, 8, 11, 12, 13, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [12, 14, 15] [15] [12, 14] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 15, 16] [1, 3, 6, 8, 11, 12, 13, 14, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [3, 8, 12, 13, 15, 16] [16] [3, 8, 12, 13, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 9, 10, 16] [1, 3, 7, 8, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 5 [12, 14] [14] [12] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 7, 9, 10, 14, 16] [1, 3, 6, 8, 11, 12, 13, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 16, 17] [1, 11, 12, 14, 15, 17] [0, 2, 8, 9, 10, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 8, 9, 10] [1, 3, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [0, 2, 8, 9, 10, 16] [8] [0, 2, 9, 10, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 9, 10, 16] [1, 3, 8, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 1, 2, 9, 10, 11, 12, 14, 15, 17] [1, 11, 12, 17] [0, 2, 9, 10, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 8, 9, 10, 14, 15] [1, 3, 7, 11, 12, 13, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 2, 9, 10, 14, 15] [14] [0, 2, 9, 10, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 14] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 7 [0, 2, 9, 10, 15] [15] [0, 2, 9, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 15] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 7, 12, 13, 16] [7] [3, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 17] [0, 1, 2, 3, 9, 10, 11, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 12, 13, 16] [16] [3, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 8, 14, 15, 16, 17] [0, 1, 2, 3, 7, 9, 10, 11, 12, 13] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 7, 12, 13, 16] [7] [1, 3, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 8] [0, 1, 2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 12, 13, 16] [16] [1, 3, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 8, 14, 15, 16] [0, 1, 2, 3, 7, 9, 10, 11, 12, 13, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [0, 3, 7, 9, 10, 13, 16] [7] [0, 3, 9, 10, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 5, 6, 7, 8, 11, 17] [0, 2, 3, 9, 10, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [0, 3, 9, 10, 13, 16] [16] [0, 3, 9, 10, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 11, 14, 15, 16, 17] [0, 2, 3, 7, 9, 10, 12, 13] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [0, 3, 7, 9, 10, 12, 13, 16] [7] [0, 3, 9, 10, 12, 13, 16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 5, 6, 7, 8, 17] [0, 2, 3, 9, 10, 11, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [0, 3, 9, 10, 12, 13, 16] [16] [0, 3, 9, 10, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 14, 15, 16, 17] [0, 2, 3, 7, 9, 10, 11, 12, 13] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [3, 12, 13] [3] [12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29311.split hK 11 [0, 3, 9, 10, 13] [0, 13] [3, 9, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 11, 13] [2, 3, 4, 6, 9, 10, 12, 14, 15, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 11 [3, 9, 10] [9] [3, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 9, 11, 13] [2, 3, 4, 6, 10, 12, 14, 15] (by decide)
      intro hK
      refine L_lib_29311.split hK 11 [3, 10] [10] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 10, 11, 13] [2, 3, 4, 6, 12, 14, 15] (by decide)
      intro hK
      refine L_lib_29311.split hK 12 [0, 5, 7, 9, 10, 13, 16] [0, 7, 9, 10, 13, 16] [5] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [3, 4, 5, 6, 14, 15] [0, 1, 7, 8, 9, 10, 11, 12, 13, 16, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [0, 2, 9, 10, 16] [0] [2, 9, 10, 16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 11, 13] [2, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [2, 9, 10, 16] [9] [2, 10, 16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [1, 3, 5, 9, 11, 13] [0, 2, 4, 6, 7, 8, 10, 12, 14, 15, 16, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [2, 10, 16] [10] [2, 16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [1, 3, 5, 10, 11, 13] [0, 2, 4, 6, 7, 8, 9, 12, 14, 15, 16, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [2, 16] [16] [2] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [1, 3, 5, 8, 11, 13, 16, 17] [0, 2, 4, 6, 7, 9, 10, 12, 14, 15] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [6, 8, 14, 15, 17] [6, 8] [14, 15, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10] [1, 2, 3, 11, 12, 13, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [14, 15, 17] [14] [15, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 14] [1, 2, 3, 11, 12, 13, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [15, 17] [15] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 15] [1, 2, 3, 11, 12, 13, 17] (by decide)
      intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 17] [1, 2, 3, 11, 12, 13, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 15 [12, 13] [12] [13] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29311.split hK 11 [0, 3, 9, 10, 13] [0, 13] [3, 9, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 11, 13] [2, 3, 4, 6, 9, 10, 12, 14, 15, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 11 [3, 9, 10] [3] [9, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 3, 5, 7, 8, 11, 13] [2, 4, 6, 9, 10, 12, 14, 15, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 11 [9, 10] [9] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 9, 11, 13] [2, 3, 4, 6, 10, 12, 14, 15] (by decide)
      intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 10, 11, 13] [2, 3, 4, 6, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 12 [0, 5, 7, 9, 10, 13, 16] [0, 7, 9, 10, 16] [5, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13, 14, 15] [0, 1, 7, 8, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 2 [1, 6, 8, 11, 12, 14, 15, 17] [1, 8, 11, 12, 17] [6, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13, 14, 15] [0, 1, 2, 7, 8, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17] [13, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 13, 14, 15] [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [3, 12, 13] [3] [12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 5, 6, 7, 8, 17] [0, 1, 2, 4, 9, 10, 11, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 8 [1, 3, 12, 13] [3] [1, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 5, 6, 7, 8] [0, 1, 2, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [3, 8, 12, 13, 15] [3] [8, 12, 13, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 5, 6] [0, 1, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [0, 3, 9, 10, 13] [3] [0, 9, 10, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 6, 7, 8, 11, 17] [0, 2, 4, 9, 10, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [0, 3, 9, 10, 12, 13] [3] [0, 9, 10, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 3, 5, 6, 7, 8, 17] [0, 2, 4, 9, 10, 11, 12, 13, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 12 [5, 13] [5] [13] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29311.split hK 17 [12, 13] [12] [13] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29311.split hK 11 [0, 9, 10, 13] [0, 13] [9, 10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 11, 13, 16] [2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
        intro hK
        refine L_lib_29311.split hK 11 [9, 10] [9] [10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 9, 11, 13, 16] [2, 3, 4, 6, 8, 10, 12, 14, 15, 17] (by decide)
        intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 10, 11, 13, 16] [2, 3, 4, 6, 8, 9, 12, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 14 [3, 8, 12, 13] [3, 12] [8, 13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [5, 7, 8, 13, 17] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 14, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 6 [8, 12, 13, 15] [12] [8, 13, 15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [5, 7, 8, 13, 17] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [0, 2, 9, 10, 16] [16] [0, 2, 9, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [5, 8, 13, 16, 17] [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15] (by decide)
      intro hK
      refine L_lib_29311.split hK 16 [2, 6, 9, 10, 14, 15] [6] [2, 9, 10, 14, 15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [5, 6, 7, 16] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 16 [2, 9, 10, 14, 15] [14] [2, 9, 10, 15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [5, 6, 7, 14, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 16 [2, 9, 10, 15] [15] [2, 9, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [5, 6, 7, 15, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 0 [2, 6, 8, 10, 14, 15, 17] [6, 8, 14, 15] [2, 10, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 8, 14, 15] [1, 2, 3, 7, 9, 10, 11, 12, 13, 16, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 0 [2, 10, 17] [17] [2, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 8, 14, 15, 17] [1, 2, 3, 7, 9, 10, 11, 12, 13, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 11 [0, 9, 10, 13] [0] [9, 10, 13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 8, 11, 14, 15] [2, 3, 7, 9, 10, 12, 13, 16, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 11 [9, 10, 13] [9] [10, 13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 9, 11, 14, 15, 17] [0, 2, 3, 7, 10, 12, 13, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 1 [0, 9, 10, 12, 13] [0] [9, 10, 12, 13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 8, 14, 15] [2, 3, 7, 9, 10, 11, 12, 13, 16, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 1 [9, 10, 12, 13] [9] [10, 12, 13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 9, 14, 15, 17] [0, 2, 3, 7, 10, 11, 12, 13, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 0 [2, 10] [2] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_29311.split hK 11 [10, 13] [10] [13] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 10, 11, 14, 15, 17] [0, 2, 3, 7, 12, 13, 16] (by decide)
        intro hK
        refine L_lib_29311.split hK 13 [0, 2, 9, 10] [0] [2, 9, 10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29311.leaf M h hK [0, 1, 5, 11, 13] [2, 3, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
        intro hK
        refine L_lib_29311.split hK 13 [2, 9, 10] [9, 10] [2] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 8] [1, 3, 9, 10, 11, 12, 13, 14, 15, 17] (by decide)
        intro hK
        refine L_lib_29311.split hK 10 [6, 8, 14, 15, 17] [6, 8] [14, 15, 17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 15, 17] (by decide)
        intro hK
        refine L_lib_29311.split hK 10 [14, 15, 17] [14] [15, 17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 14] [1, 2, 3, 11, 12, 13, 15, 17] (by decide)
        intro hK
        refine L_lib_29311.split hK 10 [15, 17] [15] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 15] [1, 2, 3, 11, 12, 13, 17] (by decide)
        intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 17] [1, 2, 3, 4, 11, 12, 13, 14, 15] (by decide)
      intro hK
      refine L_lib_29311.split hK 16 [2, 9, 10] [9] [2, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 8, 10, 14, 15] [1, 3, 7, 9, 11, 12, 13, 16, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 9 [2, 6, 8, 14, 15, 17] [6, 8, 14, 15] [2, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 8, 9, 14, 15] [1, 2, 3, 7, 10, 11, 12, 13, 16, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 9 [2, 17] [17] [2] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 8, 9, 14, 15, 17] [1, 2, 3, 7, 10, 11, 12, 13, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 11 [10, 13] [10] [13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 10, 11, 14, 15, 17] [0, 2, 3, 7, 9, 12, 13, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [0, 2, 9, 10] [0] [2, 9, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 11, 13] [2, 3, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [2, 9, 10] [9] [2, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 8, 10] [1, 3, 9, 11, 12, 13, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [2, 10] [10] [2] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 8, 9] [1, 3, 10, 11, 12, 13, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [6, 8, 14, 15, 17] [6, 8] [14, 15, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [14, 15, 17] [14] [15, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 14] [1, 2, 3, 11, 12, 13, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [15, 17] [15] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 15] [1, 2, 3, 11, 12, 13, 17] (by decide)
      intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 17] [1, 2, 3, 4, 11, 12, 13, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [3, 8, 12, 13] [3] [8, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [3, 4, 5, 6, 14] [0, 1, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 17 [12, 13] [12] [13] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29311.split hK 11 [0, 9, 10, 13] [0, 13] [9, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 11, 13, 16] [2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 11 [9, 10] [9] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 9, 11, 13, 16] [2, 3, 4, 6, 8, 10, 12, 14, 15, 17] (by decide)
      intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 10, 11, 13, 16] [2, 3, 4, 6, 8, 9, 12, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 14 [8, 12, 13] [12] [8, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 7, 8, 13, 17] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 14, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 6 [8, 12, 13, 15] [12] [8, 13, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 7, 8, 13, 17] [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [0, 2, 9, 10, 16] [16] [0, 2, 9, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 8, 13, 16, 17] [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 6, 9, 10, 14, 15] [6] [2, 9, 10, 14, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 16] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 9, 10, 14, 15] [14] [2, 9, 10, 15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 14, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 9, 10, 15] [15] [2, 9, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [5, 6, 7, 15, 16] [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 0 [2, 6, 8, 10, 14, 15, 17] [6, 8, 14, 15] [2, 10, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 8, 14, 15] [1, 2, 3, 7, 9, 10, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 0 [2, 10, 17] [17] [2, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 8, 14, 15, 17] [1, 2, 3, 7, 9, 10, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [0, 9, 10, 13] [0] [9, 10, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 8, 11, 14, 15] [2, 3, 7, 9, 10, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [9, 10, 13] [9] [10, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 9, 11, 14, 15, 17] [0, 2, 3, 7, 10, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [0, 9, 10, 12, 13] [0] [9, 10, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 8, 14, 15] [2, 3, 7, 9, 10, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 1 [9, 10, 12, 13] [9] [10, 12, 13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 9, 14, 15, 17] [0, 2, 3, 7, 10, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 0 [2, 10] [2] [10] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_29311.split hK 11 [10, 13] [10] [13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 10, 11, 14, 15, 17] [0, 2, 3, 7, 12, 13, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [0, 2, 9, 10] [0] [2, 9, 10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 1, 5, 11, 13] [2, 3, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
      intro hK
      refine L_lib_29311.split hK 13 [2, 9, 10] [9, 10] [2] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 2, 3, 4, 5, 6, 7, 8] [1, 9, 10, 11, 12, 13, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [6, 8, 14, 15, 17] [6, 8] [14, 15, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [14, 15, 17] [14] [15, 17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 14] [1, 2, 3, 11, 12, 13, 15, 17] (by decide)
      intro hK
      refine L_lib_29311.split hK 10 [15, 17] [15] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 15] [1, 2, 3, 11, 12, 13, 17] (by decide)
      intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 17] [1, 2, 3, 4, 11, 12, 13, 14, 15] (by decide)
    intro hK
    refine L_lib_29311.split hK 16 [2, 9, 10] [9] [2, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 3, 4, 5, 6, 8, 10, 14, 15] [1, 7, 9, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 9 [2, 6, 8, 14, 15, 17] [6, 8, 14, 15] [2, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 8, 9, 14, 15] [1, 2, 3, 7, 10, 11, 12, 13, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 9 [2, 17] [17] [2] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 8, 9, 14, 15, 17] [1, 2, 3, 7, 10, 11, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 11 [10, 13] [10] [13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [1, 5, 6, 8, 10, 11, 14, 15, 17] [0, 2, 3, 7, 9, 12, 13, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [0, 2, 9, 10] [0] [2, 9, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 1, 5, 11, 13] [2, 3, 4, 6, 7, 9, 10, 12, 14, 15, 16] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [2, 9, 10] [9] [2, 10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 3, 4, 5, 6, 7, 8, 10] [1, 9, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 13 [2, 10] [10] [2] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 3, 4, 5, 6, 7, 8, 9] [1, 10, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [6, 8, 14, 15, 17] [6, 8] [14, 15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10] [1, 2, 3, 4, 11, 12, 13, 14, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [14, 15, 17] [14] [15, 17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 14] [1, 2, 3, 11, 12, 13, 15, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [15, 17] [15] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 15] [1, 2, 3, 11, 12, 13, 17] (by decide)
    intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 17] [1, 2, 3, 4, 11, 12, 13, 14, 15] (by decide)
  intro hK
  refine L_lib_29311.split hK 7 [0, 1, 2, 9, 10, 11, 12, 14, 15, 17] [0, 2, 9, 10] [1, 11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 9, 10] [1, 3, 8, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 7 [1, 11, 12, 14, 15, 17] [1] [11, 12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 7, 13] [0, 3, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 7 [11, 12, 14, 15, 17] [11] [12, 14, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 7, 11, 13] [0, 3, 6, 8, 9, 10, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 7 [12, 14, 15, 17] [14] [12, 15, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7, 14] [0, 1, 2, 3, 8, 9, 10, 11, 12, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 7 [12, 15, 17] [15] [12, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7, 15] [0, 1, 2, 3, 8, 9, 10, 11, 12, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 15 [3, 12, 13, 16] [13] [3, 12, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 13, 14, 15] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 0 [2, 6, 8, 10, 14, 15, 17] [6, 14, 15] [2, 8, 10, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 7, 8, 13, 17] [0, 3, 6, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 0 [2, 8, 10, 17] [8] [2, 10, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 7, 8, 13] [1, 2, 3, 4, 6, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 0 [2, 10, 17] [17] [2, 10] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 7, 8, 13, 17] [1, 2, 3, 4, 6, 9, 10, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 10 [6, 8, 14, 15, 17] [6, 14, 15] [8, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 7, 8, 13, 17] [0, 3, 6, 9, 10, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 9 [2, 6, 8, 14, 15, 17] [6, 14, 15] [2, 8, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 7, 8, 13, 17] [0, 3, 6, 9, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 11 [0, 3, 7, 9, 10, 13, 16] [0, 7, 13] [3, 9, 10, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 5, 7, 8, 11, 13] [2, 3, 4, 6, 9, 10, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 11 [3, 9, 10, 16] [9] [3, 10, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 5, 6, 7, 8, 9, 11, 17] [0, 2, 3, 10, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 16 [2, 6, 9, 10, 14, 15] [6, 14, 15] [2, 9, 10] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 7, 8, 13] [3, 6, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 17 [3, 7, 12, 13, 16] [7] [3, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 17] [0, 1, 2, 3, 9, 10, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 17 [3, 12, 13, 16] [13] [3, 12, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 13, 17] [0, 1, 2, 3, 9, 10, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 1 [0, 3, 7, 9, 10, 12, 13, 16] [0, 7] [3, 9, 10, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8] [2, 3, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 1 [3, 9, 10, 12, 13, 16] [9] [3, 10, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 5, 6, 7, 8, 9, 17] [0, 2, 3, 10, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 1 [3, 10, 12, 13, 16] [13] [3, 10, 12, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 5, 6, 7, 8, 13] [2, 3, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 8 [1, 3, 7, 12, 13, 16] [7] [1, 3, 12, 13, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7, 8] [0, 1, 2, 3, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 8 [1, 3, 12, 13, 16] [13] [1, 3, 12, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 7, 8, 13] [0, 1, 2, 3, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 7 [12, 17] [17] [12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 9, 10, 17] [1, 3, 8, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 14 [3, 8, 12, 13, 16] [13] [3, 8, 12, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 13, 14] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 6 [3, 8, 12, 13, 15, 16] [13] [3, 8, 12, 15, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [5, 6, 13] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 12 [0, 5, 7, 9, 10, 13, 16] [7, 13] [0, 5, 9, 10, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 3, 4, 5, 6, 8, 14, 15] [7, 11, 12, 13] (by decide)
  intro hK
  refine L_lib_29311.split hK 13 [0, 1, 2, 8, 9, 10, 11, 12, 14, 15, 16, 17] [0, 1, 2] [8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 1, 2, 4, 5, 13] [3, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 13 [8, 9, 10, 11, 12, 14, 15, 16, 17] [9] [8, 10, 11, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 9, 13] [3, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 13 [8, 10, 11, 12, 14, 15, 16, 17] [10] [8, 11, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [1, 2, 4, 5, 10, 13] [3, 6, 7, 8, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 13 [8, 11, 12, 14, 15, 16, 17] [11] [8, 12, 14, 15, 16, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [2, 4, 5, 11, 13] [0, 1, 3, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 13 [8, 12, 14, 15, 16, 17] [17] [8, 12, 14, 15, 16] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 9, 10, 13, 17] [1, 3, 6, 7, 8, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 0 [2, 10] [2] [10] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_29311.split hK 16 [2, 9, 10] [9, 10] [2] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 8] [1, 3, 9, 10, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    refine L_lib_29311.split hK 10 [8, 17] [8] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10] [1, 2, 3, 11, 12, 14, 15, 16, 17] (by decide)
    intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 17] [1, 2, 3, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 16 [2, 9, 10] [9] [2, 10] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 8, 10] [1, 3, 9, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 9 [2, 8, 17] [8] [2, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9] [1, 2, 3, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 9 [2, 17] [17] [2] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 17] [1, 2, 3, 10, 11, 12, 14, 15, 16] (by decide)
  intro hK
  refine L_lib_29311.split hK 16 [2, 10] [10] [2] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 2, 4, 5, 6, 7, 8, 9] [1, 3, 10, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  refine L_lib_29311.split hK 10 [8, 17] [8] [17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10] [1, 2, 3, 11, 12, 14, 15, 16, 17] (by decide)
  intro hK
  exact L_lib_29311.leaf M h hK [0, 5, 6, 7, 8, 9, 10, 17] [1, 2, 3, 11, 12, 14, 15, 16] (by decide)
