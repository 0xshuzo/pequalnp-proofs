import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30138

def Nl : List (List ℕ) := [[2, 3], [0, 9], [3, 10], [4, 5], [5, 6], [7, 11], [5, 7], [1, 8], [1, 12], [0, 2, 3], [3, 4], [7, 8], [1, 2]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 13 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 13) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 13 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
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

def Y0 (v : ℕ) : List ℕ := (List.range 13).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 13).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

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
  X.all (fun v => (decide (v < 13) && (Nl.getD v []).any (fun w => X.contains w)) ||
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
  A.contains 0 && B.contains 6 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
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
  have hq : ∀ i, g^[i] 6 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 0, fun i => g^[i] 6, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_30138

theorem PEqualNP.Outside.L_lib_30138 : (
let N : List (List ℕ) := [[2, 3], [0, 9], [3, 10], [4, 5], [5, 6], [7, 11], [5, 7], [1, 8], [1, 12], [0, 2, 3], [3, 4], [7, 8], [1, 2]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  have hK := L_lib_30138.init M h
  refine L_lib_30138.split hK 6 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12] [2, 4, 8, 9, 10, 11, 12] [0, 1, 3] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 3, 5, 7] [2, 4, 6, 8, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12] [0, 2, 10] [1, 3, 7, 8, 9, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 4, 10] [1, 3, 5, 6, 7, 8, 9, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 4 [1, 3, 7, 8, 9, 11, 12] [8, 12] [1, 3, 7, 9, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 4, 8, 10, 12] [1, 3, 5, 6, 7, 9, 11] (by decide)
  intro hK
  refine L_lib_30138.split hK 4 [1, 3, 7, 9, 11] [11] [1, 3, 7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 4, 8, 10, 11, 12] [1, 3, 5, 6, 7, 9] (by decide)
  intro hK
  refine L_lib_30138.split hK 7 [0, 2, 3, 4, 5, 6, 9, 10, 11, 12] [2, 4, 6, 9, 10, 12] [0, 3, 5, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 3, 5, 8, 11] [2, 4, 6, 7, 9, 10, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 10 [0, 1, 2, 5, 6, 7, 8, 9, 11, 12] [0, 2] [1, 5, 6, 7, 8, 9, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 10] [1, 3, 4, 5, 6, 7, 8, 9, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 10 [1, 5, 6, 7, 8, 9, 11, 12] [5, 8, 11, 12] [1, 6, 7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 5, 8, 10, 11, 12] [1, 3, 4, 6, 7, 9] (by decide)
  intro hK
  refine L_lib_30138.split hK 4 [1, 3, 7, 9] [3] [1, 7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 4] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 11 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12] [0, 3, 4, 5] [1, 2, 6, 9, 10, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 4, 5, 11] [1, 2, 6, 7, 8, 9, 10, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 11 [1, 2, 6, 9, 10, 12] [1] [2, 6, 9, 10, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 3, 5, 11] [2, 4, 6, 7, 8, 9, 10, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 11 [2, 6, 9, 10, 12] [9] [2, 6, 10, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 5, 9, 11] [2, 4, 6, 7, 8, 10, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 3 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12] [0] [1, 2, 6, 7, 8, 9, 10, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 3 [1, 2, 6, 7, 8, 9, 10, 11, 12] [1, 6, 7, 9] [2, 8, 10, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 4, 5, 8, 10, 11, 12] [1, 3, 6, 7, 9] (by decide)
  intro hK
  refine L_lib_30138.split hK 3 [2, 8, 10, 11, 12] [8] [2, 10, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 3, 8] [2, 4, 5, 6, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 12 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11] [0, 3, 4, 5, 8, 11] [6, 7, 9, 10] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 4, 5, 8, 11, 12] [1, 2, 6, 7, 9, 10] (by decide)
  intro hK
  refine L_lib_30138.split hK 2 [0, 1, 4, 5, 6, 7, 8, 9, 11, 12] [0] [1, 4, 5, 6, 7, 8, 9, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 2 [1, 4, 5, 6, 7, 8, 9, 11, 12] [1] [4, 5, 6, 7, 8, 9, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 2 [4, 5, 6, 7, 8, 9, 11, 12] [5, 8, 11, 12] [4, 6, 7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 5, 8, 11, 12] [1, 3, 4, 6, 7, 9, 10] (by decide)
  intro hK
  refine L_lib_30138.split hK 3 [2, 10, 11, 12] [10] [2, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 10] [1, 2, 4, 5, 6, 7, 8, 9, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 11 [2, 6, 10, 12] [10] [2, 6, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 5, 10, 11] [1, 2, 4, 6, 7, 8, 9, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 12 [6, 7, 9, 10] [10] [6, 7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 5, 8, 10, 11, 12] [1, 2, 4, 6, 7, 9] (by decide)
  intro hK
  refine L_lib_30138.split hK 4 [1, 7, 9] [1] [7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 2, 4, 10] [3, 5, 6, 7, 8, 9, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 10 [1, 6, 7, 9] [1] [6, 7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 2, 10] [3, 4, 5, 6, 7, 8, 9, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 5 [0, 1, 2, 3, 4, 6, 8, 9, 10, 12] [0, 3, 4] [1, 2, 6, 8, 9, 10, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 4, 5] [1, 2, 6, 7, 8, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 5 [1, 2, 6, 8, 9, 10, 12] [1] [2, 6, 8, 9, 10, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 3, 4, 5] [2, 6, 7, 8, 9, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 5 [2, 6, 8, 9, 10, 12] [9] [2, 6, 8, 10, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 5, 9] [2, 4, 6, 7, 8, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 5 [2, 6, 8, 10, 12] [10] [2, 6, 8, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 5, 10] [1, 2, 4, 6, 7, 8, 9, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 3 [2, 11, 12] [11] [2, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 3, 7, 11] [2, 4, 5, 6, 8, 9, 10, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 8 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11] [0, 3, 4, 5, 11] [2, 6, 7, 9, 10] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 4, 5, 8, 11] [1, 2, 6, 7, 9, 10, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 8 [2, 6, 7, 9, 10] [10] [2, 6, 7, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 5, 8, 10, 11] [1, 2, 4, 6, 7, 9, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 3 [2, 12] [12] [2] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 3, 12] [2, 4, 5, 6, 7, 8, 9, 10, 11] (by decide)
  intro hK
  refine L_lib_30138.split hK 11 [2, 6, 12] [6] [2, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 3] [4, 5, 6, 10, 11] (by decide)
  intro hK
  refine L_lib_30138.split hK 11 [2, 12] [12] [2] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 3, 4, 5, 11, 12] [2, 6, 7, 8, 9, 10] (by decide)
  intro hK
  refine L_lib_30138.split hK 12 [6, 7, 9] [6, 7] [9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 3] [4, 5, 6, 7, 8, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 1 [2, 3, 4, 5, 6, 7, 8, 10, 11, 12] [2, 4, 6, 7, 10] [3, 5, 8, 11, 12] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 3, 5, 8, 9, 11, 12] [1, 2, 4, 6, 7, 10] (by decide)
  intro hK
  refine L_lib_30138.split hK 1 [3, 5, 8, 11, 12] [5, 8, 11, 12] [3] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 2, 3] [1, 4, 5, 6, 7, 8, 10, 11, 12] (by decide)
  intro hK
  refine L_lib_30138.split hK 4 [7, 9] [7] [9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30138.leaf M h hK [0, 1, 2, 4, 7, 10] [3, 5, 6, 8, 9, 11, 12] (by decide)
  intro hK
  exact L_lib_30138.leaf M h hK [0, 2, 4, 9, 10] [1, 3, 5, 6, 7, 8, 11, 12] (by decide)
