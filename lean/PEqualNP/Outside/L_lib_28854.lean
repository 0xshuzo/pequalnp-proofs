import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28854

def Nl : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 10], [5, 11], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 12 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × ℕ)) : Prop := ∀ x ∈ K, x.2 ∈ M.getD x.1 []

theorem cons_ak {M : List (List ℕ)} {K : List (ℕ × ℕ)} {v w : ℕ} (hw : w ∈ M.getD v []) (hK : AK M K) :
    AK M ((v, w) :: K) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hw
  · exact hK x hx

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 12) :
    ∃ w, w < 12 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
  obtain ⟨_, h2, h3⟩ := h v hv
  by_contra hne
  push Not at hne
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

def chk (K : List (ℕ × ℕ)) (A B : List ℕ) : Bool :=
  A.contains 4 && B.contains 7 && A.all (fun v => !B.contains v) &&
  A.all (fun v => A.any (fun w => K.contains (v, w) || (decide (v < 12) && (Nl.getD v []).contains w))) &&
  B.all (fun v => B.any (fun w => K.contains (v, w) || (decide (v < 12) && (Nl.getD v []).contains w)))

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  simp only [chk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨h4, h7⟩, hd⟩, hA'⟩, hB'⟩ := hc
  have arc : ∀ v w, ((v, w) ∈ K ∨ (v < 12 ∧ w ∈ Nl.getD v [])) → w ∈ M.getD v [] := by
    rintro v w (hk | ⟨hv, hn⟩)
    · exact hK _ hk
    · exact (h v hv).1 w hn
  have hA : ∀ v ∈ A, ∃ w ∈ A, w ∈ M.getD v [] := fun v hv => by
    obtain ⟨w, hw, hk⟩ := hA' v hv; exact ⟨w, hw, arc v w hk⟩
  have hB : ∀ v ∈ B, ∃ w ∈ B, w ∈ M.getD v [] := fun v hv => by
    obtain ⟨w, hw, hk⟩ := hB' v hv; exact ⟨w, hw, arc v w hk⟩
  let f : ℕ → ℕ := fun v => if hv : v ∈ A then Classical.choose (hA v hv) else v
  let g : ℕ → ℕ := fun v => if hv : v ∈ B then Classical.choose (hB v hv) else v
  have hf : ∀ v ∈ A, f v ∈ A ∧ f v ∈ M.getD v [] := fun v hv => by
    simp only [f, dif_pos hv]; exact Classical.choose_spec (hA v hv)
  have hg : ∀ v ∈ B, g v ∈ B ∧ g v ∈ M.getD v [] := fun v hv => by
    simp only [g, dif_pos hv]; exact Classical.choose_spec (hB v hv)
  have hp : ∀ i, f^[i] 4 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 7 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 4, fun i => g^[i] 7, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

theorem br0 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H2 : AK M ((0, 2) :: K) → G) (H3 : AK M ((0, 3) :: K) → G) (H4 : AK M ((0, 4) :: K) → G) (H5 : AK M ((0, 5) :: K) → G) (H6 : AK M ((0, 6) :: K) → G) (H8 : AK M ((0, 8) :: K) → G) (H9 : AK M ((0, 9) :: K) → G) (H10 : AK M ((0, 10) :: K) → G) (H11 : AK M ((0, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 0 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H2 (cons_ak hwM hK)
  · exact H3 (cons_ak hwM hK)
  · exact H4 (cons_ak hwM hK)
  · exact H5 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br1 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((1, 0) :: K) → G) (H3 : AK M ((1, 3) :: K) → G) (H4 : AK M ((1, 4) :: K) → G) (H5 : AK M ((1, 5) :: K) → G) (H6 : AK M ((1, 6) :: K) → G) (H7 : AK M ((1, 7) :: K) → G) (H9 : AK M ((1, 9) :: K) → G) (H10 : AK M ((1, 10) :: K) → G) (H11 : AK M ((1, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 1 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H3 (cons_ak hwM hK)
  · exact H4 (cons_ak hwM hK)
  · exact H5 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br2 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((2, 0) :: K) → G) (H1 : AK M ((2, 1) :: K) → G) (H4 : AK M ((2, 4) :: K) → G) (H5 : AK M ((2, 5) :: K) → G) (H6 : AK M ((2, 6) :: K) → G) (H7 : AK M ((2, 7) :: K) → G) (H8 : AK M ((2, 8) :: K) → G) (H10 : AK M ((2, 10) :: K) → G) (H11 : AK M ((2, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 2 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H1 (cons_ak hwM hK)
  · exact H4 (cons_ak hwM hK)
  · exact H5 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br3 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((3, 0) :: K) → G) (H1 : AK M ((3, 1) :: K) → G) (H2 : AK M ((3, 2) :: K) → G) (H5 : AK M ((3, 5) :: K) → G) (H6 : AK M ((3, 6) :: K) → G) (H7 : AK M ((3, 7) :: K) → G) (H8 : AK M ((3, 8) :: K) → G) (H9 : AK M ((3, 9) :: K) → G) (H11 : AK M ((3, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 3 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H1 (cons_ak hwM hK)
  · exact H2 (cons_ak hwM hK)
  · exact H5 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br4 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((4, 0) :: K) → G) (H1 : AK M ((4, 1) :: K) → G) (H2 : AK M ((4, 2) :: K) → G) (H3 : AK M ((4, 3) :: K) → G) (H6 : AK M ((4, 6) :: K) → G) (H7 : AK M ((4, 7) :: K) → G) (H8 : AK M ((4, 8) :: K) → G) (H9 : AK M ((4, 9) :: K) → G) (H10 : AK M ((4, 10) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 4 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H1 (cons_ak hwM hK)
  · exact H2 (cons_ak hwM hK)
  · exact H3 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)

theorem br5 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H1 : AK M ((5, 1) :: K) → G) (H2 : AK M ((5, 2) :: K) → G) (H3 : AK M ((5, 3) :: K) → G) (H4 : AK M ((5, 4) :: K) → G) (H7 : AK M ((5, 7) :: K) → G) (H8 : AK M ((5, 8) :: K) → G) (H9 : AK M ((5, 9) :: K) → G) (H10 : AK M ((5, 10) :: K) → G) (H11 : AK M ((5, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 5 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H1 (cons_ak hwM hK)
  · exact H2 (cons_ak hwM hK)
  · exact H3 (cons_ak hwM hK)
  · exact H4 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br6 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H2 : AK M ((6, 2) :: K) → G) (H3 : AK M ((6, 3) :: K) → G) (H4 : AK M ((6, 4) :: K) → G) (H5 : AK M ((6, 5) :: K) → G) (H7 : AK M ((6, 7) :: K) → G) (H8 : AK M ((6, 8) :: K) → G) (H9 : AK M ((6, 9) :: K) → G) (H10 : AK M ((6, 10) :: K) → G) (H11 : AK M ((6, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 6 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H2 (cons_ak hwM hK)
  · exact H3 (cons_ak hwM hK)
  · exact H4 (cons_ak hwM hK)
  · exact H5 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br7 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((7, 0) :: K) → G) (H3 : AK M ((7, 3) :: K) → G) (H4 : AK M ((7, 4) :: K) → G) (H5 : AK M ((7, 5) :: K) → G) (H6 : AK M ((7, 6) :: K) → G) (H8 : AK M ((7, 8) :: K) → G) (H9 : AK M ((7, 9) :: K) → G) (H10 : AK M ((7, 10) :: K) → G) (H11 : AK M ((7, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 7 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H3 (cons_ak hwM hK)
  · exact H4 (cons_ak hwM hK)
  · exact H5 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br8 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((8, 0) :: K) → G) (H1 : AK M ((8, 1) :: K) → G) (H4 : AK M ((8, 4) :: K) → G) (H5 : AK M ((8, 5) :: K) → G) (H6 : AK M ((8, 6) :: K) → G) (H7 : AK M ((8, 7) :: K) → G) (H9 : AK M ((8, 9) :: K) → G) (H10 : AK M ((8, 10) :: K) → G) (H11 : AK M ((8, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 8 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H1 (cons_ak hwM hK)
  · exact H4 (cons_ak hwM hK)
  · exact H5 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br9 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((9, 0) :: K) → G) (H1 : AK M ((9, 1) :: K) → G) (H2 : AK M ((9, 2) :: K) → G) (H5 : AK M ((9, 5) :: K) → G) (H6 : AK M ((9, 6) :: K) → G) (H7 : AK M ((9, 7) :: K) → G) (H8 : AK M ((9, 8) :: K) → G) (H10 : AK M ((9, 10) :: K) → G) (H11 : AK M ((9, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 9 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H1 (cons_ak hwM hK)
  · exact H2 (cons_ak hwM hK)
  · exact H5 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br10 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((10, 0) :: K) → G) (H1 : AK M ((10, 1) :: K) → G) (H2 : AK M ((10, 2) :: K) → G) (H3 : AK M ((10, 3) :: K) → G) (H6 : AK M ((10, 6) :: K) → G) (H7 : AK M ((10, 7) :: K) → G) (H8 : AK M ((10, 8) :: K) → G) (H9 : AK M ((10, 9) :: K) → G) (H11 : AK M ((10, 11) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 10 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H1 (cons_ak hwM hK)
  · exact H2 (cons_ak hwM hK)
  · exact H3 (cons_ak hwM hK)
  · exact H6 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H11 (cons_ak hwM hK)

theorem br11 (M : List (List ℕ)) (h : Hyp M) {G : Prop} {K : List (ℕ × ℕ)} (hK : AK M K)
    (H0 : AK M ((11, 0) :: K) → G) (H1 : AK M ((11, 1) :: K) → G) (H2 : AK M ((11, 2) :: K) → G) (H3 : AK M ((11, 3) :: K) → G) (H4 : AK M ((11, 4) :: K) → G) (H7 : AK M ((11, 7) :: K) → G) (H8 : AK M ((11, 8) :: K) → G) (H9 : AK M ((11, 9) :: K) → G) (H10 : AK M ((11, 10) :: K) → G) : G := by
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h 11 (by norm_num)
  interval_cases w <;> first | exact absurd rfl hwv | exact absurd hwN (by decide) | skip
  · exact H0 (cons_ak hwM hK)
  · exact H1 (cons_ak hwM hK)
  · exact H2 (cons_ak hwM hK)
  · exact H3 (cons_ak hwM hK)
  · exact H4 (cons_ak hwM hK)
  · exact H7 (cons_ak hwM hK)
  · exact H8 (cons_ak hwM hK)
  · exact H9 (cons_ak hwM hK)
  · exact H10 (cons_ak hwM hK)

end PEqualNP.Outside.L_lib_28854

theorem PEqualNP.Outside.L_lib_28854 : let N : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 10], [5, 11], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen h
  have hK : L_lib_28854.AK M [] := by intro x hx; simp at hx
  refine L_lib_28854.br7 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hK
    exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 2, 3] [7, 0] (by decide)
  · intro hK
    exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2, 9] [7, 3, 10, 5, 0] (by decide)
  · intro hK
    refine L_lib_28854.br8 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hK
      refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hK
        refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 2, 3] [7, 1, 8, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 3] [7, 1, 8, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 8, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 8, 0] (by decide)
        · intro hK
          refine L_lib_28854.br11 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 0, 1, 8] [7, 2, 3, 10, 5, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 1, 8, 0] [7, 2, 3, 10, 5, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 2, 3] [7, 1, 8, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 3] [7, 1, 8, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11] [7, 1, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            refine L_lib_28854.br4 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 0, 1, 8] [7, 2, 3, 10, 5, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 1, 8, 0] [7, 2, 3, 10, 5, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 2, 3] [7, 1, 8, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 3] [7, 1, 8, 0] (by decide)
            · intro hK
              refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 1, 8, 3] [7, 2, 9, 0] (by decide)
              · intro hK
                refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 6, 0, 2, 9] [7, 1, 8, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9] (by decide)
              · intro hK
                refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 6, 0, 2, 9] [7, 1, 8, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 6, 0, 8] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 9, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9, 11, 6] (by decide)
            · intro hK
              refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 1, 8, 3] [7, 2, 9, 0] (by decide)
              · intro hK
                refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 2, 9] [7, 1, 8, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 9] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9] (by decide)
              · intro hK
                refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 2, 9] [7, 1, 8, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 9, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 9, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 8, 0, 1] [7, 2, 3, 10, 5, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 10] [7, 1, 8, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 8, 0, 1] [7, 2, 3, 10, 5, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 10] [7, 1, 8, 0] (by decide)
        · intro hK
          refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 8, 3] [7, 1, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 8, 2, 9] [7, 1, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 8, 3] [7, 1, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 8, 3] [7, 1] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 8, 3] [7, 1, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 9] [7, 1, 8, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 10] [7, 1, 8, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 2, 3] [7, 1, 8, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 3] [7, 1, 8, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5] [7, 1, 8, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 1, 8] [7, 2, 3, 10, 5] (by decide)
      · intro hK
        refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 1, 2, 9, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 1, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 1, 2, 9, 6, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9] (by decide)
        · intro hK
          refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 3] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 1] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 10] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 1, 11, 6, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 1, 2, 9, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 1, 8, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 10] [7, 1, 8, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 8, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
    · intro hK
      refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 6, 2, 3] [7, 1, 8, 5, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 6, 3] [7, 1, 8, 5, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
      · intro hK
        refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
        · intro hK
          refine L_lib_28854.br11 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 0, 1, 8, 3] [7, 2, 9, 6, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 1, 8, 3] [7, 2, 9, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 2, 3] [7, 1, 8, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 3] [7, 1, 2, 9, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11] [7, 1, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            refine L_lib_28854.br10 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10] (by decide)
            · intro hK
              refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 9] [7, 1, 8, 3, 10, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 10, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 10, 6] (by decide)
              · intro hK
                refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 1, 8] [7, 2, 3, 10, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 2, 9] [7, 1, 8, 3, 10, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 3] [7, 1, 2, 9, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5] [7, 1, 2, 3, 10, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 8] [7, 1, 2, 3, 10, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 1, 2, 3, 10, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 10] [7, 1, 2, 9, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 6, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 2, 3, 10, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1, 2, 3, 10, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 9, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 3, 10, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 8, 3] [7, 1, 2, 9, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 10] [7, 1, 2, 9, 6, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9, 8] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
        · intro hK
          refine L_lib_28854.br11 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9, 11, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9, 11] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9, 11] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 3] [7, 1, 8, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11] [7, 1, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9, 11] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9, 11, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 9, 11] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 10] [7, 1, 8, 5, 0] (by decide)
      · intro hK
        refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8] [7, 2, 9, 0] (by decide)
        · intro hK
          refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            refine L_lib_28854.br10 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8] [7, 2, 3, 10, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 9] [7, 1, 8, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 9] [7, 1, 8, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 2, 9] (by decide)
          · intro hK
            refine L_lib_28854.br10 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8] [7, 2, 3, 10, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1, 2, 3, 10, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 3, 10, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9] (by decide)
        · intro hK
          refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 3] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 3] [7, 1] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 9, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 9, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 10] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 11] [7, 2, 9, 8] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8] [7, 2, 9, 11, 6] (by decide)
      · intro hK
        refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 8] [7, 1, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 8, 2, 9] [7, 1, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 8, 3] [7, 1, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 8] [7, 1] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 8, 3] [7, 1, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 6, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 6, 10] [7, 1, 8, 5, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
    · intro hK
      refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 3] [7, 1, 8] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 8] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 8] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 8] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 8] (by decide)
      · intro hK
        refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 2, 9, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 2, 9] (by decide)
        · intro hK
          refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 3] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 1] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 10] [7, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 11, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 2, 9, 11, 6] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1, 8] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 8] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 8] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 9] [7, 2, 3, 10, 5, 0] (by decide)
    · intro hK
      refine L_lib_28854.br3 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 10] [7, 2, 3, 0] (by decide)
      · intro hK
        refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 9] [7, 1, 8, 3] (by decide)
        · intro hK
          refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 11, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 10] [7, 1, 2, 3] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1, 2, 3] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 3] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 10] [7, 2, 3] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 10] [7, 2, 3, 5, 0] (by decide)
      · intro hK
        refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 9] [7, 1, 8, 3, 6] (by decide)
        · intro hK
          refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 11, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 6] (by decide)
        · intro hK
          refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 1, 8, 10] [7, 2, 3, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 2, 9] [7, 1, 8, 3, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5] [7, 1, 2, 3, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 8, 10] [7, 1, 2, 3, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 1, 2, 3, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 10] [7, 1, 2, 3, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 6, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 10] [7, 1, 2, 3, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1, 2, 3, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 3, 6] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 10] [7, 2, 3] (by decide)
      · intro hK
        refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 9] [7, 1, 8, 3] (by decide)
        · intro hK
          refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 11, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 8] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 8] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 8] (by decide)
        · intro hK
          refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 8] (by decide)
          · intro hK
            refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 3] [7, 2, 9, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 3] [7, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 3] [7, 2, 9, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 2, 9, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 3] [7, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 3] [7, 2, 9, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 3] [7, 2, 9, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 2, 9, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 1] [7, 2, 3, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 9] [7, 2, 3, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 10] [7, 2, 3, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 11, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1, 2, 3, 8] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 8] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 11] [7, 1, 2, 3, 8] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 10] [7, 2, 3, 9] (by decide)
      · intro hK
        refine L_lib_28854.br4 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 1, 8, 10] [7, 2, 3, 11, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 2, 9] [7, 1, 8, 3, 11, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 8, 10] [7, 2, 3, 11, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5] [7, 1, 2, 3, 11, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 8, 10] [7, 2, 3, 11, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 8, 10] [7, 1, 2, 3, 11, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 1, 2, 3, 11, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 10] [7, 1, 2, 3, 11, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 8, 10] [7, 2, 3, 11, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 1, 8, 10] [7, 2, 3, 11, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 2, 3] [7, 1, 8, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 3] [7, 1, 8, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 10] [7, 2, 3, 11, 5, 0] (by decide)
        · intro hK
          refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 2, 9] [7, 1, 8, 3, 11, 6] (by decide)
          · intro hK
            refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 3] [7, 1, 2, 9, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 11, 6] (by decide)
          · intro hK
            refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 1, 8, 10] [7, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 2, 9] [7, 1, 8, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5] [7, 1, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 8, 10] [7, 1, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 1, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 10] [7, 1, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 9, 6, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 9, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
              · intro hK
                refine L_lib_28854.br10 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 9] (by decide)
                · intro hK
                  refine L_lib_28854.br11 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 11, 0] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 11] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 11] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 11] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 11] [7, 1, 2, 3, 10, 5, 0] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 11] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 11, 8] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 11, 9] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 0, 6] [7, 1, 2, 3, 10, 11] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 10] [7, 1, 2, 3, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 9] [7, 1, 2, 3, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 11, 6] (by decide)
          · intro hK
            refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 1, 8, 10] [7, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 2, 9] [7, 1, 8, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5] [7, 1, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 8, 10] [7, 1, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 1, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 10] [7, 1, 2, 3, 11, 6, 0] (by decide)
            · intro hK
              refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 9, 6, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 9, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
              · intro hK
                refine L_lib_28854.br10 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 6, 0] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 8] (by decide)
                · intro hK
                  exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 9] (by decide)
                · intro hK
                  refine L_lib_28854.br2 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 0] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2] (by decide)
                  · intro hK
                    refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 10] [7, 2, 3, 11, 6] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 11, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
                    · intro hK
                      refine L_lib_28854.br11 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11, 0] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 11] [7, 1, 2, 3, 10, 5, 0] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11, 9] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
                    · intro hK
                      refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 10, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 3] [7, 2, 9, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 10, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 10, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 6, 0] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6, 8, 2] [7, 1] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 9] [7, 2, 3, 10, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 10] [7, 2, 3, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6, 10] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 5, 0] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 6, 0] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 8] (by decide)
                  · intro hK
                    exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 10, 5, 0] (by decide)
                  · intro hK
                    refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 10] [7, 2, 3, 11, 6] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 11, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
                    · intro hK
                      refine L_lib_28854.br11 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11, 0] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 11] [7, 1, 2, 3, 10, 5, 0] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11, 9] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
                    · intro hK
                      refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 10, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 3] [7, 2, 9, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 10, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1] [7, 2, 3, 10, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 6, 0] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 6, 8, 3] [7, 1] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 9] [7, 2, 3, 10, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 10] [7, 2, 3, 11, 6, 8] (by decide)
                      · intro hK
                        exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6, 10] (by decide)
                    · intro hK
                      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 8, 10] [7, 1, 2, 3, 11, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 10] [7, 1, 2, 3, 11, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
  · intro hK
    exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2, 3] [7, 5, 0] (by decide)
  · intro hK
    refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 1, 2, 3] [7, 6, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 2, 3] [7, 6, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 3] [7, 6, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5] [7, 6, 0] (by decide)
    · intro hK
      refine L_lib_28854.br11 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hK
        refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 2, 9] [7, 1, 8, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 0, 1, 2, 9] [7, 6, 3, 10, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 0, 1, 2, 3] [7, 6, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 0, 1, 2, 9] [7, 6, 8, 3, 10, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 0, 1, 2, 3] [7, 6, 10, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 6, 11] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 1, 2, 3] [7, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 2, 3] [7, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 3] [7, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11] [7, 1, 2, 3, 10, 5, 0] (by decide)
      · intro hK
        refine L_lib_28854.br4 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 2, 9] [7, 1, 8, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 9] [7, 6, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 3] [7, 6, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 3] [7, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 9] [7, 6, 8, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 3] [7, 6, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 3] [7, 6, 11, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 1, 2, 3] [7, 6, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 2, 3] [7, 6, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 3] [7, 6, 0] (by decide)
        · intro hK
          refine L_lib_28854.br8 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 6, 0, 1, 8] [7, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0, 2, 3] [7, 1, 8, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0, 3] [7, 1, 8, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 1] [7, 2, 3, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 8, 2, 9] [7, 1, 3, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 8, 3] [7, 1, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 8, 3] [7, 1, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0, 10] [7, 1, 8, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 2, 3] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 3] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 6, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 10] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 6, 11] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 9] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0, 2, 3] [7, 1, 8, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0, 3] [7, 1, 8, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br3 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 10] [7, 2, 3, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 10] [7, 2, 3, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 1] [7, 2, 3, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 8, 2, 9] [7, 1, 3, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 8, 3] [7, 1, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 8, 3] [7, 1, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br3 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 1, 8, 10] [7, 2, 3, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 6, 0, 10] [7, 1, 2, 3, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          refine L_lib_28854.br8 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 1, 8] [7, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 2, 3] [7, 1, 8, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 3] [7, 1, 8, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8] [7, 2, 9, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 1] [7, 2, 3, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 2, 9] [7, 1, 3, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 3] [7, 1, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 3] [7, 1, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 10] [7, 1, 8, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 2, 3] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 3] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 6, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 9] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 10] [7, 1, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 6, 11] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 9] [7, 2, 3, 10, 5, 0] (by decide)
          · intro hK
            refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 2, 3] [7, 1, 8, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 3] [7, 1, 8, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br3 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 10] [7, 2, 3, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 10] [7, 2, 3, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 1] [7, 2, 3, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 2, 9] [7, 1, 3, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 3] [7, 1, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 3] [7, 1, 10, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
            · intro hK
              refine L_lib_28854.br3 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 10] [7, 2, 3, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 10] [7, 1, 2, 3, 5] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 6] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 8, 3] [7, 6, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 10] [7, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 8, 3] [7, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 11, 10] [7, 6, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 6, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 6, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 10] [7, 6, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 6, 0] (by decide)
  · intro hK
    exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2, 9] [7, 8, 3, 10, 5, 0] (by decide)
  · intro hK
    refine L_lib_28854.br2 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2] [7, 9, 3, 10, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2] [7, 9, 3, 10, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2] [7, 9, 3, 10, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2, 8] [7, 9, 3, 10, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 10, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2] [7, 9, 3, 10, 5, 0] (by decide)
  · intro hK
    exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 2, 3] [7, 10, 5, 0] (by decide)
  · intro hK
    refine L_lib_28854.br4 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hK
      refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 1, 2, 3] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 2, 3] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 3] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 3] [7, 11, 5] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 3] [7, 11, 5, 10] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 0, 1, 2, 3] [7, 11, 5] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 1, 2, 3] [7, 11, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 2, 3] [7, 11, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 3] [7, 11, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 6, 1, 2, 3] [7, 11, 5, 0] (by decide)
    · intro hK
      refine L_lib_28854.br5 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 1, 2, 3] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 2, 3] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 3] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5] [7, 11, 6, 0] (by decide)
      · intro hK
        refine L_lib_28854.br8 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 1, 8] [7, 2, 3, 10, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 2, 3] [7, 1, 8, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 3] [7, 1, 8, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8] [7, 2, 9, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 9, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 1] [7, 2, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 2, 9] [7, 1, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 3] [7, 1, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 3] [7, 1, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8] [7, 1, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 10] [7, 1, 8, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 2, 3] [7, 1, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 3] [7, 1, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 6, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 9] [7, 1, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 6, 10] [7, 1, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 6] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 9] [7, 2, 3, 10, 5, 0] (by decide)
        · intro hK
          refine L_lib_28854.br0 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 2, 3] [7, 1, 8, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 3] [7, 1, 8, 10, 5] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            refine L_lib_28854.br3 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 10] [7, 2, 3, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 10] [7, 2, 3, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0] [7, 1, 2, 3, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            refine L_lib_28854.br1 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 1] [7, 2, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 2, 9] [7, 1, 3, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1] [7, 2, 3, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 3] [7, 1, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 9] [7, 2, 3, 10, 5, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 8, 3] [7, 1, 10, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 8, 3] [7, 1, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 9] [7, 1, 2, 3, 10, 5] (by decide)
          · intro hK
            refine L_lib_28854.br3 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 10] [7, 2, 3, 0] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6, 0, 10] [7, 1, 2, 3, 5] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 8] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 10] [7, 1, 2, 3, 11, 6] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 11, 6, 0] [7, 1, 2, 3, 10, 5] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8] [7, 2, 3, 10, 5, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 8, 3] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 9] [7, 11, 6, 0] (by decide)
      · intro hK
        exact L_lib_28854.leaf M h hK [4, 5, 10] [7, 11, 6, 0] (by decide)
      · intro hK
        refine L_lib_28854.br9 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 6, 1, 8, 3] [7, 2, 9, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 5, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 9, 6, 0] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 9, 8] (by decide)
        · intro hK
          exact L_lib_28854.leaf M h hK [4, 11, 6, 1, 8, 3] [7, 2, 9, 10, 5, 0] (by decide)
        · intro hK
          refine L_lib_28854.br10 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 6, 0] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 8] (by decide)
          · intro hK
            exact L_lib_28854.leaf M h hK [4, 5, 11] [7, 1, 2, 3, 10, 9] (by decide)
          · intro hK
            refine L_lib_28854.br6 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 8, 3] [7, 2, 9, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 9] [7, 11, 6, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 11, 6] [7, 1, 2, 3, 10, 5, 0] (by decide)
            · intro hK
              refine L_lib_28854.br11 M h hK ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 11] [7, 1, 2, 3, 10, 5, 0] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 6] [7, 1, 2, 3, 10, 11, 8] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 9] (by decide)
              · intro hK
                exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 6] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 9] [7, 11, 6, 8, 3, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 6, 9] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 6, 10] (by decide)
            · intro hK
              exact L_lib_28854.leaf M h hK [4, 5, 0, 1, 2, 3] [7, 11, 6] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 8, 3] [7, 11, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 9] [7, 1, 2, 3, 10, 5, 0] (by decide)
    · intro hK
      exact L_lib_28854.leaf M h hK [4, 10] [7, 11, 5, 0] (by decide)
