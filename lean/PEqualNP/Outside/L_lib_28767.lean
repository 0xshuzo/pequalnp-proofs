import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28767

def Ngraph : List (List ℕ) := [[1, 6], [3, 7], [0, 1], [2, 4], [2, 9], [1, 3], [1, 5], [3, 8], [3, 4], [2, 10], [0, 2]]

def chk (l : List ℕ) (ds : List (ℕ × ℕ)) : Bool :=
  (List.range 11).all fun v => l.getD v 0 == 0 ||
    (Ngraph.getD v []).any (fun w => l.getD w 0 == l.getD v 0) ||
    ds.any (fun p => p.1 == v && l.getD p.2 0 == l.getD v 0)

lemma leafL (M : List (List ℕ)) (l : List ℕ) (ds : List (ℕ × ℕ)) (hchk : chk l ds = true)
    (h2 : l.getD 2 0 = 1) (h5 : l.getD 5 0 = 2)
    (hN : ∀ v w : ℕ, v < 11 → w ∈ Ngraph.getD v [] → w ∈ M.getD v [])
    (hm : ∀ v w : ℕ, (v, w) ∈ ds → w ∈ M.getD v []) :
    ∃ L : ℕ → ℕ, L 2 = 1 ∧ L 5 = 2 ∧ ∀ v : ℕ, v < 11 → L v ≠ 0 → ∃ w ∈ M.getD v [], L w = L v := by
  refine ⟨fun v => l.getD v 0, h2, h5, ?_⟩
  intro v hv hne
  have := List.all_eq_true.1 hchk v (List.mem_range.2 hv)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at this
  rcases this with (h | ⟨w, hw, hw2⟩) | ⟨p, hp, h1, h2⟩
  · exact absurd h hne
  · exact ⟨w, hN v w hv hw, hw2⟩
  · obtain ⟨a, b⟩ := p
    simp at h1
    subst h1
    exact ⟨b, hm _ _ hp, h2⟩

lemma extraL (A B : List ℕ) (hB : B.length ≤ 2) (hA : 3 ≤ A.toFinset.card) : ∃ w ∈ A, w ∉ B := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hs : A.toFinset ⊆ B.toFinset := fun x hx => hcon x (List.mem_toFinset.1 hx) |> List.mem_toFinset.2
  have := Finset.card_le_card hs
  have := List.toFinset_card_le B
  omega

set_option maxHeartbeats 20000000 in
lemma keyL (M : List (List ℕ)) (hlen : M.length = 11)
    (h : ∀ v : ℕ, v < 11 → (∀ w ∈ Ngraph.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ L : ℕ → ℕ, L 2 = 1 ∧ L 5 = 2 ∧ ∀ v : ℕ, v < 11 → L v ≠ 0 → ∃ w ∈ M.getD v [], L w = L v := by
  have hN' : ∀ v w : ℕ, v < 11 → w ∈ Ngraph.getD v [] → w ∈ M.getD v [] := fun v w hv hw => (h v hv).1 w hw
  have hc : ∀ v : ℕ, v < 11 → ∃ w ∈ M.getD v [], w ∉ Ngraph.getD v [] := by
    intro v hv
    apply extraL
    · interval_cases v <;> simp [Ngraph]
    · exact (h v hv).2.2
  have e0 : 2 ∈ M.getD 0 [] ∨ 3 ∈ M.getD 0 [] ∨ 4 ∈ M.getD 0 [] ∨ 5 ∈ M.getD 0 [] ∨ 7 ∈ M.getD 0 [] ∨ 8 ∈ M.getD 0 [] ∨ 9 ∈ M.getD 0 [] ∨ 10 ∈ M.getD 0 [] := by
    obtain ⟨w, hw, hn⟩ := hc 0 (by norm_num)
    have hb := (h 0 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e1 : 0 ∈ M.getD 1 [] ∨ 2 ∈ M.getD 1 [] ∨ 4 ∈ M.getD 1 [] ∨ 5 ∈ M.getD 1 [] ∨ 6 ∈ M.getD 1 [] ∨ 8 ∈ M.getD 1 [] ∨ 9 ∈ M.getD 1 [] ∨ 10 ∈ M.getD 1 [] := by
    obtain ⟨w, hw, hn⟩ := hc 1 (by norm_num)
    have hb := (h 1 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 0 ∨ w = 2 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e2 : 3 ∈ M.getD 2 [] ∨ 4 ∈ M.getD 2 [] ∨ 5 ∈ M.getD 2 [] ∨ 6 ∈ M.getD 2 [] ∨ 7 ∈ M.getD 2 [] ∨ 8 ∈ M.getD 2 [] ∨ 9 ∈ M.getD 2 [] ∨ 10 ∈ M.getD 2 [] := by
    obtain ⟨w, hw, hn⟩ := hc 2 (by norm_num)
    have hb := (h 2 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e3 : 0 ∈ M.getD 3 [] ∨ 1 ∈ M.getD 3 [] ∨ 5 ∈ M.getD 3 [] ∨ 6 ∈ M.getD 3 [] ∨ 7 ∈ M.getD 3 [] ∨ 8 ∈ M.getD 3 [] ∨ 9 ∈ M.getD 3 [] ∨ 10 ∈ M.getD 3 [] := by
    obtain ⟨w, hw, hn⟩ := hc 3 (by norm_num)
    have hb := (h 3 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 0 ∨ w = 1 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e4 : 0 ∈ M.getD 4 [] ∨ 1 ∈ M.getD 4 [] ∨ 3 ∈ M.getD 4 [] ∨ 5 ∈ M.getD 4 [] ∨ 6 ∈ M.getD 4 [] ∨ 7 ∈ M.getD 4 [] ∨ 8 ∈ M.getD 4 [] ∨ 10 ∈ M.getD 4 [] := by
    obtain ⟨w, hw, hn⟩ := hc 4 (by norm_num)
    have hb := (h 4 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e5 : 0 ∈ M.getD 5 [] ∨ 2 ∈ M.getD 5 [] ∨ 4 ∈ M.getD 5 [] ∨ 6 ∈ M.getD 5 [] ∨ 7 ∈ M.getD 5 [] ∨ 8 ∈ M.getD 5 [] ∨ 9 ∈ M.getD 5 [] ∨ 10 ∈ M.getD 5 [] := by
    obtain ⟨w, hw, hn⟩ := hc 5 (by norm_num)
    have hb := (h 5 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 0 ∨ w = 2 ∨ w = 4 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e6 : 0 ∈ M.getD 6 [] ∨ 2 ∈ M.getD 6 [] ∨ 3 ∈ M.getD 6 [] ∨ 4 ∈ M.getD 6 [] ∨ 7 ∈ M.getD 6 [] ∨ 8 ∈ M.getD 6 [] ∨ 9 ∈ M.getD 6 [] ∨ 10 ∈ M.getD 6 [] := by
    obtain ⟨w, hw, hn⟩ := hc 6 (by norm_num)
    have hb := (h 6 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 0 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e7 : 0 ∈ M.getD 7 [] ∨ 1 ∈ M.getD 7 [] ∨ 2 ∈ M.getD 7 [] ∨ 4 ∈ M.getD 7 [] ∨ 5 ∈ M.getD 7 [] ∨ 6 ∈ M.getD 7 [] ∨ 9 ∈ M.getD 7 [] ∨ 10 ∈ M.getD 7 [] := by
    obtain ⟨w, hw, hn⟩ := hc 7 (by norm_num)
    have hb := (h 7 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 9 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e8 : 0 ∈ M.getD 8 [] ∨ 1 ∈ M.getD 8 [] ∨ 2 ∈ M.getD 8 [] ∨ 5 ∈ M.getD 8 [] ∨ 6 ∈ M.getD 8 [] ∨ 7 ∈ M.getD 8 [] ∨ 9 ∈ M.getD 8 [] ∨ 10 ∈ M.getD 8 [] := by
    obtain ⟨w, hw, hn⟩ := hc 8 (by norm_num)
    have hb := (h 8 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 9 ∨ w = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e9 : 0 ∈ M.getD 9 [] ∨ 1 ∈ M.getD 9 [] ∨ 3 ∈ M.getD 9 [] ∨ 4 ∈ M.getD 9 [] ∨ 5 ∈ M.getD 9 [] ∨ 6 ∈ M.getD 9 [] ∨ 7 ∈ M.getD 9 [] ∨ 8 ∈ M.getD 9 [] := by
    obtain ⟨w, hw, hn⟩ := hc 9 (by norm_num)
    have hb := (h 9 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  have e10 : 1 ∈ M.getD 10 [] ∨ 3 ∈ M.getD 10 [] ∨ 4 ∈ M.getD 10 [] ∨ 5 ∈ M.getD 10 [] ∨ 6 ∈ M.getD 10 [] ∨ 7 ∈ M.getD 10 [] ∨ 8 ∈ M.getD 10 [] ∨ 9 ∈ M.getD 10 [] := by
    obtain ⟨w, hw, hn⟩ := hc 10 (by norm_num)
    have hb := (h 10 (by norm_num)).2.1 w hw
    simp [Ngraph] at hn
    have : w = 1 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl hw | exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr (Or.inl hw)) | exact Or.inr (Or.inr (Or.inr (Or.inl hw))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw)))))))
  rcases e1 with h1_0 | h1_2 | h1_4 | h1_5 | h1_6 | h1_8 | h1_9 | h1_10
  · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e8 with h8_0 | h8_1 | h8_2 | h8_5 | h8_6 | h8_7 | h8_9 | h8_10
        · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2] [(1, 0), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2] [(1, 0), (10, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · exact leafL M [1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0] [(6, 3), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 7), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 8), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
          · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 7), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 3), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 7), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 7), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 3), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 7), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 7), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 7), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 3), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 3), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 0), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 0), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
  · exact leafL M [2, 1, 1, 2, 2, 2, 2, 0, 0, 2, 2] [(1, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
  · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e8 with h8_0 | h8_1 | h8_2 | h8_5 | h8_6 | h8_7 | h8_9 | h8_10
        · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 0), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 0), (10, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · exact leafL M [1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0] [(6, 3), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 7), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 8), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 7), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2] [(4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 4), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 4), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 4), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 4), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 4), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
  · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
    · exact leafL M [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] [(1, 5), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] [(1, 5), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] [(1, 5), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] [(1, 5), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] [(1, 5), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] [(1, 5), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] [(1, 5), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] [(1, 5), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
  · rcases e8 with h8_0 | h8_1 | h8_2 | h8_5 | h8_6 | h8_7 | h8_9 | h8_10
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 3), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 4), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 5), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 7), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 8), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 9), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 10), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1] [(1, 6), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1] [(1, 6), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0] [(6, 3), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1] [(1, 6), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1] [(1, 6), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 3), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 4), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 5), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 7), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 8), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 9), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 10), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1] [(1, 6), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1] [(1, 6), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 3), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 4), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 5), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 7), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 8), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 9), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 10), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1] [(1, 6), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1] [(1, 6), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 3), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 4), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 5), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 7), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 8), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 9), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2] [(0, 10), (1, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1] [(1, 6), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1] [(1, 6), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
  · rcases e8 with h8_0 | h8_1 | h8_2 | h8_5 | h8_6 | h8_7 | h8_9 | h8_10
    · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2] [(1, 8), (8, 0), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2] [(1, 8), (8, 0), (10, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2] [(1, 8), (8, 0), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2] [(1, 8), (8, 0), (10, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 0), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 0), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 0), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 0), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2] [(1, 8), (8, 0), (10, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2] [(1, 8), (8, 0), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2] [(1, 8), (6, 7), (10, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 0), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 8), (8, 0), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 8), (8, 0), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 8), (8, 0), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 8), (8, 0), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2] [(1, 8), (8, 0), (10, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2] [(1, 8), (8, 0), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 8), (8, 0), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
      · exact leafL M [1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0] [(6, 0), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0] [(6, 2), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0] [(6, 3), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 1, 0, 2, 1, 1, 2, 0, 0] [(1, 8), (6, 7), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 2), (1, 8), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 3), (1, 8), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 4), (1, 8), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 7), (1, 8), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 9), (1, 8), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 10), (1, 8), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 7), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 8), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 2), (1, 8), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 7), (1, 8), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 3), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 3), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 2), (1, 8), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 7), (1, 8), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
            · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 6), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 6), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 6), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 6), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
              · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 2, 1, 1, 1, 2, 0, 2, 1, 1, 1] [(0, 8), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 2, 1, 1, 1, 2, 0, 2, 1, 1, 1] [(0, 8), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1] [(6, 7), (8, 6), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1] [(6, 7), (8, 6), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1] [(6, 7), (8, 6), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1] [(6, 7), (8, 6), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 2, 1, 1, 1, 2, 0, 2, 1, 1, 1] [(0, 8), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 2, 1, 1, 1, 2, 0, 2, 1, 1, 1] [(0, 8), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 2, 1, 1, 1, 2, 0, 2, 1, 1, 1] [(0, 8), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 2, 1, 1, 1, 2, 0, 2, 1, 1, 1] [(0, 8), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              · exact leafL M [1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 0] [(1, 8), (6, 7), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 2, 2, 1, 2, 1, 2, 2] [(1, 8), (8, 6), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2] [(1, 8), (6, 7), (10, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(6, 7), (8, 6), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 2), (1, 8), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 7), (1, 8), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 2), (1, 8), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1] [(0, 7), (1, 8), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 7), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 7), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 8), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 0), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 1, 2, 0, 0] [(1, 8), (4, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 3), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 5), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 6), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 7), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 1, 2, 0, 0] [(1, 8), (4, 8), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 2] [(1, 8), (4, 10), (8, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1] [(6, 7), (8, 10), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 0] [(1, 8), (6, 7), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 8), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1] [(6, 10), (8, 10), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1] [(1, 8), (8, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 10), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1] [(3, 8), (7, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2] [(1, 8), (3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
  · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 7), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 7), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · rcases e8 with h8_0 | h8_1 | h8_2 | h8_5 | h8_6 | h8_7 | h8_9 | h8_10
        · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 0), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 0), (10, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · exact leafL M [1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0] [(6, 3), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 7), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 8), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · rcases e4 with h4_0 | h4_1 | h4_3 | h4_5 | h4_6 | h4_7 | h4_8 | h4_10
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2] [(1, 9), (4, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0] [(4, 1), (6, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2] [(1, 9), (4, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2] [(1, 9), (4, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2] [(1, 9), (4, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2] [(1, 9), (4, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2] [(1, 9), (4, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2] [(1, 9), (4, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] [(8, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 9), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 9), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 7), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 9), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 9), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 7), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 9), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 7), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 8), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 9), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 9), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
      · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
  · rcases e3 with h3_0 | h3_1 | h3_5 | h3_6 | h3_7 | h3_8 | h3_9 | h3_10
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · rcases e6 with h6_0 | h6_2 | h6_3 | h6_4 | h6_7 | h6_8 | h6_9 | h6_10
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · rcases e8 with h8_0 | h8_1 | h8_2 | h8_5 | h8_6 | h8_7 | h8_9 | h8_10
        · rcases e10 with h10_1 | h10_3 | h10_4 | h10_5 | h10_6 | h10_7 | h10_8 | h10_9
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 0), (10, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 0), (10, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2] [(6, 3), (10, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 2)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · exact leafL M [1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0] [(6, 3), (8, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e0 with h0_2 | h0_3 | h0_4 | h0_5 | h0_7 | h0_8 | h0_9 | h0_10
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 2), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 3), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 4), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 5), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 7), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1] [(0, 8), (3, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 9), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2] [(0, 10), (8, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · exact leafL M [2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2] [(8, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
        · rcases e7 with h7_0 | h7_1 | h7_2 | h7_4 | h7_5 | h7_6 | h7_9 | h7_10
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 3), (7, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1] [(6, 3), (7, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
            · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        · rcases e9 with h9_0 | h9_1 | h9_3 | h9_4 | h9_5 | h9_6 | h9_7 | h9_8
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 0)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0] [(6, 3), (9, 1)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 3)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · exact leafL M [2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] [(1, 10), (9, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 4)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0] [(3, 1), (6, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 0] [(3, 1), (6, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      · exact leafL M [1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1] [(3, 1), (6, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 5)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 6)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 10), (3, 7)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [1, 1, 1, 2, 1, 2, 2, 2, 2, 1, 1] [(1, 10), (3, 8)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 9)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)
    · exact leafL M [2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2] [(3, 10)] (by decide) rfl rfl hN' (fun v w hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; assumption)


end PEqualNP.Outside.L_lib_28767

theorem PEqualNP.Outside.L_lib_28767 : (
  let N : List (List ℕ) := [[1, 6], [3, 7], [0, 1], [2, 4], [2, 9], [1, 3], [1, 5], [3, 8], [3, 4], [2, 10], [0, 2]]
  ∀ M : List (List ℕ), M.length = 11 →
    (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  obtain ⟨L, hL2, hL5, hL⟩ := PEqualNP.Outside.L_lib_28767.keyL M hlen h
  have hs : ∀ v : ℕ, ∃ w : ℕ, (v < 11 → L v ≠ 0 → w ∈ M.getD v [] ∧ L w = L v) := by
    intro v
    by_cases hv : v < 11
    · by_cases h0 : L v = 0
      · exact ⟨0, fun _ h' => absurd h0 h'⟩
      · obtain ⟨w, hw, hw2⟩ := hL v hv h0
        exact ⟨w, fun _ _ => ⟨hw, hw2⟩⟩
    · exact ⟨0, fun h' => absurd h' hv⟩
  choose s hs using hs
  have inv : ∀ (a k : ℕ), a < 11 → L a = k → k ≠ 0 → ∀ i, (s^[i] a < 11 ∧ L (s^[i] a) = k) := by
    intro a k ha hLa hk i
    induction i with
    | zero => exact ⟨ha, hLa⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hm := hs (s^[i] a) ih.1 (by rw [ih.2]; exact hk)
      exact ⟨((h _ ih.1).2.1 _ hm.1).1, by rw [hm.2, ih.2]⟩
  have i1 := inv 2 1 (by norm_num) hL2 (by norm_num)
  have i2 := inv 5 2 (by norm_num) hL5 (by norm_num)
  refine ⟨fun i => s^[i] 2, fun i => s^[i] 5, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨(hs _ (i1 i).1 (by rw [(i1 i).2]; norm_num)).1, (hs _ (i2 i).1 (by rw [(i2 i).2]; norm_num)).1⟩
  · intro i j heq
    have a := (i1 i).2
    have b := (i2 j).2
    simp only at heq
    rw [heq] at a
    omega
