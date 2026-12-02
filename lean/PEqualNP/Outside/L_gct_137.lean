import PEqualNP.Defs
import Mathlib

theorem PEqualNP.Outside.L_gct_137 : ∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0 := by
  classical
  let f : ℝ → ℝ := fun x => 200*x^14 - 200*x^13 + 25*x^2 - 25*x + 6
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h₀ : 0 < f 0 := by norm_num [f]
  have h₁ : f (1/2) < 0 := by norm_num [f]
  have h₂ : 0 < f (7/10) := by norm_num [f]
  have h₃ : f (9/10) < 0 := by norm_num [f]
  have h₄ : 0 < f 1 := by norm_num [f]
  have up {u v : ℝ} (huv : u ≤ v) (hu : f u < 0) (hv : 0 < f v) :
      ∃ r ∈ Set.Ioo u v, f r = 0 :=
    intermediate_value_Ioo huv hc.continuousOn (show 0 ∈ Set.Ioo (f u) (f v) from ⟨hu,hv⟩)
  have down {u v : ℝ} (huv : u ≤ v) (hu : 0 < f u) (hv : f v < 0) :
      ∃ r ∈ Set.Ioo u v, f r = 0 :=
    intermediate_value_Ioo' huv hc.continuousOn (show 0 ∈ Set.Ioo (f v) (f u) from ⟨hv,hu⟩)
  obtain ⟨a,⟨ha,ha'⟩,za⟩ := down (by norm_num) h₀ h₁
  obtain ⟨b,⟨hb,hb'⟩,zb⟩ := up (by norm_num) h₁ h₂
  obtain ⟨c,⟨hc₀,hc₁⟩,zc⟩ := down (by norm_num) h₂ h₃
  obtain ⟨d,⟨hd,hd'⟩,zd⟩ := up (by norm_num) h₃ h₄
  have ab : a ≠ b := ne_of_lt (ha'.trans hb)
  have ac : a ≠ c := ne_of_lt (by linarith)
  have ad : a ≠ d := ne_of_lt (by linarith)
  have bc : b ≠ c := ne_of_lt (hb'.trans hc₀)
  have bd : b ≠ d := ne_of_lt (by linarith)
  have cd : c ≠ d := ne_of_lt (hc₁.trans hd)
  refine ⟨{a,b,c,d}, ?_, ?_⟩
  · simp [ab,ac,ad,bc,bd,cd]
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨ha,by linarith,za⟩
    · exact ⟨by linarith,by linarith,zb⟩
    · exact ⟨by linarith,by linarith,zc⟩
    · exact ⟨by linarith,hd',zd⟩
