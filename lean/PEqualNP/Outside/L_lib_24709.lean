import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24709_aux

open PEqualNP.UniformTemplate

private lemma wfAux_append_cons (r d : ℕ) (o : Bool) (B : List Rule) (rl : Rule) :
    ∀ (A : List Rule) (j : ℕ),
      wfAux r d o j (A ++ rl :: B) = true →
      wfAux r d o (j + A.length) (rl :: B) = true
  | [], j, h => by simpa using h
  | a :: As, j, h => by
    simp only [List.cons_append, wfAux, Bool.and_eq_true] at h
    have ih := wfAux_append_cons r d o B rl As (j + 1) h.2
    have heq : j + 1 + As.length = j + (a :: As).length := by
      simp [List.length_cons]
      omega
    rwa [heq] at ih

private lemma wf_at_split (r : ℕ) (o : Bool) (A B : List Rule) (rl : Rule)
    (h : WellFormed r o (A ++ rl :: B) = true) :
    wfAux r (A.length + 1 + B.length) o A.length (rl :: B) = true := by
  simp only [WellFormed, Bool.and_eq_true] at h
  have h1 := wfAux_append_cons r (A ++ rl :: B).length o B rl A 0 h.2
  have hlen : (A ++ rl :: B).length = A.length + 1 + B.length := by
    simp [List.length_append, List.length_cons]
    omega
  simpa [hlen] using h1

lemma main_proof :
∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
  (∀ i k : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.and i k :: B)) = true →
    1 ≤ i ∧ i ≤ A.length ∧ 1 ≤ k ∧ k ≤ A.length) ∧
  (∀ i k : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.or i k :: B)) = true →
    1 ≤ i ∧ i ≤ A.length ∧ 1 ≤ k ∧ k ≤ A.length) ∧
  (∀ i : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.not i :: B)) = true →
    1 ≤ i ∧ i ≤ A.length) ∧
  (∀ a i : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.ex a i :: B)) = true →
    1 ≤ a ∧ a ≤ r ∧ 1 ≤ i ∧ i ≤ A.length) ∧
  (∀ i : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.prev i :: B)) = true →
    1 ≤ i ∧ i ≤ A.length + 1 + B.length) := by
  intro r o A B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k h
    have hw := wf_at_split r o A B (Rule.and i k) h
    simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2.1, hw.1.2.2⟩
  · intro i k h
    have hw := wf_at_split r o A B (Rule.or i k) h
    simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2.1, hw.1.2.2⟩
  · intro i h
    have hw := wf_at_split r o A B (Rule.not i) h
    simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1.1, hw.1.2⟩
  · intro a i h
    have hw := wf_at_split r o A B (Rule.ex a i) h
    simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2.1, hw.1.2.2⟩
  · intro i h
    have hw := wf_at_split r o A B (Rule.prev i) h
    simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1.1, hw.1.2⟩

end PEqualNP.Outside.L_lib_24709_aux

theorem PEqualNP.Outside.L_lib_24709 :
∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
  (∀ i k : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.and i k :: B)) = true →
    1 ≤ i ∧ i ≤ A.length ∧ 1 ≤ k ∧ k ≤ A.length) ∧
  (∀ i k : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.or i k :: B)) = true →
    1 ≤ i ∧ i ≤ A.length ∧ 1 ≤ k ∧ k ≤ A.length) ∧
  (∀ i : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.not i :: B)) = true →
    1 ≤ i ∧ i ≤ A.length) ∧
  (∀ a i : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.ex a i :: B)) = true →
    1 ≤ a ∧ a ≤ r ∧ 1 ≤ i ∧ i ≤ A.length) ∧
  (∀ i : ℕ, PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.prev i :: B)) = true →
    1 ≤ i ∧ i ≤ A.length + 1 + B.length) :=
  PEqualNP.Outside.L_lib_24709_aux.main_proof
