import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27419

private abbrev C := Fin 3

private def step (a b : C) : Int :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

private theorem two : ∀ a b c : C, a ≠ b → b ≠ c →
    step a b + step b c = -2 * step a c := by decide +kernel

private def w3 (a b c : C) := step a c + step b a + step c b
private def w5 (a b c d e : C) :=
  step a c + step b d + step c e + step d a + step e b

private theorem base3 : ∀ a b c : C, a ≠ b → b ≠ c → c ≠ a →
    w3 a b c ≠ 0 := by decide +kernel

private theorem cap3 : ∀ a b c z : C, a ≠ z → b ≠ z → c ≠ z →
    w3 a b c = 0 := by decide +kernel

private theorem base5 : ∀ a b c d e : C, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a →
    w5 a b c d e ≠ 0 := by decide +kernel

private theorem cap5 : ∀ a b c d e z : C, a ≠ z → b ≠ z → c ≠ z → d ≠ z → e ≠ z →
    w5 a b c d e = 0 := by decide +kernel

private theorem transfer3 (a b c p q r : C)
    (h₁ : a ≠ q) (h₂ : q ≠ c) (h₃ : b ≠ r) (h₄ : r ≠ a)
    (h₅ : c ≠ p) (h₆ : p ≠ b) : w3 a b c = w3 p q r := by
  unfold w3
  have := two _ _ _ h₁ h₂
  have := two _ _ _ h₃ h₄
  have := two _ _ _ h₅ h₆
  have := two _ _ _ h₂ h₅
  have := two _ _ _ h₄ h₁
  have := two _ _ _ h₆ h₃
  omega

private theorem transfer5 (a b c d e p q r s t : C)
    (h₁ : a ≠ q) (h₂ : q ≠ c) (h₃ : b ≠ r) (h₄ : r ≠ d)
    (h₅ : c ≠ s) (h₆ : s ≠ e) (h₇ : d ≠ t) (h₈ : t ≠ a)
    (h₉ : e ≠ p) (h₁₀ : p ≠ b) : w5 a b c d e = w5 p q r s t := by
  unfold w5
  have := two _ _ _ h₁ h₂
  have := two _ _ _ h₃ h₄
  have := two _ _ _ h₅ h₆
  have := two _ _ _ h₇ h₈
  have := two _ _ _ h₉ h₁₀
  have := two _ _ _ h₂ h₅
  have := two _ _ _ h₄ h₇
  have := two _ _ _ h₆ h₉
  have := two _ _ _ h₈ h₁
  have := two _ _ _ h₁₀ h₃
  omega

end PEqualNP.Outside.L_lib_27419

open PEqualNP.Outside.L_lib_27419

theorem PEqualNP.Outside.L_lib_27419 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 9), (0, 16), (0, 25), (0, 34), (1, 5), (1, 9), (1, 25), (1, 26), (2, 12), (2, 21), (2, 22), (3, 8), (3, 21), (3, 30), (3, 31), (4, 12), (4, 24), (4, 27), (4, 29), (5, 11), (5, 15), (6, 8), (6, 14), (6, 18), (6, 28), (7, 20), (7, 22), (7, 30), (8, 16), (8, 17), (9, 16), (9, 26), (10, 21), (10, 22), (10, 30), (11, 16), (11, 26), (11, 34), (12, 32), (12, 33), (13, 14), (13, 16), (13, 28), (13, 29), (14, 27), (14, 31), (15, 25), (15, 34), (16, 18), (17, 20), (17, 28), (17, 30), (18, 27), (18, 29), (19, 20), (19, 24), (19, 28), (19, 29), (20, 23), (21, 32), (22, 23), (22, 33), (23, 24), (24, 33), (26, 31), (27, 32), (31, 32)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨f, h⟩
  simp only [List.forall_mem_cons] at h
  rcases h with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,
    h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,
    h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,
    h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,_⟩
  have small : f 26 = f 16 := by
    by_contra missing
    apply base3 (f 26) (f 16) (f 9) missing h31.symm h32
    calc
      _ = w3 (f 0) (f 1) (f 11) := by
        apply transfer3 <;> first | assumption | exact Ne.symm (by assumption)
      _ = w3 (f 5) (f 34) (f 25) := by
        apply transfer3 <;> first | assumption | exact Ne.symm (by assumption)
      _ = 0 := cap3 _ _ _ (f 15) h21 h48.symm h47.symm
  have large : f 16 = f 31 := by
    by_contra missing
    apply base5 (f 14) (f 6) (f 18) (f 16) (f 13) <;>
      try first | assumption | exact Ne.symm (by assumption)
    calc
      _ = w5 (f 28) (f 27) (f 8) (f 29) (f 31) := by
        apply transfer5 <;> first | assumption | exact Ne.symm (by assumption)
      _ = w5 (f 32) (f 17) (f 4) (f 3) (f 19) := by
        apply transfer5 <;> first | assumption | exact Ne.symm (by assumption)
      _ = w5 (f 20) (f 12) (f 30) (f 24) (f 21) := by
        apply transfer5 <;> first | assumption | exact Ne.symm (by assumption)
      _ = w5 (f 2) (f 7) (f 33) (f 10) (f 23) := by
        apply transfer5 <;> first | assumption | exact Ne.symm (by assumption)
      _ = 0 := by
        apply cap5 _ _ _ _ _ (f 22) <;> first | assumption | exact Ne.symm (by assumption)
  exact h65 (small.trans large)
