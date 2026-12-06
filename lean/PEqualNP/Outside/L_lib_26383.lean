import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26383_aux

inductive T where
  | leaf : ℕ → ℕ → T
  | split : ℕ → T → T → T → T

def look : List (ℕ × Fin 3) → ℕ → Option (Fin 3)
  | [], _ => none
  | (u, k) :: r, v => if u = v then some k else look r v

def chk (E : List (ℕ × ℕ)) : List (ℕ × Fin 3) → T → Bool
  | ρ, .leaf a b => decide ((a, b) ∈ E) && (match look ρ a, look ρ b with
      | some x, some y => decide (x = y)
      | _, _ => false)
  | ρ, .split v t0 t1 t2 => chk E ((v, 0) :: ρ) t0 && chk E ((v, 1) :: ρ) t1 && chk E ((v, 2) :: ρ) t2

theorem look_cons (v u : ℕ) (k : Fin 3) (ρ : List (ℕ × Fin 3)) :
    look ((v, k) :: ρ) u = if v = u then some k else look ρ u := rfl

theorem sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) : ∀ (t : T) (ρ : List (ℕ × Fin 3)),
    chk E ρ t = true → (∀ v k, look ρ v = some k → col v = k) → ∃ e ∈ E, col e.1 = col e.2 := by
  intro t
  induction t with
  | leaf a b =>
    intro ρ h hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm, h2⟩ := h
    refine ⟨(a, b), hm, ?_⟩
    cases ha : look ρ a with
    | none => simp [ha] at h2
    | some x =>
      cases hb : look ρ b with
      | none => simp [ha, hb] at h2
      | some y =>
        simp only [ha, hb, decide_eq_true_eq] at h2
        rw [hc a x ha, hc b y hb, h2]
  | split v t0 t1 t2 ih0 ih1 ih2 =>
    intro ρ h hc
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have ext : ∀ k : Fin 3, col v = k → ∀ u j, look ((v, k) :: ρ) u = some j → col u = j := by
      intro k hk u j hu
      rw [look_cons] at hu
      split_ifs at hu with hvu
      · subst hvu
        simp only [Option.some.injEq] at hu
        rw [hk, hu]
      · exact hc u j hu
    have hv : col v = 0 ∨ col v = 1 ∨ col v = 2 := by
      generalize col v = x
      fin_cases x <;> simp
    rcases hv with hv | hv | hv
    · exact ih0 _ h0 (ext 0 hv)
    · exact ih1 _ h1 (ext 1 hv)
    · exact ih2 _ h2 (ext 2 hv)

def E : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 6), (0, 9), (0, 12), (1, 2), (1, 4), (1, 7), (1, 10), (1, 13), (2, 5), (2, 8), (2, 11), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 16), (5, 6), (5, 17), (6, 7), (6, 18), (7, 8), (7, 19), (8, 9), (8, 20), (9, 10), (9, 21), (10, 11), (10, 22), (11, 12), (11, 23), (12, 13), (12, 24), (13, 14), (13, 25), (14, 26), (15, 16), (15, 26), (15, 27), (16, 17), (17, 18), (17, 27), (18, 19), (19, 20), (19, 27), (20, 21), (21, 22), (21, 27), (22, 23), (23, 24), (23, 27), (24, 25), (25, 26), (25, 27)]

def cert : T := (.split 0 (.split 1 (.leaf 0 1) (.split 2 (.leaf 0 2) (.leaf 1 2) (.split 3 (.leaf 0 3) (.split 14 (.split 13 (.leaf 13 14) (.leaf 1 13) (.split 12 (.leaf 0 12) (.split 11 (.split 10 (.leaf 10 11) (.leaf 1 10) (.split 9 (.leaf 0 9) (.split 8 (.split 7 (.leaf 7 8) (.leaf 1 7) (.split 6 (.leaf 0 6) (.split 5 (.split 4 (.leaf 4 5) (.leaf 1 4) (.split 15 (.split 16 (.leaf 15 16) (.split 17 (.leaf 5 17) (.leaf 16 17) (.split 27 (.leaf 15 27) (.split 19 (.split 18 (.leaf 18 19) (.leaf 6 18) (.leaf 17 18)) (.leaf 19 27) (.leaf 7 19)) (.leaf 17 27))) (.leaf 4 16)) (.leaf 3 15) (.split 26 (.leaf 14 26) (.split 25 (.split 27 (.leaf 25 27) (.split 17 (.leaf 5 17) (.leaf 17 27) (.split 19 (.split 18 (.leaf 18 19) (.leaf 6 18) (.leaf 17 18)) (.leaf 19 27) (.leaf 7 19))) (.leaf 15 27)) (.leaf 25 26) (.leaf 13 25)) (.leaf 15 26)))) (.leaf 5 6) (.leaf 2 5)) (.leaf 6 7))) (.leaf 8 9) (.leaf 2 8)) (.leaf 9 10))) (.leaf 11 12) (.leaf 2 11)) (.leaf 12 13))) (.leaf 3 14) (.leaf 2 14)) (.split 4 (.split 5 (.leaf 4 5) (.split 6 (.leaf 0 6) (.leaf 5 6) (.split 7 (.split 8 (.leaf 7 8) (.split 9 (.leaf 0 9) (.leaf 8 9) (.split 10 (.split 11 (.leaf 10 11) (.split 12 (.leaf 0 12) (.leaf 11 12) (.split 13 (.split 14 (.leaf 13 14) (.split 15 (.split 26 (.leaf 15 26) (.leaf 14 26) (.split 25 (.leaf 13 25) (.split 27 (.leaf 15 27) (.leaf 25 27) (.split 17 (.split 19 (.leaf 7 19) (.split 18 (.leaf 17 18) (.leaf 18 19) (.leaf 6 18)) (.leaf 19 27)) (.leaf 5 17) (.leaf 17 27))) (.leaf 25 26))) (.split 16 (.leaf 4 16) (.leaf 15 16) (.split 17 (.split 27 (.leaf 17 27) (.leaf 15 27) (.split 19 (.leaf 7 19) (.split 18 (.leaf 17 18) (.leaf 18 19) (.leaf 6 18)) (.leaf 19 27))) (.leaf 5 17) (.leaf 16 17))) (.leaf 3 15)) (.leaf 2 14)) (.leaf 1 13) (.leaf 12 13))) (.leaf 2 11)) (.leaf 1 10) (.leaf 9 10))) (.leaf 2 8)) (.leaf 1 7) (.leaf 6 7))) (.leaf 2 5)) (.leaf 1 4) (.leaf 3 4)))) (.split 2 (.leaf 0 2) (.split 3 (.leaf 0 3) (.split 4 (.split 5 (.leaf 4 5) (.leaf 2 5) (.split 6 (.leaf 0 6) (.split 7 (.split 8 (.leaf 7 8) (.leaf 2 8) (.split 9 (.leaf 0 9) (.split 10 (.split 11 (.leaf 10 11) (.leaf 2 11) (.split 12 (.leaf 0 12) (.split 13 (.split 14 (.leaf 13 14) (.leaf 2 14) (.split 15 (.split 26 (.leaf 15 26) (.split 25 (.leaf 13 25) (.leaf 25 26) (.split 27 (.leaf 15 27) (.split 17 (.split 19 (.leaf 7 19) (.leaf 19 27) (.split 18 (.leaf 17 18) (.leaf 6 18) (.leaf 18 19))) (.leaf 17 27) (.leaf 5 17)) (.leaf 25 27))) (.leaf 14 26)) (.leaf 3 15) (.split 16 (.leaf 4 16) (.split 17 (.split 27 (.leaf 17 27) (.split 19 (.leaf 7 19) (.leaf 19 27) (.split 18 (.leaf 17 18) (.leaf 6 18) (.leaf 18 19))) (.leaf 15 27)) (.leaf 16 17) (.leaf 5 17)) (.leaf 15 16)))) (.leaf 12 13) (.leaf 1 13)) (.leaf 11 12))) (.leaf 9 10) (.leaf 1 10)) (.leaf 8 9))) (.leaf 6 7) (.leaf 1 7)) (.leaf 5 6))) (.leaf 3 4) (.leaf 1 4)) (.split 14 (.split 13 (.leaf 13 14) (.split 12 (.leaf 0 12) (.leaf 12 13) (.split 11 (.split 10 (.leaf 10 11) (.split 9 (.leaf 0 9) (.leaf 9 10) (.split 8 (.split 7 (.leaf 7 8) (.split 6 (.leaf 0 6) (.leaf 6 7) (.split 5 (.split 4 (.leaf 4 5) (.split 15 (.split 16 (.leaf 15 16) (.leaf 4 16) (.split 17 (.leaf 5 17) (.split 27 (.leaf 15 27) (.leaf 17 27) (.split 19 (.split 18 (.leaf 18 19) (.leaf 17 18) (.leaf 6 18)) (.leaf 7 19) (.leaf 19 27))) (.leaf 16 17))) (.split 26 (.leaf 14 26) (.leaf 15 26) (.split 25 (.split 27 (.leaf 25 27) (.leaf 15 27) (.split 17 (.leaf 5 17) (.split 19 (.split 18 (.leaf 18 19) (.leaf 17 18) (.leaf 6 18)) (.leaf 7 19) (.leaf 19 27)) (.leaf 17 27))) (.leaf 13 25) (.leaf 25 26))) (.leaf 3 15)) (.leaf 1 4)) (.leaf 2 5) (.leaf 5 6))) (.leaf 1 7)) (.leaf 2 8) (.leaf 8 9))) (.leaf 1 10)) (.leaf 2 11) (.leaf 11 12))) (.leaf 1 13)) (.leaf 2 14) (.leaf 3 14))) (.leaf 1 2))) (.split 1 (.split 2 (.leaf 1 2) (.leaf 0 2) (.split 3 (.split 14 (.leaf 3 14) (.split 13 (.leaf 1 13) (.leaf 13 14) (.split 12 (.split 11 (.leaf 11 12) (.split 10 (.leaf 1 10) (.leaf 10 11) (.split 9 (.split 8 (.leaf 8 9) (.split 7 (.leaf 1 7) (.leaf 7 8) (.split 6 (.split 5 (.leaf 5 6) (.split 4 (.leaf 1 4) (.leaf 4 5) (.split 15 (.leaf 3 15) (.split 16 (.split 17 (.leaf 16 17) (.leaf 5 17) (.split 27 (.split 19 (.leaf 19 27) (.split 18 (.leaf 6 18) (.leaf 18 19) (.leaf 17 18)) (.leaf 7 19)) (.leaf 15 27) (.leaf 17 27))) (.leaf 15 16) (.leaf 4 16)) (.split 26 (.split 25 (.leaf 25 26) (.split 27 (.split 17 (.leaf 17 27) (.leaf 5 17) (.split 19 (.leaf 19 27) (.split 18 (.leaf 6 18) (.leaf 18 19) (.leaf 17 18)) (.leaf 7 19))) (.leaf 25 27) (.leaf 15 27)) (.leaf 13 25)) (.leaf 14 26) (.leaf 15 26)))) (.leaf 2 5)) (.leaf 0 6) (.leaf 6 7))) (.leaf 2 8)) (.leaf 0 9) (.leaf 9 10))) (.leaf 2 11)) (.leaf 0 12) (.leaf 12 13))) (.leaf 2 14)) (.leaf 0 3) (.split 4 (.leaf 1 4) (.split 5 (.split 6 (.leaf 5 6) (.leaf 0 6) (.split 7 (.leaf 1 7) (.split 8 (.split 9 (.leaf 8 9) (.leaf 0 9) (.split 10 (.leaf 1 10) (.split 11 (.split 12 (.leaf 11 12) (.leaf 0 12) (.split 13 (.leaf 1 13) (.split 14 (.split 15 (.split 16 (.leaf 15 16) (.leaf 4 16) (.split 17 (.leaf 5 17) (.split 27 (.leaf 15 27) (.leaf 17 27) (.split 19 (.split 18 (.leaf 18 19) (.leaf 17 18) (.leaf 6 18)) (.leaf 7 19) (.leaf 19 27))) (.leaf 16 17))) (.split 26 (.leaf 14 26) (.leaf 15 26) (.split 25 (.split 27 (.leaf 25 27) (.leaf 15 27) (.split 17 (.leaf 5 17) (.split 19 (.split 18 (.leaf 18 19) (.leaf 17 18) (.leaf 6 18)) (.leaf 7 19) (.leaf 19 27)) (.leaf 17 27))) (.leaf 13 25) (.leaf 25 26))) (.leaf 3 15)) (.leaf 13 14) (.leaf 2 14)) (.leaf 12 13))) (.leaf 10 11) (.leaf 2 11)) (.leaf 9 10))) (.leaf 7 8) (.leaf 2 8)) (.leaf 6 7))) (.leaf 4 5) (.leaf 2 5)) (.leaf 3 4)))) (.leaf 0 1) (.split 2 (.split 3 (.split 4 (.leaf 3 4) (.split 5 (.leaf 2 5) (.leaf 4 5) (.split 6 (.split 7 (.leaf 6 7) (.split 8 (.leaf 2 8) (.leaf 7 8) (.split 9 (.split 10 (.leaf 9 10) (.split 11 (.leaf 2 11) (.leaf 10 11) (.split 12 (.split 13 (.leaf 12 13) (.split 14 (.leaf 2 14) (.leaf 13 14) (.split 15 (.leaf 3 15) (.split 26 (.split 25 (.leaf 25 26) (.leaf 13 25) (.split 27 (.split 17 (.leaf 17 27) (.split 19 (.leaf 19 27) (.leaf 7 19) (.split 18 (.leaf 6 18) (.leaf 17 18) (.leaf 18 19))) (.leaf 5 17)) (.leaf 15 27) (.leaf 25 27))) (.leaf 15 26) (.leaf 14 26)) (.split 16 (.split 17 (.leaf 16 17) (.split 27 (.split 19 (.leaf 19 27) (.leaf 7 19) (.split 18 (.leaf 6 18) (.leaf 17 18) (.leaf 18 19))) (.leaf 17 27) (.leaf 15 27)) (.leaf 5 17)) (.leaf 4 16) (.leaf 15 16)))) (.leaf 1 13)) (.leaf 0 12) (.leaf 11 12))) (.leaf 1 10)) (.leaf 0 9) (.leaf 8 9))) (.leaf 1 7)) (.leaf 0 6) (.leaf 5 6))) (.leaf 1 4)) (.leaf 0 3) (.split 14 (.leaf 2 14) (.split 13 (.split 12 (.leaf 12 13) (.leaf 0 12) (.split 11 (.leaf 2 11) (.split 10 (.split 9 (.leaf 9 10) (.leaf 0 9) (.split 8 (.leaf 2 8) (.split 7 (.split 6 (.leaf 6 7) (.leaf 0 6) (.split 5 (.leaf 2 5) (.split 4 (.split 15 (.split 26 (.leaf 15 26) (.leaf 14 26) (.split 25 (.leaf 13 25) (.split 27 (.leaf 15 27) (.leaf 25 27) (.split 17 (.split 19 (.leaf 7 19) (.split 18 (.leaf 17 18) (.leaf 18 19) (.leaf 6 18)) (.leaf 19 27)) (.leaf 5 17) (.leaf 17 27))) (.leaf 25 26))) (.split 16 (.leaf 4 16) (.leaf 15 16) (.split 17 (.split 27 (.leaf 17 27) (.leaf 15 27) (.split 19 (.leaf 7 19) (.split 18 (.leaf 17 18) (.leaf 18 19) (.leaf 6 18)) (.leaf 19 27))) (.leaf 5 17) (.leaf 16 17))) (.leaf 3 15)) (.leaf 4 5) (.leaf 1 4)) (.leaf 5 6))) (.leaf 7 8) (.leaf 1 7)) (.leaf 8 9))) (.leaf 10 11) (.leaf 1 10)) (.leaf 11 12))) (.leaf 13 14) (.leaf 1 13)) (.leaf 3 14))) (.leaf 0 2) (.leaf 1 2))) (.split 1 (.split 2 (.leaf 1 2) (.split 3 (.split 14 (.leaf 3 14) (.leaf 2 14) (.split 13 (.leaf 1 13) (.split 12 (.split 11 (.leaf 11 12) (.leaf 2 11) (.split 10 (.leaf 1 10) (.split 9 (.split 8 (.leaf 8 9) (.leaf 2 8) (.split 7 (.leaf 1 7) (.split 6 (.split 5 (.leaf 5 6) (.leaf 2 5) (.split 4 (.leaf 1 4) (.split 15 (.leaf 3 15) (.split 26 (.split 25 (.leaf 25 26) (.leaf 13 25) (.split 27 (.split 17 (.leaf 17 27) (.split 19 (.leaf 19 27) (.leaf 7 19) (.split 18 (.leaf 6 18) (.leaf 17 18) (.leaf 18 19))) (.leaf 5 17)) (.leaf 15 27) (.leaf 25 27))) (.leaf 15 26) (.leaf 14 26)) (.split 16 (.split 17 (.leaf 16 17) (.split 27 (.split 19 (.leaf 19 27) (.leaf 7 19) (.split 18 (.leaf 6 18) (.leaf 17 18) (.leaf 18 19))) (.leaf 17 27) (.leaf 15 27)) (.leaf 5 17)) (.leaf 4 16) (.leaf 15 16))) (.leaf 4 5))) (.leaf 6 7) (.leaf 0 6)) (.leaf 7 8))) (.leaf 9 10) (.leaf 0 9)) (.leaf 10 11))) (.leaf 12 13) (.leaf 0 12)) (.leaf 13 14))) (.split 4 (.leaf 1 4) (.leaf 3 4) (.split 5 (.split 6 (.leaf 5 6) (.split 7 (.leaf 1 7) (.leaf 6 7) (.split 8 (.split 9 (.leaf 8 9) (.split 10 (.leaf 1 10) (.leaf 9 10) (.split 11 (.split 12 (.leaf 11 12) (.split 13 (.leaf 1 13) (.leaf 12 13) (.split 14 (.split 15 (.split 16 (.leaf 15 16) (.split 17 (.leaf 5 17) (.leaf 16 17) (.split 27 (.leaf 15 27) (.split 19 (.split 18 (.leaf 18 19) (.leaf 6 18) (.leaf 17 18)) (.leaf 19 27) (.leaf 7 19)) (.leaf 17 27))) (.leaf 4 16)) (.leaf 3 15) (.split 26 (.leaf 14 26) (.split 25 (.split 27 (.leaf 25 27) (.split 17 (.leaf 5 17) (.leaf 17 27) (.split 19 (.split 18 (.leaf 18 19) (.leaf 6 18) (.leaf 17 18)) (.leaf 19 27) (.leaf 7 19))) (.leaf 15 27)) (.leaf 25 26) (.leaf 13 25)) (.leaf 15 26))) (.leaf 2 14) (.leaf 13 14))) (.leaf 0 12)) (.leaf 2 11) (.leaf 10 11))) (.leaf 0 9)) (.leaf 2 8) (.leaf 7 8))) (.leaf 0 6)) (.leaf 2 5) (.leaf 4 5))) (.leaf 0 3)) (.leaf 0 2)) (.split 2 (.split 3 (.split 4 (.leaf 3 4) (.leaf 1 4) (.split 5 (.leaf 2 5) (.split 6 (.split 7 (.leaf 6 7) (.leaf 1 7) (.split 8 (.leaf 2 8) (.split 9 (.split 10 (.leaf 9 10) (.leaf 1 10) (.split 11 (.leaf 2 11) (.split 12 (.split 13 (.leaf 12 13) (.leaf 1 13) (.split 14 (.leaf 2 14) (.split 15 (.leaf 3 15) (.split 16 (.split 17 (.leaf 16 17) (.leaf 5 17) (.split 27 (.split 19 (.leaf 19 27) (.split 18 (.leaf 6 18) (.leaf 18 19) (.leaf 17 18)) (.leaf 7 19)) (.leaf 15 27) (.leaf 17 27))) (.leaf 15 16) (.leaf 4 16)) (.split 26 (.split 25 (.leaf 25 26) (.split 27 (.split 17 (.leaf 17 27) (.leaf 5 17) (.split 19 (.leaf 19 27) (.split 18 (.leaf 6 18) (.leaf 18 19) (.leaf 17 18)) (.leaf 7 19))) (.leaf 25 27) (.leaf 15 27)) (.leaf 13 25)) (.leaf 14 26) (.leaf 15 26))) (.leaf 13 14))) (.leaf 11 12) (.leaf 0 12)) (.leaf 10 11))) (.leaf 8 9) (.leaf 0 9)) (.leaf 7 8))) (.leaf 5 6) (.leaf 0 6)) (.leaf 4 5))) (.split 14 (.leaf 2 14) (.leaf 3 14) (.split 13 (.split 12 (.leaf 12 13) (.split 11 (.leaf 2 11) (.leaf 11 12) (.split 10 (.split 9 (.leaf 9 10) (.split 8 (.leaf 2 8) (.leaf 8 9) (.split 7 (.split 6 (.leaf 6 7) (.split 5 (.leaf 2 5) (.leaf 5 6) (.split 4 (.split 15 (.split 26 (.leaf 15 26) (.split 25 (.leaf 13 25) (.leaf 25 26) (.split 27 (.leaf 15 27) (.split 17 (.split 19 (.leaf 7 19) (.leaf 19 27) (.split 18 (.leaf 17 18) (.leaf 6 18) (.leaf 18 19))) (.leaf 17 27) (.leaf 5 17)) (.leaf 25 27))) (.leaf 14 26)) (.leaf 3 15) (.split 16 (.leaf 4 16) (.split 17 (.split 27 (.leaf 17 27) (.split 19 (.leaf 7 19) (.leaf 19 27) (.split 18 (.leaf 17 18) (.leaf 6 18) (.leaf 18 19))) (.leaf 15 27)) (.leaf 16 17) (.leaf 5 17)) (.leaf 15 16))) (.leaf 1 4) (.leaf 4 5))) (.leaf 0 6)) (.leaf 1 7) (.leaf 7 8))) (.leaf 0 9)) (.leaf 1 10) (.leaf 10 11))) (.leaf 0 12)) (.leaf 1 13) (.leaf 13 14))) (.leaf 0 3)) (.leaf 1 2) (.leaf 0 2)) (.leaf 0 1)))

theorem cert_ok : chk E [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_26383_aux

theorem PEqualNP.Outside.L_lib_26383 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 2), (0, 3), (0, 6), (0, 9), (0, 12), (1, 2), (1, 4), (1, 7), (1, 10), (1, 13), (2, 5), (2, 8), (2, 11), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 16), (5, 6), (5, 17), (6, 7), (6, 18), (7, 8), (7, 19), (8, 9), (8, 20), (9, 10), (9, 21), (10, 11), (10, 22), (11, 12), (11, 23), (12, 13), (12, 24), (13, 14), (13, 25), (14, 26), (15, 16), (15, 26), (15, 27), (16, 17), (17, 18), (17, 27), (18, 19), (19, 20), (19, 27), (20, 21), (21, 22), (21, 27), (22, 23), (23, 24), (23, 27), (24, 25), (25, 26), (25, 27)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  obtain ⟨e, he, heq⟩ := PEqualNP.Outside.L_lib_26383_aux.sound _ col _ [] PEqualNP.Outside.L_lib_26383_aux.cert_ok
    (fun v k hv => by simp [PEqualNP.Outside.L_lib_26383_aux.look] at hv)
  exact h e he heq
