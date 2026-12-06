import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29085_aux

def NN : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 1], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]

def TAB : List (List ℕ × List ℕ) := [([0, 2, 7, 9], [1, 3, 4, 5, 6]), ([0, 2, 4, 7, 9, 11], [1, 3, 5, 6, 10]), ([0, 2, 4, 7, 9], [1, 3, 5, 6, 10]), ([0, 2, 7], [1, 3, 4]), ([0, 2, 4, 6, 7, 9, 11], [1, 3, 5, 10, 12]), ([0, 8], [1, 2, 3, 4]), ([0, 1, 7], [2, 3, 4, 5, 6]), ([0, 1, 4, 7], [2, 3, 5, 6, 10]), ([0, 1, 5, 7], [2, 3, 4, 6, 11]), ([0, 1, 6, 7], [2, 3, 4, 5, 12]), ([0, 1, 8], [2, 3, 4, 5, 6]), ([0, 1, 7, 9], [2, 3, 4, 5, 6]), ([0, 1, 5, 7, 10], [2, 3, 4, 6, 11]), ([0, 1, 7, 11], [2, 3, 4, 5, 6]), ([0, 1, 7, 12], [2, 3, 4, 5, 6]), ([0, 1, 2, 7], [3, 4, 5, 6]), ([0, 1, 7], [2, 3, 4, 5, 12]), ([0, 1, 4, 7], [2, 3, 5, 10, 12]), ([0, 1, 5, 8], [2, 3, 4, 6, 7, 11]), ([0, 1, 8], [2, 3, 4, 5, 6, 7]), ([0, 1, 7, 9], [2, 3, 4, 5, 12]), ([0, 1, 5, 8, 10], [2, 3, 4, 6, 7, 11]), ([0, 1, 7, 11], [2, 3, 4, 5, 12]), ([0, 1, 8, 12], [2, 3, 4, 5, 6, 7]), ([0, 1, 2, 7], [3, 4, 5, 6, 8]), ([0, 1, 2, 7], [3, 4, 5, 6, 9]), ([0, 1, 2, 7], [3, 4, 5, 6, 10]), ([0, 1, 2, 7], [3, 4, 5, 6, 11]), ([0, 1, 2, 7], [3, 4, 5, 6, 12]), ([0, 2, 4, 6, 7, 9, 11], [1, 3, 5, 10]), ([0, 1, 7], [2, 3, 4, 5]), ([0, 1, 4, 7], [2, 3, 5, 10]), ([0, 1, 5, 7, 12], [2, 3, 4, 6, 11]), ([0, 1, 5, 8, 12], [2, 3, 4, 6, 7, 11]), ([0, 1, 6, 7], [2, 3, 4, 5]), ([0, 1, 8], [2, 3, 4, 5]), ([0, 1, 7, 9], [2, 3, 4, 5]), ([0, 1, 5, 7, 10, 12], [2, 3, 4, 6, 11]), ([0, 1, 5, 8, 10, 12], [2, 3, 4, 6, 7, 11]), ([0, 1, 7, 11], [2, 3, 4, 5]), ([0, 1, 7, 12], [2, 3, 4, 5]), ([0, 1, 2, 7], [3, 4, 5]), ([0, 2, 4, 6, 8, 9, 11], [1, 3, 5, 7, 10]), ([0, 1, 2, 7], [3, 4, 5, 8]), ([0, 1, 2, 7], [3, 4, 5, 9]), ([0, 1, 2, 7], [3, 4, 5, 10]), ([0, 1, 2, 7], [3, 4, 5, 11]), ([0, 4, 6, 8, 11], [1, 2, 3, 5, 10, 12]), ([0, 5, 6, 8], [1, 2, 3, 4]), ([0, 6, 8], [1, 2, 3, 4]), ([0, 7, 8], [1, 2, 3, 4]), ([0, 4, 6, 8, 9, 11], [1, 2, 3, 5, 10, 12]), ([0, 5, 6, 8, 10], [1, 2, 3, 4]), ([0, 6, 8, 11], [1, 2, 3, 4]), ([0, 8, 12], [1, 2, 3, 4]), ([0, 1, 2, 7], [3, 4, 5, 12]), ([0, 2, 4, 6, 8, 9, 11], [1, 3, 5, 7, 10, 12]), ([0, 2, 4, 6, 7, 9, 11], [1, 3, 5, 8, 10, 12]), ([0, 1, 2, 7], [3, 4, 5, 9, 12]), ([0, 1, 2, 7], [3, 4, 5, 10, 12]), ([0, 1, 2, 7], [3, 4, 5, 11, 12]), ([0, 2, 4, 6, 7, 11], [1, 3, 5, 10, 12]), ([0, 1, 2, 4, 7], [3, 5, 6, 10]), ([0, 1, 2, 7, 9], [3, 4, 5, 6]), ([0, 1, 2, 4, 7], [3, 5, 6, 8, 10]), ([0, 1, 2, 4, 7], [3, 5, 6, 9, 10]), ([0, 1, 2, 4, 7], [3, 5, 6, 10, 11]), ([0, 1, 2, 4, 7], [3, 5, 6, 10, 12]), ([0, 2, 4, 6, 7, 11], [1, 3, 5, 10]), ([0, 1, 5, 7, 12], [3, 4, 6, 11]), ([0, 1, 2, 4, 7], [3, 5, 10]), ([0, 1, 2, 7, 9], [3, 4, 5]), ([0, 2, 4, 6, 8, 11], [1, 3, 5, 7, 10]), ([0, 1, 2, 4, 7], [3, 5, 8, 10]), ([0, 1, 2, 4, 7], [3, 5, 9, 10]), ([0, 1, 2, 4, 7], [3, 5, 10, 11]), ([0, 4, 6, 8, 11], [2, 3, 5, 10, 12]), ([0, 4, 6, 8, 9, 11], [2, 3, 5, 10, 12]), ([0, 1, 2, 4, 7], [3, 5, 10, 12]), ([0, 1, 2, 7, 9], [3, 4, 5, 12]), ([0, 2, 4, 6, 8, 11], [1, 3, 5, 7, 10, 12]), ([0, 2, 4, 6, 7, 11], [1, 3, 5, 8, 10, 12]), ([0, 1, 2, 4, 7], [3, 5, 9, 10, 12]), ([0, 1, 2, 4, 7], [3, 5, 10, 11, 12]), ([0, 2, 5, 6, 7], [1, 3, 4]), ([0, 2, 6, 7], [1, 3, 4]), ([0, 2, 8], [1, 3, 4]), ([0, 2, 5, 6, 7, 10], [1, 3, 4]), ([0, 2, 6, 7, 11], [1, 3, 4]), ([0, 2, 7, 12], [1, 3, 4]), ([0, 1, 2, 7, 9], [3, 4]), ([0, 2, 7], [1, 3, 4, 5, 6]), ([0, 2, 4, 6, 7, 9], [1, 3, 5, 10, 12]), ([0, 8], [1, 2, 3, 4, 5, 6]), ([0, 1, 4, 6, 7], [2, 3, 5, 10, 12]), ([0, 1, 5, 7], [2, 3, 4, 6]), ([0, 1, 5, 7, 10], [2, 3, 4, 6]), ([0, 1, 5, 8], [2, 3, 4, 6, 7]), ([0, 1, 5, 8, 10], [2, 3, 4, 6, 7]), ([0, 2, 4, 6, 7, 9], [1, 3, 5, 10]), ([0, 1, 4, 6, 7], [2, 3, 5, 10]), ([0, 1, 5, 7, 12], [2, 3, 4, 6]), ([0, 1, 5, 8, 12], [2, 3, 4, 6, 7]), ([0, 1, 5, 7, 10, 12], [2, 3, 4, 6]), ([0, 1, 5, 8, 10, 12], [2, 3, 4, 6, 7]), ([0, 2, 4, 6, 8, 9], [1, 3, 5, 7, 10]), ([0, 4, 6, 8], [1, 2, 3, 5, 10, 12]), ([0, 5, 6, 8], [1, 2, 3, 4, 11]), ([0, 6, 8], [1, 2, 3, 4, 5, 12]), ([0, 7, 8], [1, 2, 3, 4, 5, 6]), ([0, 4, 6, 8, 9], [1, 2, 3, 5, 10, 12]), ([0, 5, 6, 8, 10], [1, 2, 3, 4, 11]), ([0, 6, 8, 11], [1, 2, 3, 4, 5, 12]), ([0, 8, 12], [1, 2, 3, 4, 5, 6]), ([0, 2, 4, 6, 8, 9], [1, 3, 5, 7, 10, 12]), ([0, 2, 4, 6, 7, 9], [1, 3, 5, 8, 10, 12]), ([0, 2, 4, 6, 7], [1, 3, 5, 10, 12]), ([0, 1, 2, 7, 9], [3, 4, 5, 6, 8]), ([0, 1, 2, 4, 7, 11], [3, 5, 6, 9, 10]), ([0, 1, 2, 7, 9], [3, 4, 5, 6, 10]), ([0, 1, 2, 7, 9], [3, 4, 5, 6, 11]), ([0, 1, 2, 7, 9], [3, 4, 5, 6, 12]), ([0, 2, 4, 6, 7], [1, 3, 5, 10]), ([0, 1, 5, 7, 12], [3, 4, 6]), ([0, 1, 5, 7, 12], [3, 4, 6, 9]), ([0, 1, 5, 7, 12], [3, 4, 6, 10]), ([0, 1, 5, 7, 10, 12], [3, 4, 6, 9]), ([0, 2, 4, 6, 7], [3, 5, 10]), ([0, 2, 4, 6, 8], [1, 3, 5, 7, 10]), ([0, 1, 2, 7, 9], [3, 4, 5, 8]), ([0, 2, 4, 6, 7], [1, 3, 5, 9, 10]), ([0, 1, 2, 7, 9], [3, 4, 5, 11]), ([0, 4, 6, 8], [2, 3, 5, 10, 12]), ([0, 6, 8], [2, 3, 4, 5, 12]), ([0, 4, 6, 8, 9], [2, 3, 5, 10, 12]), ([0, 6, 8, 11], [2, 3, 4, 5, 12]), ([0, 2, 4, 6, 7], [3, 5, 10, 12]), ([0, 2, 4, 6, 8], [1, 3, 5, 7, 10, 12]), ([0, 2, 4, 6, 7], [1, 3, 5, 8, 10, 12]), ([0, 2, 4, 6, 7], [1, 3, 5, 9, 10, 12]), ([0, 1, 2, 7, 9], [3, 4, 5, 11, 12]), ([0, 2, 5, 6, 7], [1, 3, 4, 11]), ([0, 2, 6, 7], [1, 3, 4, 11]), ([0, 2, 8], [1, 3, 4, 5, 6]), ([0, 2, 5, 6, 7, 10], [1, 3, 4, 11]), ([0, 2, 5, 7, 11, 12], [1, 3, 4, 6]), ([0, 2, 7, 12], [1, 3, 4, 5, 6]), ([0, 2, 4, 8, 9], [1, 3, 5, 6, 10]), ([0, 1, 2, 7, 9], [3, 4, 10]), ([0, 2, 4, 7, 9, 12], [1, 3, 5, 6, 10]), ([0, 1, 2, 7, 9], [3, 4, 11]), ([0, 2, 4, 8, 9, 11], [1, 3, 5, 6, 10]), ([0, 1, 2, 7, 9], [3, 4, 10, 11]), ([0, 2, 4, 7, 9, 11, 12], [1, 3, 5, 6, 10]), ([0, 2, 5, 7, 9, 12], [1, 3, 4, 6, 11]), ([0, 2, 6, 7, 9], [1, 3, 4, 11]), ([0, 2, 6, 7, 9], [3, 4, 11]), ([0, 2, 6, 8, 9], [1, 3, 4, 7, 11]), ([0, 2, 6, 7, 9], [1, 3, 4, 8, 11]), ([0, 2, 6, 7, 9], [3, 4, 10, 11]), ([0, 2, 8, 9], [1, 3, 4, 5, 6]), ([0, 2, 5, 7, 9, 10, 12], [1, 3, 4, 6, 11]), ([0, 2, 6, 7, 9, 11], [1, 3, 4]), ([0, 2, 6, 7, 9, 11], [3, 4]), ([0, 2, 5, 7, 9, 11, 12], [1, 3, 4, 6]), ([0, 2, 6, 7, 9, 11], [3, 4, 10]), ([0, 2, 7, 9, 12], [1, 3, 4, 5, 6])]

def TOKS : List ℕ := [19, 0, 23, 2, 9, 4, 5, 6, 25, 8, 17, 10, 11, 13, 3, 12, 14, 16, 18, 12, 20, 22, 24, 26, 28, 30, 30, 30, 3, 32, 34, 36, 18, 32, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 3, 60, 62, 13, 64, 30, 30, 30, 66, 48, 50, 52, 54, 56, 68, 60, 70, 72, 13, 74, 30, 30, 30, 76, 48, 50, 52, 54, 56, 78, 80, 82, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 110, 110, 112, 114, 116, 118, 120, 25, 122, 17, 10, 11, 13, 3, 12, 14, 16, 18, 12, 20, 22, 24, 26, 28, 124, 126, 124, 3, 32, 34, 36, 18, 32, 38, 40, 42, 44, 46, 128, 130, 124, 132, 134, 136, 3, 60, 62, 13, 64, 124, 126, 124, 66, 128, 130, 124, 138, 134, 68, 60, 70, 72, 13, 74, 124, 126, 124, 76, 128, 130, 124, 132, 134, 78, 80, 140, 142, 144, 146, 148, 140, 150, 152, 96, 98, 100, 154, 104, 106, 108, 156, 158, 156, 160, 162, 164, 156, 166, 168, 170, 6, 172, 174, 176, 178, 4, 180, 5, 182, 25, 184, 17, 186, 11, 13, 3, 12, 188, 190, 18, 12, 20, 22, 192, 26, 28, 30, 30, 30, 3, 32, 188, 194, 18, 32, 38, 40, 196, 44, 46, 48, 50, 52, 54, 56, 198, 3, 60, 200, 13, 202, 30, 30, 30, 204, 48, 50, 52, 54, 56, 68, 60, 70, 72, 13, 206, 30, 30, 30, 208, 48, 50, 52, 54, 56, 78, 80, 82, 82, 210, 86, 88, 90, 92, 212, 214, 216, 218, 220, 222, 224, 226, 110, 110, 110, 228, 230, 116, 118, 120, 25, 232, 17, 186, 11, 13, 3, 12, 188, 190, 18, 12, 20, 22, 192, 26, 28, 126, 126, 126, 3, 32, 188, 194, 18, 32, 38, 40, 196, 44, 46, 234, 236, 238, 240, 242, 244, 3, 60, 200, 13, 202, 246, 246, 126, 204, 234, 248, 250, 138, 242, 68, 60, 70, 72, 13, 206, 126, 126, 126, 208, 234, 252, 238, 240, 242, 78, 80, 254, 142, 256, 258, 260, 254, 262, 264, 214, 266, 218, 268, 222, 270, 226, 272, 158, 272, 274, 276, 278, 272, 280, 282, 284, 182, 286, 288, 290, 292, 4, 294, 4, 296, 298, 2, 300, 300, 2, 302, 2, 304, 306, 0, 308, 23, 2, 310, 2, 312, 312, 314, 316, 2, 318, 306, 0, 320, 322, 9, 4, 324, 4, 326, 328, 4, 294, 4, 330, 298, 332]

def adjP (ex : List (ℕ × ℕ)) (a b : ℕ) : Prop := b ∈ NN.getD a [] ∨ (a, b) ∈ ex

instance (ex : List (ℕ × ℕ)) (a b : ℕ) : Decidable (adjP ex a b) := by unfold adjP; infer_instance

def leafOK (ex : List (ℕ × ℕ)) (A B : List ℕ) : Prop :=
  0 ∈ A ∧ 3 ∈ B ∧ (∀ a ∈ A, a < 13 ∧ a ∉ B) ∧ (∀ a ∈ B, a < 13) ∧
    (∀ a ∈ A, ∃ b ∈ A, adjP ex a b) ∧ (∀ a ∈ B, ∃ b ∈ B, adjP ex a b)

instance (ex : List (ℕ × ℕ)) (A B : List ℕ) : Decidable (leafOK ex A B) := by
  unfold leafOK; infer_instance

def ws (v : ℕ) : List ℕ := (List.range 13).filter (fun w => w != v && !decide (w ∈ NN.getD v []))

def go : ℕ → List (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, ex, t :: ts =>
    if t % 2 = 0 then
      (if leafOK ex (TAB.getD (t / 2) ([], [])).1 (TAB.getD (t / 2) ([], [])).2 then some ts else none)
    else if t / 2 < 13 ∧ (NN.getD (t / 2) []).toFinset.card ≤ 2 then
      (ws (t / 2)).foldl (fun acc w => match acc with
        | none => none
        | some r => go fuel ((t / 2, w) :: ex) r) (some ts)
    else none

def Win (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Hyp (M : List (List ℕ)) (e : ℕ → ℕ) : Prop :=
  (∀ v : ℕ, v < 13 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
  (∀ v : ℕ, v < 13 → e v < 13 ∧ e v ≠ v ∧ e v ∈ M.getD v [] ∧
      ((NN.getD v []).toFinset.card ≤ 2 → e v ∉ NN.getD v []))

def Agree (e : ℕ → ℕ) (ex : List (ℕ × ℕ)) : Prop := ∀ p ∈ ex, e p.1 = p.2

def Good (ex : List (ℕ × ℕ)) : Prop := ∀ M e, Hyp M e → Agree e ex → Win M

theorem walk {P : ℕ → Prop} {R : ℕ → ℕ → Prop} {a0 : ℕ} (h0 : P a0)
    (h : ∀ a, P a → ∃ b, P b ∧ R a b) : ∃ p : ℕ → ℕ, p 0 = a0 ∧ ∀ i, P (p i) ∧ R (p i) (p (i + 1)) := by
  classical
  choose! f hfP hfR using h
  have hP : ∀ i, P (f^[i] a0) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => rw [Function.iterate_succ_apply']; exact hfP _ ih
  refine ⟨fun i => f^[i] a0, rfl, fun i => ⟨hP i, ?_⟩⟩
  show R (f^[i] a0) (f^[i + 1] a0)
  rw [Function.iterate_succ_apply']
  exact hfR _ (hP i)

theorem leaf_good (ex : List (ℕ × ℕ)) (A B : List ℕ) (h : leafOK ex A B) : Good ex := by
  intro M e hH hAg
  obtain ⟨h0, h8, hA, hB, hAt, hBt⟩ := h
  have arc : ∀ a b, a < 13 → adjP ex a b → b ∈ M.getD a [] := by
    intro a b ha hab
    rcases hab with hn | hx
    · exact hH.1 a ha b hn
    · have := hAg (a, b) hx
      simp only at this
      rw [← this]
      exact (hH.2 a ha).2.2.1
  have hAw : ∀ a, a ∈ A → ∃ b, b ∈ A ∧ b ∈ M.getD a [] := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hAt a ha
    exact ⟨b, hb, arc a b (hA a ha).1 hab⟩
  have hBw : ∀ a, a ∈ B → ∃ b, b ∈ B ∧ b ∈ M.getD a [] := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hBt a ha
    exact ⟨b, hb, arc a b (hB a ha) hab⟩
  obtain ⟨p, hp0, hp⟩ := walk (P := fun a => a ∈ A) (R := fun a b => b ∈ M.getD a []) h0 hAw
  obtain ⟨q, hq0, hq⟩ := walk (P := fun a => a ∈ B) (R := fun a b => b ∈ M.getD a []) h8 hBw
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2, (hq i).2⟩, fun i j hij => ?_⟩
  have h1 : p i ∈ A := (hp i).1
  have h2 : q j ∈ B := (hq j).1
  rw [hij] at h1
  exact (hA _ h1).2 h2

theorem foldl_none (v : ℕ) (fuel : ℕ) (ex : List (ℕ × ℕ)) (l : List ℕ) :
    l.foldl (fun acc w => match acc with
        | none => none
        | some r => go fuel ((v, w) :: ex) r) none = none := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa using ih

theorem foldl_aux (v : ℕ) (fuel : ℕ) (ex : List (ℕ × ℕ))
    (ih : ∀ ex ts rest, go fuel ex ts = some rest → Good ex) :
    ∀ (l : List ℕ) (acc : Option (List ℕ)) (rest : List ℕ),
      l.foldl (fun acc w => match acc with
        | none => none
        | some r => go fuel ((v, w) :: ex) r) acc = some rest →
      ∀ w ∈ l, Good ((v, w) :: ex) := by
  intro l
  induction l with
  | nil => intro acc rest h w hw; simp at hw
  | cons a l ihl =>
    intro acc rest h w hw
    simp only [List.foldl_cons] at h
    cases acc with
    | none =>
      simp only [foldl_none] at h
      exact absurd h (by simp)
    | some r =>
      simp only at h
      cases hg : go fuel ((v, a) :: ex) r with
      | none =>
        rw [hg] at h
        simp only [foldl_none] at h
        exact absurd h (by simp)
      | some r' =>
        rw [hg] at h
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact ih _ _ _ hg
        · exact ihl _ rest h w hw'

theorem go_good : ∀ (fuel : ℕ) (ex : List (ℕ × ℕ)) (ts rest : List ℕ),
    go fuel ex ts = some rest → Good ex := by
  intro fuel
  induction fuel with
  | zero => intro ex ts rest h; simp [go] at h
  | succ fuel ih =>
    intro ex ts rest h
    cases ts with
    | nil => simp [go] at h
    | cons t ts =>
      simp only [go] at h
      by_cases h2 : t % 2 = 0
      · rw [if_pos h2] at h
        by_cases hl : leafOK ex (TAB.getD (t / 2) ([], [])).1 (TAB.getD (t / 2) ([], [])).2
        · exact leaf_good _ _ _ hl
        · rw [if_neg hl] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        by_cases h3 : t / 2 < 13 ∧ (NN.getD (t / 2) []).toFinset.card ≤ 2
        · rw [if_pos h3] at h
          have hall := foldl_aux (t / 2) fuel ex ih (ws (t / 2)) (some ts) rest h
          intro M e hH hAg
          have hv := hH.2 (t / 2) h3.1
          have hmem : e (t / 2) ∈ ws (t / 2) := by
            simp only [ws, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
              Bool.not_eq_true', decide_eq_false_iff_not]
            exact ⟨hv.1, hv.2.1, hv.2.2.2 h3.2⟩
          refine hall (e (t / 2)) hmem M e hH ?_
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp'
          · rfl
          · exact hAg p hp'
        · rw [if_neg h3] at h; simp at h

end PEqualNP.Outside.L_lib_29085_aux

open PEqualNP.Outside.L_lib_29085_aux in
theorem PEqualNP.Outside.L_lib_29085 : (let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 1], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M hlen hM
  have hex : ∀ v : ℕ, v < 13 → ∃ w, w ∈ M.getD v [] ∧
      ((NN.getD v []).toFinset.card ≤ 2 → w ∉ NN.getD v []) := by
    intro v hv
    obtain ⟨hsub, hlt, hcard⟩ := hM v hv
    by_cases hcn : (NN.getD v []).toFinset.card ≤ 2
    · have hlt2 : ((NN.getD v []).toFinset).card < ((M.getD v []).toFinset).card := by omega
      obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      exact ⟨w, List.mem_toFinset.1 hw, fun _ h => hw' (List.mem_toFinset.2 h)⟩
    · obtain ⟨w, hw⟩ : ((M.getD v []).toFinset).Nonempty := Finset.card_pos.1 (by omega)
      exact ⟨w, List.mem_toFinset.1 hw, fun h => absurd h hcn⟩
  choose! e he using hex
  have hH : Hyp M e := by
    refine ⟨fun v hv w hw => (hM v hv).1 w hw, fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := he v hv
    obtain ⟨h3, h4⟩ := (hM v hv).2.1 _ h1
    exact ⟨h3, h4, h1, h2⟩
  have hg : Good [] := go_good 15 [] TOKS [] (by decide +kernel)
  exact hg M e hH (by intro p hp; simp at hp)
