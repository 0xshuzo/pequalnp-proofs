import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29979_aux

def NN : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [5, 11], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]

set_option maxRecDepth 100000 in
def TAB : List (List ℕ × List ℕ) := [([1, 2, 4, 6, 11], [0, 7, 8, 12]), ([1, 2, 4, 6, 11], [0, 3, 5, 7, 8, 10, 12]), ([1, 3, 4, 6, 9, 11], [0, 2, 7, 12]), ([1, 2, 6, 11], [0, 4, 5, 7, 8, 12]), ([1, 3, 4, 6, 9, 11], [0, 2, 5, 7, 12]), ([1, 2, 6, 7, 11], [0, 4, 5, 8, 12]), ([1, 3, 4, 6, 9, 11], [0, 2, 7, 8, 12]), ([1, 2, 6, 9, 11], [0, 4, 5, 7, 8, 12]), ([1, 3, 4, 6, 9, 11], [0, 2, 5, 7, 10, 12]), ([1, 2, 4, 6, 11], [0, 5, 7, 8, 12]), ([0, 2, 4, 7, 11], [1, 3, 5, 6, 9, 10, 12]), ([1, 2, 4, 11], [0, 6, 7, 8, 12]), ([3, 4, 11], [0, 6, 7, 8, 12]), ([1, 2, 4, 7, 11], [0, 6, 8, 12]), ([0, 2, 4, 8, 11], [1, 3, 5, 6, 9, 10, 12]), ([2, 4, 9, 11], [0, 6, 7, 8, 12]), ([4, 10, 11], [0, 6, 7, 8, 12]), ([0, 6, 8, 11], [1, 2, 3, 4, 5, 12]), ([0, 6, 8, 11], [2, 3, 4, 5, 12]), ([0, 6, 8, 11], [3, 4, 5, 12]), ([0, 6, 8, 11], [4, 5, 12]), ([0, 6, 8, 11], [5, 12]), ([0, 6, 8, 11], [1, 2, 3, 4, 5, 7, 12]), ([0, 2, 4, 6, 7, 11], [1, 3, 5, 8, 9, 10, 12]), ([1, 2, 4, 6, 11], [3, 5, 9, 10, 12]), ([1, 2, 4, 6, 11], [5, 10, 12]), ([2, 4, 6, 11], [0, 1, 7, 9, 12]), ([3, 4, 6, 11], [0, 1, 7, 9, 12]), ([5, 6, 10, 11], [0, 1, 7, 9, 12]), ([2, 4, 6, 7, 11], [0, 1, 8, 9, 12]), ([0, 2, 4, 5, 7, 11], [6, 8, 12]), ([2, 4, 6, 9, 11], [0, 1, 7, 12]), ([2, 4, 6, 9, 11], [0, 1, 3, 7, 10, 12]), ([1, 4, 6, 11], [0, 2, 3, 7, 10, 12]), ([1, 5, 6, 11], [0, 2, 3, 7, 10, 12]), ([0, 2, 4, 5, 7, 11], [1, 6, 12]), ([0, 2, 4, 5, 7, 11], [1, 6, 8, 12]), ([2, 4, 6, 9, 11], [0, 1, 7, 10, 12]), ([1, 6, 11], [0, 2, 3, 4, 5, 7, 12]), ([4, 6, 10, 11], [0, 1, 7, 9, 12]), ([0, 2, 4, 5, 7, 11], [6, 12]), ([0, 2, 4, 5, 7, 11], [1, 6, 9, 12]), ([1, 4, 6, 9, 11], [0, 2, 3, 7, 10, 12]), ([1, 5, 6, 9, 11], [0, 2, 3, 7, 10, 12]), ([0, 2, 4, 5, 8, 11], [1, 6, 7, 9, 12]), ([0, 2, 4, 5, 7, 11], [1, 6, 8, 9, 12]), ([1, 4, 6, 9, 10, 11], [0, 2, 3, 7, 12]), ([0, 2, 4, 5, 7, 11], [1, 3, 6, 9, 12]), ([1, 4, 6, 9, 10, 11], [0, 2, 3, 5, 7, 12]), ([0, 2, 4, 5, 7, 11], [1, 3, 6, 8, 9, 12]), ([1, 3, 6, 9, 11], [0, 2, 4, 5, 7, 12]), ([1, 6, 9, 11], [0, 2, 3, 4, 5, 7, 12]), ([0, 2, 4, 5, 7, 11], [1, 3, 6, 9, 10, 12]), ([2, 4, 6, 9, 11], [0, 1, 3, 5, 7, 10, 12]), ([2, 4, 6, 9, 11], [0, 1, 5, 7, 10, 12]), ([0, 2, 4, 5, 8, 11], [1, 3, 6, 7, 9, 10, 12]), ([0, 2, 4, 5, 7, 11], [1, 3, 6, 8, 9, 10, 12]), ([1, 3, 6, 9, 10, 11], [0, 2, 4, 5, 7, 12]), ([1, 2, 4, 5, 11], [0, 6, 7, 8, 12]), ([2, 4, 5, 11], [0, 6, 7, 8, 12]), ([3, 4, 5, 11], [0, 6, 7, 8, 12]), ([4, 5, 11], [0, 6, 7, 8, 12]), ([2, 4, 5, 7, 11], [0, 6, 8, 12]), ([2, 4, 5, 8, 11], [0, 1, 3, 7, 9, 10, 12]), ([2, 4, 5, 8, 11], [0, 1, 7, 9, 12]), ([0, 2, 4, 5, 8, 11], [1, 6, 9, 12]), ([1, 5, 8, 9, 11], [0, 2, 3, 7, 10, 12]), ([2, 4, 5, 8, 11], [0, 1, 3, 7, 9, 12]), ([1, 4, 6, 9, 10, 11], [0, 2, 3, 5, 7, 8, 12]), ([0, 2, 4, 5, 8, 11], [1, 3, 6, 9, 12]), ([1, 3, 6, 8, 9, 11], [0, 2, 4, 5, 7, 12]), ([1, 3, 6, 9, 11], [0, 2, 4, 5, 7, 8, 12]), ([0, 2, 4, 5, 8, 11], [1, 3, 6, 9, 10, 12]), ([1, 3, 6, 8, 9, 10, 11], [0, 2, 4, 5, 7, 12]), ([1, 3, 6, 9, 10, 11], [0, 2, 4, 5, 7, 8, 12]), ([2, 4, 5, 9, 11], [0, 6, 7, 8, 12]), ([5, 10, 11], [0, 6, 7, 8, 12]), ([5, 11], [0, 6, 7, 8, 12]), ([1, 2, 4, 6, 11], [0, 3, 5, 7, 8, 9, 10, 12]), ([1, 2, 4, 6, 11], [0, 5, 7, 8, 10, 12]), ([0, 8, 11], [1, 2, 3, 4, 5, 6, 12]), ([2, 4, 6, 11], [0, 1, 3, 7, 9, 10, 12]), ([1, 2, 4, 11], [3, 5, 6, 10, 12]), ([4, 6, 11], [0, 1, 2, 3, 7, 10, 12]), ([1, 2, 4, 11], [5, 6, 12]), ([2, 4, 6, 7, 11], [0, 1, 3, 8, 9, 10, 12]), ([6, 8, 11], [0, 1, 2, 3, 4, 5, 7, 12]), ([1, 2, 4, 11], [3, 5, 6, 9, 10, 12]), ([1, 2, 4, 11], [5, 6, 10, 12]), ([6, 11], [0, 1, 2, 3, 4, 5, 7, 12]), ([1, 2, 4, 11], [6, 12]), ([2, 4, 11], [0, 1, 3, 7, 9, 10, 12]), ([0, 3, 8, 10, 11], [1, 2, 4, 5, 6, 12]), ([4, 11], [0, 1, 2, 3, 7, 10, 12]), ([7, 8, 11], [1, 2, 3, 4, 5, 6, 12]), ([0, 3, 8, 9, 10, 11], [1, 2, 4, 5, 6, 12]), ([0, 8, 10, 11], [1, 2, 3, 4, 5, 6, 12]), ([2, 4, 6, 8, 11], [0, 1, 7, 9, 12]), ([2, 4, 6, 9, 11], [0, 1, 7, 8, 12]), ([0, 5, 8, 11], [6, 12]), ([1, 2, 4, 5, 11], [6, 12]), ([3, 4, 5, 9, 11], [6, 12]), ([5, 7, 8, 11], [6, 12]), ([2, 4, 5, 9, 11], [6, 12]), ([0, 5, 8, 10, 11], [6, 12]), ([1, 6, 7, 9, 11], [0, 2, 3, 4, 5, 8, 12]), ([1, 6, 8, 9, 11], [0, 2, 3, 4, 5, 7, 12]), ([0, 5, 8, 11], [1, 6, 9, 12]), ([2, 3, 4, 6, 11], [0, 1, 7, 9, 12]), ([2, 3, 4, 6, 7, 11], [0, 1, 8, 9, 12]), ([3, 4, 6, 8, 11], [0, 1, 7, 9, 12]), ([1, 2, 4, 5, 11], [6, 9, 12]), ([2, 3, 4, 5, 11], [0, 1, 7, 9, 12]), ([3, 4, 5, 11], [0, 1, 7, 9, 12]), ([5, 7, 8, 11], [1, 6, 9, 12]), ([2, 4, 5, 9, 11], [0, 1, 7, 12]), ([2, 4, 5, 9, 11], [0, 1, 3, 7, 10, 12]), ([2, 4, 5, 9, 11], [0, 1, 7, 8, 12]), ([2, 4, 5, 9, 11], [0, 1, 7, 10, 12]), ([5, 10, 11], [0, 1, 7, 9, 12]), ([0, 5, 8, 11], [1, 2, 3, 6, 10, 12]), ([1, 4, 5, 11], [0, 2, 3, 7, 10, 12]), ([1, 5, 11], [0, 2, 3, 7, 10, 12]), ([1, 5, 8, 11], [0, 2, 3, 7, 10, 12]), ([2, 4, 5, 11], [0, 1, 7, 9, 12]), ([2, 4, 5, 7, 11], [0, 1, 8, 9, 12]), ([5, 8, 10, 11], [0, 1, 7, 9, 12]), ([0, 5, 8, 9, 11], [1, 2, 3, 6, 10, 12]), ([0, 5, 8, 10, 11], [1, 6, 9, 12]), ([5, 7, 8, 10, 11], [1, 6, 9, 12]), ([1, 3, 6, 7, 9, 10, 11], [0, 2, 4, 5, 8, 12]), ([1, 2, 4, 5, 11], [3, 6, 10, 12]), ([1, 2, 4, 5, 11], [3, 6, 9, 10, 12]), ([1, 2, 4, 5, 11], [6, 10, 12]), ([1, 4, 6, 9, 11], [0, 2, 3, 5, 7, 10, 12]), ([1, 2, 3, 4, 5, 11], [6, 9, 12]), ([1, 4, 5, 6, 11], [0, 2, 3, 7, 10, 12])]

set_option maxRecDepth 100000 in
def TOKS : List ℕ := [17, 0, 2, 5, 4, 6, 8, 6, 10, 12, 14, 16, 6, 4, 18, 23, 20, 22, 22, 24, 24, 26, 28, 30, 32, 25, 34, 36, 38, 40, 42, 44, 46, 48, 50, 11, 21, 19, 13, 52, 54, 52, 56, 58, 60, 3, 62, 64, 66, 68, 70, 62, 72, 74, 76, 70, 78, 52, 80, 82, 84, 86, 82, 88, 90, 7, 92, 94, 92, 96, 94, 92, 98, 94, 100, 94, 102, 82, 104, 19, 13, 52, 54, 52, 56, 58, 60, 3, 62, 106, 66, 68, 70, 62, 72, 108, 76, 70, 78, 52, 80, 82, 84, 86, 82, 88, 90, 7, 92, 94, 92, 96, 94, 92, 98, 94, 100, 94, 102, 82, 104, 104, 110, 112, 104, 114, 104, 116, 118, 120, 122, 124, 21, 126, 126, 19, 128, 128, 84, 86, 130, 128, 132, 7, 134, 134, 92, 136, 138, 134, 140, 134, 142, 134, 84, 128, 126, 144, 126, 146, 126, 148, 126, 150, 152, 154, 0, 156, 158, 25, 34, 36, 38, 40, 42, 44, 46, 48, 50, 21, 23, 160, 13, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 160, 190, 192, 19, 13, 52, 54, 52, 56, 58, 194, 3, 62, 64, 66, 68, 76, 62, 196, 74, 76, 62, 78, 52, 11, 198, 200, 200, 202, 200, 204, 198, 206, 208, 198, 102, 84, 86, 102, 210, 212, 7, 92, 100, 92, 96, 100, 92, 140, 100, 100, 92, 102, 11, 214, 13, 216, 54, 54, 56, 218, 220, 222, 78, 54, 200, 224, 226, 226, 228, 214, 3, 230, 232, 66, 68, 66, 230, 234, 236, 66, 230, 238, 214, 114, 19, 11, 240, 13, 52, 54, 52, 56, 58, 194, 3, 62, 106, 242, 244, 76, 62, 246, 108, 244, 62, 78, 52, 200, 248, 226, 248, 250, 252, 254, 238, 238, 102, 84, 86, 102, 210, 212, 7, 92, 100, 92, 96, 100, 92, 140, 100, 100, 92, 102, 11, 256, 13, 216, 54, 54, 56, 218, 220, 222, 78, 54, 200, 248, 226, 248, 258, 252, 13, 216, 54, 54, 56, 218, 220, 3, 230, 106, 66, 68, 66, 230, 234, 108, 66, 230, 78, 54, 206, 238, 238, 114, 114, 260, 146, 114, 114, 19, 11, 240, 13, 52, 262, 52, 56, 58, 194, 264, 266, 52, 200, 248, 226, 248, 250, 252, 254, 238, 238, 102, 268, 86, 102, 210, 212, 7, 92, 100, 92, 96, 100, 92, 140, 100, 100, 92, 102, 11, 256, 13, 216, 262, 54, 56, 218, 220, 270, 266, 54, 200, 224, 226, 226, 258, 252, 3, 230, 232, 272, 68, 68, 230, 234, 236, 68, 230, 238, 238, 0]

def adjP (ex : List (ℕ × ℕ)) (a b : ℕ) : Prop := b ∈ NN.getD a [] ∨ (a, b) ∈ ex

instance (ex : List (ℕ × ℕ)) (a b : ℕ) : Decidable (adjP ex a b) := by unfold adjP; infer_instance

def leafOK (ex : List (ℕ × ℕ)) (A B : List ℕ) : Prop :=
  11 ∈ A ∧ 12 ∈ B ∧ (∀ a ∈ A, a < 13 ∧ a ∉ B) ∧ (∀ a ∈ B, a < 13) ∧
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
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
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

set_option maxHeartbeats 4000000 in
theorem main_good : Good [] := go_good 15 [] TOKS [] (by decide +kernel)

end PEqualNP.Outside.L_lib_29979_aux

open PEqualNP.Outside.L_lib_29979_aux in
theorem PEqualNP.Outside.L_lib_29979 : (let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [5, 11], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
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
  have hg : Good [] := main_good
  exact hg M e hH (by intro p hp; simp at hp)
