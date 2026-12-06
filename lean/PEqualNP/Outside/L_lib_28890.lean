import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28890_aux

def NN : List (List ℕ) := [[1, 6, 7], [3, 6], [3, 4], [4, 7], [5, 8], [0, 9], [2, 7], [2, 8], [2, 4, 9], [0, 2, 6, 7]]

def TAB : List (List ℕ × List ℕ) := [([0, 1, 3], [2, 4, 5, 9]), ([0, 4, 7, 8], [2, 3]), ([0, 1, 3, 5], [2, 4, 8]), ([0, 4, 7, 8], [2, 3, 6]), ([0, 7], [2, 3, 4, 5, 9]), ([0, 1, 3, 7], [2, 4, 5, 9]), ([0, 3, 7], [2, 4, 5, 9]), ([0, 4, 5, 7], [2, 3, 8]), ([0, 5, 7], [2, 3, 4, 8]), ([0, 6, 7], [2, 3, 4, 5, 9]), ([0, 7, 9], [2, 3, 4, 8]), ([0, 4, 7, 8], [2, 3, 9]), ([0, 4, 7, 8], [1, 2, 6]), ([0, 4, 7, 8], [2, 5, 9]), ([0, 4, 7, 8], [2, 6]), ([0, 1, 3, 4, 5], [2, 7]), ([0, 1, 3, 4, 5], [2, 8]), ([0, 4, 7, 8], [2, 9])]

def TOKS : List ℕ := [5, 7, 0, 0, 2, 4, 6, 15, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]

def adjP (ex : List (ℕ × ℕ)) (a b : ℕ) : Prop := b ∈ NN.getD a [] ∨ (a, b) ∈ ex

instance (ex : List (ℕ × ℕ)) (a b : ℕ) : Decidable (adjP ex a b) := by unfold adjP; infer_instance

def leafOK (ex : List (ℕ × ℕ)) (A B : List ℕ) : Prop :=
  0 ∈ A ∧ 2 ∈ B ∧ (∀ a ∈ A, a < 10 ∧ a ∉ B) ∧ (∀ a ∈ B, a < 10) ∧
    (∀ a ∈ A, ∃ b ∈ A, adjP ex a b) ∧ (∀ a ∈ B, ∃ b ∈ B, adjP ex a b)

instance (ex : List (ℕ × ℕ)) (A B : List ℕ) : Decidable (leafOK ex A B) := by
  unfold leafOK; infer_instance

def ws (v : ℕ) : List ℕ := (List.range 10).filter (fun w => w != v && !decide (w ∈ NN.getD v []))

def go : ℕ → List (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, ex, t :: ts =>
    if t % 2 = 0 then
      (if leafOK ex (TAB.getD (t / 2) ([], [])).1 (TAB.getD (t / 2) ([], [])).2 then some ts else none)
    else if t / 2 < 10 ∧ (NN.getD (t / 2) []).toFinset.card ≤ 2 then
      (ws (t / 2)).foldl (fun acc w => match acc with
        | none => none
        | some r => go fuel ((t / 2, w) :: ex) r) (some ts)
    else none

def Win (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Hyp (M : List (List ℕ)) (e : ℕ → ℕ) : Prop :=
  (∀ v : ℕ, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
  (∀ v : ℕ, v < 10 → e v < 10 ∧ e v ≠ v ∧ e v ∈ M.getD v [] ∧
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
  have arc : ∀ a b, a < 10 → adjP ex a b → b ∈ M.getD a [] := by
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
        by_cases h3 : t / 2 < 10 ∧ (NN.getD (t / 2) []).toFinset.card ≤ 2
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

end PEqualNP.Outside.L_lib_28890_aux

open PEqualNP.Outside.L_lib_28890_aux in
theorem PEqualNP.Outside.L_lib_28890 : (let N : List (List ℕ) := [[1, 6, 7], [3, 6], [3, 4], [4, 7], [5, 8], [0, 9], [2, 7], [2, 8], [2, 4, 9], [0, 2, 6, 7]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M hlen hM
  have hex : ∀ v : ℕ, v < 10 → ∃ w, w ∈ M.getD v [] ∧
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
  have hg : Good [] := go_good 12 [] TOKS [] (by decide +kernel)
  exact hg M e hH (by intro p hp; simp at hp)
