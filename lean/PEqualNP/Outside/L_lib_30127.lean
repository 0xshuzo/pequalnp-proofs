import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30127

def N0 : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]

def memB (xs : List ℕ) (v : ℕ) : Bool := xs.any (fun x => x == v)

theorem memB_iff (xs : List ℕ) (v : ℕ) : memB xs v = true ↔ v ∈ xs := by
  unfold memB
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨v, h, rfl⟩

def closedB (E : List (ℕ × List ℕ)) (S : List ℕ) : Bool :=
  S.all (fun x => decide (x < 14) && ((N0.getD x []).any (fun y => memB S y) ||
    E.any (fun e => e.1 == x && e.2.all (fun y => memB S y))))

def cands (v : ℕ) : List ℕ :=
  (List.range 14).filter (fun w => w != v && !memB (N0.getD v []) w)

inductive T where
  | leaf (P Q : List ℕ) : T
  | node (v : ℕ) (kids : T) : T
  | nil : T
  | cons (C : List ℕ) (k rest : T) : T

def leafB (E : List (ℕ × List ℕ)) (P Q : List ℕ) : Bool :=
  memB P 1 && memB Q 7 && closedB E P && closedB E Q && P.all (fun x => !memB Q x)

def chk : T → Bool → List (ℕ × List ℕ) → ℕ → List ℕ → Bool
  | .leaf P Q, false, E, _, _ => leafB E P Q
  | .node v kids, false, E, _, _ => decide (v < 14) && decide ((N0.getD v []).length ≤ 2) && chk kids true E v (cands v)
  | .nil, true, _, _, [] => true
  | .cons C k rest, true, E, v, cs => chk k false ((v, C) :: E) 0 [] && chk rest true E v (cs.filter (fun w => !memB C w))
  | _, _, _, _, _ => false

def refTree : T := .node 11 (.cons [1, 3, 6, 9, 10, 12, 13] (.leaf [1, 3, 6, 9, 10, 11, 12, 13] [0, 2, 4, 5, 7, 8]) (.cons [8] (.leaf [1, 3, 6, 8, 10, 11, 12, 13] [0, 2, 4, 5, 7, 9]) (.cons [0] (.node 5 (.cons [1, 3, 9, 10, 11, 13] (.leaf [1, 3, 5, 9, 10, 11, 13] [0, 2, 4, 6, 7, 8, 12]) (.cons [2, 4, 7, 12] (.leaf [0, 1, 3, 6, 8, 10, 11, 13] [2, 4, 5, 7, 9, 12]) (.cons [8] (.leaf [1, 3, 5, 8, 10, 11, 13] [0, 2, 4, 6, 7, 9, 12]) .nil)))) (.cons [2] (.node 9 (.cons [0, 4, 5, 6, 7, 8, 12, 13] (.leaf [1, 2, 3, 10, 11] [0, 4, 5, 6, 7, 8, 9, 12, 13]) (.cons [3, 10, 11] (.leaf [1, 2, 4, 6, 12, 13] [0, 3, 5, 7, 8, 9, 10, 11]) .nil))) (.cons [7] (.node 10 (.cons [0, 1, 4, 5, 6, 8, 12, 13] (.leaf [0, 1, 4, 5, 6, 8, 10, 12, 13] [2, 3, 7, 9, 11]) (.cons [9] (.leaf [1, 6, 9, 10, 12, 13] [0, 2, 3, 4, 5, 7, 8, 11]) (.cons [7] (.node 1 (.cons [0, 4, 5, 6, 8, 12, 13] (.leaf [0, 1, 4, 5, 6, 8, 12, 13] [2, 3, 7, 9, 10, 11]) (.cons [9] (.leaf [1, 6, 9, 12, 13] [0, 2, 3, 4, 5, 7, 8, 10, 11]) (.cons [3, 11] (.node 3 (.cons [1, 6, 9, 10, 12, 13] (.leaf [1, 3, 6, 9, 10, 12, 13] [0, 2, 4, 5, 7, 8, 11]) (.cons [8] (.leaf [1, 3, 6, 8, 10, 12, 13] [0, 2, 4, 5, 7, 9, 11]) (.cons [0] (.node 5 (.cons [1, 3, 9, 10, 11, 13] (.leaf [1, 3, 5, 9, 10, 11, 13] [0, 2, 4, 6, 7, 8, 12]) (.cons [2, 4, 7, 12] (.leaf [0, 1, 3, 6, 8, 10, 13] [2, 4, 5, 7, 9, 11, 12]) (.cons [8] (.leaf [1, 3, 5, 8, 10, 11, 13] [0, 2, 4, 6, 7, 9, 12]) .nil)))) (.cons [2] (.node 9 (.cons [0, 4, 5, 6, 7, 8, 11, 12, 13] (.leaf [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9, 11, 12, 13]) (.cons [3] (.leaf [1, 2, 4, 6, 10, 12, 13] [0, 3, 5, 7, 8, 9, 11]) (.cons [10] (.leaf [1, 2, 3, 4, 5, 6, 11, 12, 13] [0, 7, 8, 9, 10]) .nil)))) (.cons [5] (.node 12 (.cons [0, 2, 4, 7, 8, 9, 10] (.leaf [1, 3, 5, 6, 11, 13] [0, 2, 4, 7, 8, 9, 10, 12]) (.cons [11] (.leaf [1, 3, 5, 6, 10, 13] [0, 2, 4, 7, 8, 9, 11, 12]) (.cons [1] (.node 9 (.cons [0, 3, 5, 6, 7, 8, 11, 13] (.leaf [1, 2, 4, 10, 12] [0, 3, 5, 6, 7, 8, 9, 11, 13]) (.cons [10] (.leaf [1, 2, 3, 4, 5, 6, 11, 12, 13] [0, 7, 8, 9, 10]) (.cons [4] (.node 2 (.cons [0, 5, 6, 7, 8, 9, 13] (.leaf [1, 3, 4, 10, 11, 12] [0, 2, 5, 6, 7, 8, 9, 13]) (.cons [1, 10, 12] (.leaf [1, 2, 6, 10, 12, 13] [0, 3, 4, 5, 7, 8, 9, 11]) (.cons [11] (.leaf [1, 3, 4, 5, 6, 10, 12, 13] [0, 2, 7, 8, 9, 11]) .nil)))) (.cons [12] (.node 4 (.cons [1, 2, 3, 6, 10, 11, 13] (.leaf [1, 2, 3, 4, 6, 10, 11, 13] [0, 5, 7, 8, 9, 12]) (.cons [0, 7, 8, 9] (.leaf [1, 3, 5, 6, 10, 11, 12, 13] [0, 2, 4, 7, 8, 9]) .nil))) .nil))))) (.cons [3] (.node 9 (.cons [0, 3, 5, 7, 8, 11] (.leaf [1, 2, 4, 6, 10, 12, 13] [0, 3, 5, 7, 8, 9, 11]) (.cons [6, 13] (.leaf [1, 2, 3, 4, 10, 11, 12] [0, 5, 6, 7, 8, 9, 13]) (.cons [10] (.leaf [1, 2, 3, 4, 5, 6, 11, 12, 13] [0, 7, 8, 9, 10]) (.cons [12] (.leaf [1, 2, 4, 5, 6, 10, 13] [0, 3, 7, 8, 9, 11, 12]) (.cons [4] (.node 2 (.cons [0, 5, 6, 7, 8, 9, 13] (.leaf [1, 3, 4, 10, 11, 12] [0, 2, 5, 6, 7, 8, 9, 13]) (.cons [1, 10, 12] (.leaf [1, 2, 6, 10, 12, 13] [0, 3, 4, 5, 7, 8, 9, 11]) (.cons [11] (.leaf [1, 3, 4, 5, 6, 10, 12, 13] [0, 2, 7, 8, 9, 11]) .nil)))) .nil)))))) (.cons [13] (.node 6 (.cons [1, 3, 5, 9, 10, 11] (.leaf [1, 3, 5, 6, 9, 10, 11] [0, 2, 4, 7, 8, 12, 13]) (.cons [2, 4, 7, 12] (.leaf [0, 1, 3, 5, 8, 10, 11, 13] [2, 4, 6, 7, 9, 12]) (.cons [8] (.leaf [1, 3, 5, 6, 8, 10, 11] [0, 2, 4, 7, 9, 12, 13]) .nil)))) .nil)))))) (.cons [7] (.node 9 (.cons [0, 3, 5, 7, 8, 11] (.leaf [1, 2, 4, 6, 10, 12, 13] [0, 3, 5, 7, 8, 9, 11]) (.cons [10] (.leaf [1, 2, 3, 4, 5, 6, 11, 12, 13] [0, 7, 8, 9, 10]) (.cons [4] (.node 2 (.cons [0, 5, 7, 8, 9, 11] (.leaf [1, 3, 4, 6, 10, 12, 13] [0, 2, 5, 7, 8, 9, 11]) (.cons [1, 6, 10, 12, 13] (.leaf [1, 2, 6, 10, 12, 13] [0, 3, 4, 5, 7, 8, 9, 11]) .nil))) (.cons [6] (.node 12 (.cons [1, 2, 3, 4, 10, 11, 13] (.leaf [1, 2, 3, 4, 10, 11, 12, 13] [0, 5, 6, 7, 8, 9]) (.cons [0, 7, 8, 9] (.leaf [1, 3, 5, 6, 10, 11, 13] [0, 2, 4, 7, 8, 9, 12]) .nil))) (.cons [12] (.node 4 (.cons [1, 2, 3, 6, 10, 11, 13] (.leaf [1, 2, 3, 4, 6, 10, 11, 13] [0, 5, 7, 8, 9, 12]) (.cons [0, 7, 8, 9] (.leaf [1, 3, 5, 6, 10, 11, 12, 13] [0, 2, 4, 7, 8, 9]) .nil))) (.cons [13] (.node 6 (.cons [1, 2, 3, 4, 5, 8, 10, 11, 12] (.leaf [1, 2, 3, 4, 5, 6, 8, 10, 11, 12] [0, 7, 9, 13]) (.cons [7, 9] (.leaf [0, 1, 3, 5, 8, 10, 11, 13] [2, 4, 6, 7, 9, 12]) .nil))) .nil))))))) .nil))))))) (.cons [7] (.node 9 (.cons [0, 3, 5, 7, 8, 10, 11] (.leaf [1, 2, 4, 6, 12, 13] [0, 3, 5, 7, 8, 9, 10, 11]) (.cons [4] (.node 2 (.cons [0, 5, 7, 8, 9, 11] (.leaf [1, 3, 4, 6, 10, 12, 13] [0, 2, 5, 7, 8, 9, 11]) (.cons [1, 6, 10, 12, 13] (.leaf [1, 2, 6, 10, 12, 13] [0, 3, 4, 5, 7, 8, 9, 11]) .nil))) (.cons [6] (.node 12 (.cons [1, 2, 3, 4, 10, 11, 13] (.leaf [1, 2, 3, 4, 10, 11, 12, 13] [0, 5, 6, 7, 8, 9]) (.cons [0, 7, 8, 9] (.leaf [1, 3, 5, 6, 10, 11, 13] [0, 2, 4, 7, 8, 9, 12]) .nil))) (.cons [12] (.node 4 (.cons [1, 2, 3, 6, 10, 11, 13] (.leaf [1, 2, 3, 4, 6, 10, 11, 13] [0, 5, 7, 8, 9, 12]) (.cons [0, 7, 8, 9] (.leaf [1, 3, 5, 6, 10, 11, 12, 13] [0, 2, 4, 7, 8, 9]) .nil))) (.cons [13] (.node 6 (.cons [1, 2, 3, 4, 5, 8, 10, 11, 12] (.leaf [1, 2, 3, 4, 5, 6, 8, 10, 11, 12] [0, 7, 9, 13]) (.cons [7, 9] (.leaf [0, 1, 3, 5, 8, 10, 11, 13] [2, 4, 6, 7, 9, 12]) .nil))) .nil)))))) .nil))))) (.cons [11] (.node 3 (.cons [1, 6, 9, 10, 12, 13] (.leaf [1, 3, 6, 9, 10, 12, 13] [0, 2, 4, 5, 7, 8, 11]) (.cons [0, 2, 5, 7, 8] (.leaf [1, 4, 6, 10, 11, 12, 13] [0, 2, 3, 5, 7, 8, 9]) .nil))) .nil))))) .nil)))))

theorem h_tree : chk refTree false [] 0 [] = true := by decide +kernel

def Good (M : List (List ℕ)) : Prop := ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

section
variable (M : List (List ℕ)) (hM : ∀ x, x < 14 → ∀ w ∈ N0.getD x [], w ∈ M.getD x [])
include hM

theorem succ_in (E : List (ℕ × List ℕ)) (hE : ∀ e ∈ E, ∃ w ∈ M.getD e.1 [], w ∈ e.2) (P : List ℕ)
    (hc : closedB E P = true) (x : ℕ) (hx : memB P x = true) :
    ∃ y ∈ M.getD x [], memB P y = true := by
  have hcx := List.all_eq_true.mp hc x ((memB_iff P x).mp hx)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcx
  obtain ⟨hxn, hN | hF⟩ := hcx
  · obtain ⟨y, hy, hpy⟩ := List.any_eq_true.mp hN
    exact ⟨y, hM x hxn y hy, hpy⟩
  · obtain ⟨e, he, hex⟩ := List.any_eq_true.mp hF
    simp only [Bool.and_eq_true, beq_iff_eq] at hex
    obtain ⟨w, hwM, hwC⟩ := hE e he
    refine ⟨w, ?_, List.all_eq_true.mp hex.2 w hwC⟩
    rw [← hex.1]; exact hwM

theorem leaf_walk (E : List (ℕ × List ℕ)) (hE : ∀ e ∈ E, ∃ w ∈ M.getD e.1 [], w ∈ e.2) (P : List ℕ) (s : ℕ)
    (hs : memB P s = true) (hc : closedB E P = true) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, memB P (p i) = true := by
  let f : ℕ → ℕ := fun x => ((M.getD x []).find? (fun y => memB P y)).getD 0
  have hf : ∀ x, memB P x = true → memB P (f x) = true ∧ f x ∈ M.getD x [] := by
    intro x hx
    obtain ⟨y0, hy0, hpy0⟩ := succ_in M hM E hE P hc x hx
    cases hfind : (M.getD x []).find? (fun y => memB P y) with
    | none =>
      exact absurd hpy0 (by simpa using List.find?_eq_none.mp hfind y0 hy0)
    | some y =>
      have h1 : memB P y = true := by simpa using List.find?_some hfind
      have h2 : y ∈ M.getD x [] := List.mem_of_find?_eq_some hfind
      have hfx : f x = y := by
        show ((M.getD x []).find? (fun y => memB P y)).getD 0 = y
        rw [hfind]; rfl
      rw [hfx]
      exact ⟨h1, h2⟩
  have hin : ∀ i, memB P (f^[i] s) = true := by
    intro i
    induction i with
    | zero => exact hs
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  refine ⟨fun i => f^[i] s, rfl, ?_, hin⟩
  intro i
  show f^[i + 1] s ∈ M.getD (f^[i] s) []
  rw [Function.iterate_succ_apply']
  exact (hf _ (hin i)).2

theorem leaf_good (E : List (ℕ × List ℕ)) (hE : ∀ e ∈ E, ∃ w ∈ M.getD e.1 [], w ∈ e.2) (P Q : List ℕ)
    (h : leafB E P Q = true) : Good M := by
  simp only [leafB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hs, ht⟩, hcP⟩, hcQ⟩, hdis⟩ := h
  obtain ⟨p, hp0, hps, hpin⟩ := leaf_walk M hM E hE P 1 hs hcP
  obtain ⟨q, hq0, hqs, hqin⟩ := leaf_walk M hM E hE Q 7 ht hcQ
  refine ⟨p, q, hp0, hq0, fun i => ⟨hps i, hqs i⟩, ?_⟩
  intro i j hij
  have h1 := List.all_eq_true.mp hdis (p i) ((memB_iff P (p i)).mp (hpin i))
  rw [hij, hqin j] at h1
  exact absurd h1 (by decide)

theorem chk_sound (hX : ∀ v, v < 14 → (N0.getD v []).length ≤ 2 → ∃ w ∈ M.getD v [], w ∈ cands v) :
    ∀ (tr : T) (b : Bool) (E : List (ℕ × List ℕ)) (v : ℕ) (cs : List ℕ), (∀ e ∈ E, ∃ w ∈ M.getD e.1 [], w ∈ e.2) →
      chk tr b E v cs = true → (b = false → Good M) ∧ (b = true → ∀ w ∈ M.getD v [], w ∈ cs → Good M)
  | .leaf P Q, b, E, v, cs, hE, h => by
    cases b with
    | false => exact ⟨fun _ => leaf_good M hM E hE P Q (by simpa only [chk] using h), fun h' => absurd h' (by decide)⟩
    | true => simp [chk] at h
  | .node u kids, b, E, v, cs, hE, h => by
    cases b with
    | false =>
      refine ⟨fun _ => ?_, fun h' => absurd h' (by decide)⟩
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨w, hwM, hwc⟩ := hX u h.1.1 h.1.2
      exact (chk_sound hX kids true E u (cands u) hE h.2).2 rfl w hwM hwc
    | true => simp [chk] at h
  | .nil, b, E, v, cs, hE, h => by
    cases b with
    | false => simp [chk] at h
    | true =>
      refine ⟨fun h' => absurd h' (by decide), fun _ w _ hwc => ?_⟩
      cases cs with
      | nil => simp at hwc
      | cons c cs => simp [chk] at h
  | .cons C k rest, b, E, v, cs, hE, h => by
    cases b with
    | false => simp [chk] at h
    | true =>
      refine ⟨fun h' => absurd h' (by decide), fun _ w hwM hwc => ?_⟩
      simp only [chk, Bool.and_eq_true] at h
      cases hC : memB C w with
      | true =>
        apply (chk_sound hX k false ((v, C) :: E) 0 [] ?_ h.1).1 rfl
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨w, hwM, (memB_iff C w).mp hC⟩
        · exact hE e he'
      | false =>
        apply (chk_sound hX rest true E v (cs.filter (fun w => !memB C w)) hE h.2).2 rfl w hwM
        rw [List.mem_filter]
        exact ⟨hwc, by simp [hC]⟩
end

theorem extra (M : List (List ℕ)) (v : ℕ) (hlen : (N0.getD v []).length ≤ 2)
    (hrng : ∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) (h3 : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w ∈ M.getD v [], w ∈ cands v := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hss : (M.getD v []).toFinset ⊆ (N0.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    apply hcon w hw
    have hr := hrng w hw
    unfold cands
    rw [List.mem_filter, List.mem_range]
    refine ⟨hr.1, ?_⟩
    have : memB (N0.getD v []) w = false := by
      cases hb : memB (N0.getD v []) w
      · rfl
      · exact absurd ((memB_iff _ _).mp hb) hn
    rw [this]
    simp [hr.2]
  have := Finset.card_le_card hss
  have := List.toFinset_card_le (N0.getD v [])
  omega

end PEqualNP.Outside.L_lib_30127

theorem PEqualNP.Outside.L_lib_30127 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _hlen hM
  have hM' : ∀ x, x < 14 → ∀ w ∈ PEqualNP.Outside.L_lib_30127.N0.getD x [], w ∈ M.getD x [] :=
    fun x hx => (hM x hx).1
  have hX : ∀ v, v < 14 → (PEqualNP.Outside.L_lib_30127.N0.getD v []).length ≤ 2 →
      ∃ w ∈ M.getD v [], w ∈ PEqualNP.Outside.L_lib_30127.cands v :=
    fun v hv hl => PEqualNP.Outside.L_lib_30127.extra M v hl (hM v hv).2.1 (hM v hv).2.2
  exact (PEqualNP.Outside.L_lib_30127.chk_sound M hM' hX PEqualNP.Outside.L_lib_30127.refTree false [] 0 [] (by simp)
    PEqualNP.Outside.L_lib_30127.h_tree).1 rfl
