import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28941_aux

def nxt (len c k : ℕ) : ℕ := if k + 1 < len then k + 1 else c

def idx (len c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => nxt len c (idx len c i)

lemma idx_lt {len c : ℕ} (hl : 0 < len) (hc : c < len) : ∀ i, idx len c i < len := by
  intro i
  induction i with
  | zero => simpa [idx] using hl
  | succ i ih =>
    simp only [idx, nxt]
    split
    · assumption
    · exact hc

theorem walk (M : List (List ℕ)) (l : List ℕ) (c : ℕ) (hl : 0 < l.length) (hc : c < l.length)
    (harc : ∀ k, k < l.length → l.getD (nxt l.length c k) 0 ∈ M.getD (l.getD k 0) []) :
    ∃ p : ℕ → ℕ, p 0 = l.getD 0 0 ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, p i ∈ l := by
  refine ⟨fun i => l.getD (idx l.length c i) 0, rfl, fun i => ?_, fun i => ?_⟩
  · exact harc _ (idx_lt hl hc i)
  · have h := idx_lt hl hc i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem h

theorem leaf (M : List (List ℕ)) (la lb : List ℕ) (na nb ca cb : ℕ)
    (hna : la.length = na) (hnb : lb.length = nb)
    (ha : la.getD 0 0 = 6) (hb : lb.getD 0 0 = 7)
    (hla : 0 < na) (hlb : 0 < nb) (hca : ca < na) (hcb : cb < nb)
    (hA : ∀ k, k < na → la.getD (nxt na ca k) 0 ∈ M.getD (la.getD k 0) [])
    (hB : ∀ k, k < nb → lb.getD (nxt nb cb k) 0 ∈ M.getD (lb.getD k 0) [])
    (hd : ∀ x ∈ la, x ∉ lb) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  subst hna hnb
  obtain ⟨p, hp0, hp1, hp2⟩ := walk M la ca hla hca hA
  obtain ⟨q, hq0, hq1, hq2⟩ := walk M lb cb hlb hcb hB
  refine ⟨p, q, hp0.trans ha, hq0.trans hb, fun i => ⟨hp1 i, hq1 i⟩, fun i j e => ?_⟩
  exact hd _ (hp2 i) (e ▸ hq2 j)

theorem pick (l L : List ℕ) (_hsub : ∀ w ∈ L, w ∈ l) (hc : 3 ≤ l.toFinset.card) (hL : L.toFinset.card ≤ 2) :
    ∃ w ∈ l, w ∉ L := by
  by_contra h
  push Not at h
  have : l.toFinset ⊆ L.toFinset := fun w hw => List.mem_toFinset.2 (h w (List.mem_toFinset.1 hw))
  have := Finset.card_le_card this
  omega

def N0 : List (List ℕ) := [[1, 6], [2, 7], [0, 9], [2, 4], [1, 2], [0, 8], [1, 3], [2, 5], [0, 2], [0, 1]]

def arcOK (C : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  decide (u < 10) && (decide (w ∈ N0.getD u []) || decide ((u, w) ∈ C))

def sideOK (C : List (ℕ × ℕ)) (l : List ℕ) (c : ℕ) : Bool :=
  decide (0 < l.length) && decide (c < l.length) &&
    (List.range l.length).all (fun k => arcOK C (l.getD k 0) (l.getD (nxt l.length c k) 0))

theorem side_sound (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    (C : List (ℕ × ℕ)) (hC : ∀ x ∈ C, x.2 ∈ M.getD x.1 []) (l : List ℕ) (c : ℕ) (h : sideOK C l c = true) :
    0 < l.length ∧ c < l.length ∧ ∀ k, k < l.length → l.getD (nxt l.length c k) 0 ∈ M.getD (l.getD k 0) [] := by
  simp only [sideOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun k hk => ?_⟩
  have := h3 k hk
  simp only [arcOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  obtain ⟨hu, hw | hw⟩ := this
  · exact hN _ hu _ hw
  · exact hC _ hw

theorem cons_ok {M : List (List ℕ)} {C : List (ℕ × ℕ)} {v w : ℕ} (hx : w ∈ M.getD v [])
    (hC : ∀ x ∈ C, x.2 ∈ M.getD x.1 []) : ∀ x ∈ (v, w) :: C, x.2 ∈ M.getD x.1 [] := by
  intro x hx'
  rcases List.mem_cons.1 hx' with rfl | h
  · exact hx
  · exact hC x h

theorem nil_ok (M : List (List ℕ)) : ∀ x ∈ ([] : List (ℕ × ℕ)), x.2 ∈ M.getD x.1 [] := by simp

theorem leaf2 (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    (C : List (ℕ × ℕ)) (hC : ∀ x ∈ C, x.2 ∈ M.getD x.1 []) (la lb : List ℕ) (ca cb : ℕ)
    (h : (la.getD 0 0 == 6 && lb.getD 0 0 == 7 && sideOK C la ca && sideOK C lb cb &&
      la.all (fun x => !decide (x ∈ lb))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hsa⟩, hsb⟩, hd⟩ := h
  obtain ⟨a1, a2, a3⟩ := side_sound M hN C hC la ca hsa
  obtain ⟨b1, b2, b3⟩ := side_sound M hN C hC lb cb hsb
  exact leaf M la lb _ _ ca cb rfl rfl ha hb a1 b1 a2 b2 a3 b3 hd

end PEqualNP.Outside.L_lib_28941_aux

set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_28941_aux in
theorem PEqualNP.Outside.L_lib_28941 : (
  let N : List (List ℕ) := [[1, 6], [2, 7], [0, 9], [2, 4], [1, 2], [0, 8], [1, 3], [2, 5], [0, 2], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have hN : ∀ v, v < 10 → ∀ w ∈ N0.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hP : ∀ v, v < 10 → (N0.getD v []).toFinset.card ≤ 2 → ∃ w, w ∈ M.getD v [] ∧ w ∉ N0.getD v [] ∧ w < 10 ∧ w ≠ v := by
    intro v hv hc
    obtain ⟨h1, h2, h3⟩ := hM v hv
    obtain ⟨w, hw, hwN⟩ := pick (M.getD v []) (N0.getD v []) h1 h3 hc
    exact ⟨w, hw, hwN, (h2 w hw).1, (h2 w hw).2⟩
  obtain ⟨w0, hM0, hN0, hl0, hv0⟩ := hP 4 (by norm_num) (by decide)
  interval_cases w0 <;> try (first | exact absurd rfl hv0 | exact absurd (by decide) hN0)
  all_goals have hC0 := cons_ok hM0 (nil_ok M)
  · exact leaf2 M hN _ hC0 [6, 3, 4, 0] [7, 2, 9, 1] 0 1 (by decide)
  · exact leaf2 M hN _ hC0 [6, 3, 4] [7, 2, 0, 1] 1 1 (by decide)
  · exact leaf2 M hN _ hC0 [6, 3, 4, 5, 0] [7, 2, 9, 1] 0 1 (by decide)
  · exact leaf2 M hN _ hC0 [6, 3, 4] [7, 2, 0, 1] 0 1 (by decide)
  · obtain ⟨w1, hM1, hN1, hl1, hv1⟩ := hP 8 (by norm_num) (by decide)
    interval_cases w1 <;> try (first | exact absurd rfl hv1 | exact absurd (by decide) hN1)
    all_goals have hC1 := cons_ok hM1 hC0
    · exact leaf2 M hN _ hC1 [6, 3, 2, 0] [7, 5, 8, 1] 0 0 (by decide)
    · exact leaf2 M hN _ hC1 [6, 1, 2, 0] [7, 5, 8, 3, 4] 1 0 (by decide)
    · exact leaf2 M hN _ hC1 [6, 1, 2, 0] [7, 5, 8, 4] 1 0 (by decide)
    · exact leaf2 M hN _ hC1 [6, 1, 2, 0] [7, 5, 8] 1 1 (by decide)
    · obtain ⟨w2, hM2, hN2, hl2, hv2⟩ := hP 0 (by norm_num) (by decide)
      interval_cases w2 <;> try (first | exact absurd rfl hv2 | exact absurd (by decide) hN2)
      all_goals have hC2 := cons_ok hM2 hC1
      · obtain ⟨w3, hM3, hN3, hl3, hv3⟩ := hP 1 (by norm_num) (by decide)
        interval_cases w3 <;> try (first | exact absurd rfl hv3 | exact absurd (by decide) hN3)
        all_goals have hC3 := cons_ok hM3 hC2
        · obtain ⟨w4, hM4, hN4, hl4, hv4⟩ := hP 9 (by norm_num) (by decide)
          interval_cases w4 <;> try (first | exact absurd rfl hv4 | exact absurd (by decide) hN4)
          all_goals have hC4 := cons_ok hM4 hC3
          · exact leaf2 M hN _ hC4 [6, 1, 0] [7, 2, 9] 1 1 (by decide)
          · exact leaf2 M hN _ hC4 [6, 1, 0] [7, 2, 9, 3] 1 1 (by decide)
          · exact leaf2 M hN _ hC4 [6, 1, 0] [7, 2, 9, 4] 1 1 (by decide)
          · exact leaf2 M hN _ hC4 [6, 1, 0] [7, 2, 9, 5, 8] 1 1 (by decide)
          · exact leaf2 M hN _ hC4 [6, 3, 2, 9] [7, 5, 0, 1] 0 0 (by decide)
          · exact leaf2 M hN _ hC4 [6, 1, 0] [7, 2, 9] 1 0 (by decide)
          · exact leaf2 M hN _ hC4 [6, 1, 0] [7, 2, 9, 8] 1 1 (by decide)
        · exact leaf2 M hN _ hC3 [6, 1, 3, 4] [7, 2, 0] 1 1 (by decide)
        · exact leaf2 M hN _ hC3 [6, 1, 4] [7, 2, 0] 1 1 (by decide)
        · exact leaf2 M hN _ hC3 [6, 1, 5, 8] [7, 2, 0] 0 1 (by decide)
        · exact leaf2 M hN _ hC3 [6, 1] [7, 2, 0] 0 1 (by decide)
        · exact leaf2 M hN _ hC3 [6, 1, 8] [7, 2, 0] 0 1 (by decide)
        · exact leaf2 M hN _ hC3 [6, 1, 9] [7, 2, 0] 1 1 (by decide)
      · exact leaf2 M hN _ hC2 [6, 1, 2, 9] [7, 5, 0, 3, 4] 1 0 (by decide)
      · exact leaf2 M hN _ hC2 [6, 1, 2, 9] [7, 5, 0, 4] 1 0 (by decide)
      · exact leaf2 M hN _ hC2 [6, 1, 2, 9] [7, 5, 0] 1 1 (by decide)
      · exact leaf2 M hN _ hC2 [6, 1, 2, 9] [7, 5, 0] 1 0 (by decide)
      · exact leaf2 M hN _ hC2 [6, 1, 2, 9] [7, 5, 0, 8] 1 2 (by decide)
      · obtain ⟨w5, hM5, hN5, hl5, hv5⟩ := hP 1 (by norm_num) (by decide)
        interval_cases w5 <;> try (first | exact absurd rfl hv5 | exact absurd (by decide) hN5)
        all_goals have hC5 := cons_ok hM5 hC2
        · obtain ⟨w6, hM6, hN6, hl6, hv6⟩ := hP 2 (by norm_num) (by decide)
          interval_cases w6 <;> try (first | exact absurd rfl hv6 | exact absurd (by decide) hN6)
          all_goals have hC6 := cons_ok hM6 hC5
          · exact leaf2 M hN _ hC6 [6, 1, 2] [7, 5, 0, 9] 1 2 (by decide)
          · exact leaf2 M hN _ hC6 [6, 1, 0] [7, 2, 3] 1 1 (by decide)
          · exact leaf2 M hN _ hC6 [6, 1, 0] [7, 2, 4] 1 1 (by decide)
          · exact leaf2 M hN _ hC6 [6, 1, 0] [7, 2, 5, 8] 1 1 (by decide)
          · exact leaf2 M hN _ hC6 [6, 1, 2] [7, 5, 0, 9] 0 2 (by decide)
          · exact leaf2 M hN _ hC6 [6, 1, 0] [7, 2] 1 0 (by decide)
          · exact leaf2 M hN _ hC6 [6, 1, 0] [7, 2, 8] 1 1 (by decide)
        · exact leaf2 M hN _ hC5 [6, 1, 3, 4] [7, 2, 0, 9] 1 2 (by decide)
        · exact leaf2 M hN _ hC5 [6, 1, 4] [7, 2, 0, 9] 1 2 (by decide)
        · exact leaf2 M hN _ hC5 [6, 1, 5, 8] [7, 2, 0, 9] 0 2 (by decide)
        · exact leaf2 M hN _ hC5 [6, 1] [7, 2, 0, 9] 0 2 (by decide)
        · exact leaf2 M hN _ hC5 [6, 1, 8] [7, 2, 0, 9] 0 2 (by decide)
        · obtain ⟨w7, hM7, hN7, hl7, hv7⟩ := hP 2 (by norm_num) (by decide)
          interval_cases w7 <;> try (first | exact absurd rfl hv7 | exact absurd (by decide) hN7)
          all_goals have hC7 := cons_ok hM7 hC5
          · exact leaf2 M hN _ hC7 [6, 1, 2] [7, 5, 0, 9] 1 2 (by decide)
          · exact leaf2 M hN _ hC7 [6, 1, 9] [7, 2, 3] 1 1 (by decide)
          · exact leaf2 M hN _ hC7 [6, 1, 9] [7, 2, 4] 1 1 (by decide)
          · exact leaf2 M hN _ hC7 [6, 1, 9] [7, 2, 5, 8] 1 1 (by decide)
          · exact leaf2 M hN _ hC7 [6, 1, 2] [7, 5, 0, 9] 0 2 (by decide)
          · exact leaf2 M hN _ hC7 [6, 1, 9] [7, 2] 1 0 (by decide)
          · exact leaf2 M hN _ hC7 [6, 1, 9] [7, 2, 8] 1 1 (by decide)
    · exact leaf2 M hN _ hC1 [6, 1, 2, 0] [7, 5, 8] 1 0 (by decide)
    · exact leaf2 M hN _ hC1 [6, 3, 2, 0] [7, 5, 8, 9, 1] 0 0 (by decide)
  · exact leaf2 M hN _ hC0 [6, 3, 4, 8, 0] [7, 2, 9, 1] 0 1 (by decide)
  · obtain ⟨w8, hM8, hN8, hl8, hv8⟩ := hP 2 (by norm_num) (by decide)
    interval_cases w8 <;> try (first | exact absurd rfl hv8 | exact absurd (by decide) hN8)
    all_goals have hC8 := cons_ok hM8 hC0
    · exact leaf2 M hN _ hC8 [6, 3, 4, 9, 0] [7, 2, 1] 0 1 (by decide)
    · exact leaf2 M hN _ hC8 [6, 3, 2] [7, 5, 0, 1] 1 0 (by decide)
    · exact leaf2 M hN _ hC8 [6, 3, 2, 4] [7, 5, 0, 1] 2 0 (by decide)
    · exact leaf2 M hN _ hC8 [6, 3, 4, 9, 0] [7, 2, 5, 8] 0 1 (by decide)
    · exact leaf2 M hN _ hC8 [6, 3, 2] [7, 5, 0, 1] 0 0 (by decide)
    · exact leaf2 M hN _ hC8 [6, 3, 4, 9, 0] [7, 2] 0 0 (by decide)
    · exact leaf2 M hN _ hC8 [6, 3, 2, 8] [7, 5, 0, 1] 2 0 (by decide)
