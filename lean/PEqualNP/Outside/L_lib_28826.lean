import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28826_aux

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
    (ha : la.getD 0 0 = 1) (hb : lb.getD 0 0 = 6)
    (hla : 0 < na) (hlb : 0 < nb) (hca : ca < na) (hcb : cb < nb)
    (hA : ∀ k, k < na → la.getD (nxt na ca k) 0 ∈ M.getD (la.getD k 0) [])
    (hB : ∀ k, k < nb → lb.getD (nxt nb cb k) 0 ∈ M.getD (lb.getD k 0) [])
    (hd : ∀ x ∈ la, x ∉ lb) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  subst hna hnb
  obtain ⟨p, hp0, hp1, hp2⟩ := walk M la ca hla hca hA
  obtain ⟨q, hq0, hq1, hq2⟩ := walk M lb cb hlb hcb hB
  refine ⟨p, q, hp0.trans ha, hq0.trans hb, fun i => ⟨hp1 i, hq1 i⟩, fun i j e => ?_⟩
  exact hd _ (hp2 i) (e ▸ hq2 j)

theorem pick (l L : List ℕ) (_hsub : ∀ w ∈ L, w ∈ l) (hc : 3 ≤ l.toFinset.card) (hL : L.length ≤ 2) :
    ∃ w ∈ l, w ∉ L := by
  by_contra h
  push Not at h
  have : l.toFinset ⊆ L.toFinset := fun w hw => List.mem_toFinset.2 (h w (List.mem_toFinset.1 hw))
  have := Finset.card_le_card this
  have := List.toFinset_card_le L
  omega

def N0 : List (List ℕ) := [[2, 6], [0, 5], [3, 9], [4, 10], [1, 11], [0, 7], [2, 8], [0, 2], [2, 3], [3, 4], [1, 4], [0, 1]]

end PEqualNP.Outside.L_lib_28826_aux

open PEqualNP.Outside.L_lib_28826_aux in
theorem PEqualNP.Outside.L_lib_28826 : (
  let N : List (List ℕ) := [[2, 6], [0, 5], [3, 9], [4, 10], [1, 11], [0, 7], [2, 8], [0, 2], [2, 3], [3, 4], [1, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 12 →
    (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have hN : ∀ v, v < 12 → ∀ w ∈ N0.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hP : ∀ v, v < 12 → ∃ w, w ∈ M.getD v [] ∧ w ∉ N0.getD v [] ∧ w < 12 ∧ w ≠ v := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := hM v hv
    obtain ⟨w, hw, hwN⟩ := pick (M.getD v []) (N0.getD v []) h1 h3 (by interval_cases v <;> decide)
    exact ⟨w, hw, hwN, (h2 w hw).1, (h2 w hw).2⟩
  obtain ⟨w0, hM0, hN0, hl0, hv0⟩ := hP 7 (by norm_num)
  interval_cases w0
  · exact absurd (by decide) hN0
  ·
    exact leaf M [1, 5, 7] [6, 2, 3, 4, 11, 0] 3 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
          intro k hk
          interval_cases k
          · exact hN 1 (by norm_num) 5 (by decide)
          · exact hN 5 (by norm_num) 7 (by decide)
          · exact hM0)
      (by
          intro k hk
          interval_cases k
          · exact hN 6 (by norm_num) 2 (by decide)
          · exact hN 2 (by norm_num) 3 (by decide)
          · exact hN 3 (by norm_num) 4 (by decide)
          · exact hN 4 (by norm_num) 11 (by decide)
          · exact hN 11 (by norm_num) 0 (by decide)
          · exact hN 0 (by norm_num) 2 (by decide))
      (by decide)
  · exact absurd (by decide) hN0
  ·
    exact leaf M [1, 5, 7, 3, 10] [6, 2, 9, 4, 11, 0] 5 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
          intro k hk
          interval_cases k
          · exact hN 1 (by norm_num) 5 (by decide)
          · exact hN 5 (by norm_num) 7 (by decide)
          · exact hM0
          · exact hN 3 (by norm_num) 10 (by decide)
          · exact hN 10 (by norm_num) 1 (by decide))
      (by
          intro k hk
          interval_cases k
          · exact hN 6 (by norm_num) 2 (by decide)
          · exact hN 2 (by norm_num) 9 (by decide)
          · exact hN 9 (by norm_num) 4 (by decide)
          · exact hN 4 (by norm_num) 11 (by decide)
          · exact hN 11 (by norm_num) 0 (by decide)
          · exact hN 0 (by norm_num) 2 (by decide))
      (by decide)
  ·
    obtain ⟨w1, hM1, hN1, hl1, hv1⟩ := hP 9 (by norm_num)
    interval_cases w1
    ·
      exact leaf M [1, 5, 7, 4] [6, 2, 9, 0] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1
            · exact hN 0 (by norm_num) 2 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 2, 9] [6, 8, 3, 4, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 4] [6, 2, 9] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1)
        (by decide)
    · exact absurd (by decide) hN1
    · exact absurd (by decide) hN1
    ·
      exact leaf M [1, 5, 7, 2, 9] [6, 8, 3, 4, 11, 0] 5 6 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 4] [6, 2, 9] 4 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1)
        (by decide)
    ·
      exact leaf M [1, 5, 7, 2, 9] [6, 8, 3, 4, 11, 0] 5 6 2 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 4] [6, 2, 9, 8] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1
            · exact hN 8 (by norm_num) 2 (by decide))
        (by decide)
    · exact absurd rfl hv1
    ·
      exact leaf M [1, 5, 7, 2, 9, 10] [6, 8, 3, 4, 11, 0] 6 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1
            · exact hN 10 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 4] [6, 2, 9, 11, 0] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM1
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 2 (by decide))
        (by decide)
  ·
    exact leaf M [1, 5, 7] [6, 2, 3, 4, 11, 0] 3 6 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
          intro k hk
          interval_cases k
          · exact hN 1 (by norm_num) 5 (by decide)
          · exact hN 5 (by norm_num) 7 (by decide)
          · exact hM0)
      (by
          intro k hk
          interval_cases k
          · exact hN 6 (by norm_num) 2 (by decide)
          · exact hN 2 (by norm_num) 3 (by decide)
          · exact hN 3 (by norm_num) 4 (by decide)
          · exact hN 4 (by norm_num) 11 (by decide)
          · exact hN 11 (by norm_num) 0 (by decide)
          · exact hN 0 (by norm_num) 2 (by decide))
      (by decide)
  ·
    obtain ⟨w2, hM2, hN2, hl2, hv2⟩ := hP 8 (by norm_num)
    interval_cases w2
    ·
      exact leaf M [1, 5, 7, 2, 3, 4] [6, 8, 0] 6 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hM2
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      obtain ⟨w3, hM3, hN3, hl3, hv3⟩ := hP 10 (by norm_num)
      interval_cases w3
      ·
        exact leaf M [1, 5, 7, 2, 9, 4] [6, 8, 3, 10, 0] 6 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 10 (by decide)
              · exact hM3
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      · exact absurd (by decide) hN3
      ·
        obtain ⟨w4, hM4, hN4, hl4, hv4⟩ := hP 0 (by norm_num)
        interval_cases w4
        · exact absurd rfl hv4
        ·
          exact leaf M [1, 0] [6, 2, 3, 10] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hM4)
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3)
            (by decide)
        · exact absurd (by decide) hN4
        ·
          obtain ⟨w5, hM5, hN5, hl5, hv5⟩ := hP 5 (by norm_num)
          interval_cases w5
          · exact absurd (by decide) hN5
          ·
            exact leaf M [1, 5] [6, 2, 3, 10] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM5)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hM3)
              (by decide)
          ·
            obtain ⟨w6, hM6, hN6, hl6, hv6⟩ := hP 9 (by norm_num)
            interval_cases w6
            ·
              obtain ⟨w7, hM7, hN7, hl7, hv7⟩ := hP 11 (by norm_num)
              interval_cases w7
              · exact absurd (by decide) hN7
              · exact absurd (by decide) hN7
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 11] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11] 4 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11] 4 5 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 11, 5] 4 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7
                      · exact hM5)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11] 4 5 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11, 7] 4 6 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7
                      · exact hM0)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11] 4 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 11] 4 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11, 10] 4 6 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM7
                      · exact hN 10 (by norm_num) 4 (by decide))
                  (by decide)
              · exact absurd rfl hv7
            ·
              exact leaf M [1, 5, 2, 9] [6, 8, 3, 4, 11, 0] 4 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM5
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM6)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 6 (by decide))
                (by decide)
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM6)
                (by decide)
            · exact absurd (by decide) hN6
            · exact absurd (by decide) hN6
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9, 5] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM6
                    · exact hM5)
                (by decide)
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9] 4 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM6)
                (by decide)
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9, 7] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM6
                    · exact hN 7 (by norm_num) 2 (by decide))
                (by decide)
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9, 8] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM6
                    · exact hN 8 (by norm_num) 2 (by decide))
                (by decide)
            · exact absurd rfl hv6
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM6
                    · exact hM3)
                (by decide)
            ·
              obtain ⟨w8, hM8, hN8, hl8, hv8⟩ := hP 4 (by norm_num)
              interval_cases w8
              ·
                exact leaf M [1, 5, 2, 9, 11] [6, 8, 3, 4, 0] 5 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM5
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM8
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
              · exact absurd (by decide) hN8
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM8)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4] 5 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM8)
                  (by decide)
              · exact absurd rfl hv8
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 5] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM8
                      · exact hM5)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4] 4 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM8)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 7] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM8
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4] 5 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM8)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4] 4 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM8)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4, 10] 5 5 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM6
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM8
                      · exact hN 10 (by norm_num) 4 (by decide))
                  (by decide)
              · exact absurd (by decide) hN8
          ·
            exact leaf M [1, 5, 3, 10] [6, 2, 9, 4, 11, 0] 4 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM5
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hN 9 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 11 (by decide)
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 4] [6, 2, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM5
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hM3)
              (by decide)
          · exact absurd rfl hv5
          ·
            obtain ⟨w9, hM9, hN9, hl9, hv9⟩ := hP 9 (by norm_num)
            interval_cases w9
            ·
              obtain ⟨w10, hM10, hN10, hl10, hv10⟩ := hP 11 (by norm_num)
              interval_cases w10
              · exact absurd (by decide) hN10
              · exact absurd (by decide) hN10
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 11] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11] 4 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11] 4 5 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11, 5] 4 6 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10
                      · exact hM5)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11] 4 5 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11, 7] 4 6 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10
                      · exact hM0)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11] 4 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 11] 4 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11, 10] 4 6 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM10
                      · exact hN 10 (by norm_num) 4 (by decide))
                  (by decide)
              · exact absurd rfl hv10
            ·
              exact leaf M [1, 5, 7, 2, 9] [6, 8, 3, 4, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hN 5 (by norm_num) 7 (by decide)
                    · exact hN 7 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM9)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 6 (by decide))
                (by decide)
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM9)
                (by decide)
            · exact absurd (by decide) hN9
            · exact absurd (by decide) hN9
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9, 5] 4 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM9
                    · exact hM5)
                (by decide)
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9] 4 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM9)
                (by decide)
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9, 7] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM9
                    · exact hN 7 (by norm_num) 2 (by decide))
                (by decide)
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9, 8] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM9
                    · exact hN 8 (by norm_num) 2 (by decide))
                (by decide)
            · exact absurd rfl hv9
            ·
              exact leaf M [1, 0, 3, 4] [6, 2, 9, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM9
                    · exact hM3)
                (by decide)
            ·
              obtain ⟨w11, hM11, hN11, hl11, hv11⟩ := hP 4 (by norm_num)
              interval_cases w11
              ·
                exact leaf M [1, 5, 7, 2, 9, 11] [6, 8, 3, 4, 0] 6 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hN 7 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM11
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
              · exact absurd (by decide) hN11
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM11)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4] 5 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM11)
                  (by decide)
              · exact absurd rfl hv11
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 5] 4 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM11
                      · exact hM5)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4] 4 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM11)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 7] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM11
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4] 5 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM11)
                  (by decide)
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4] 4 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM11)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4, 10] 5 5 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM9
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM11
                      · exact hN 10 (by norm_num) 4 (by decide))
                  (by decide)
              · exact absurd (by decide) hN11
          · exact absurd (by decide) hN5
          ·
            exact leaf M [1, 5, 8] [6, 2, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM5
                  · exact hM2)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hM3)
              (by decide)
          ·
            exact leaf M [1, 5, 9, 4] [6, 2, 3, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM5
                  · exact hN 9 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hM3)
              (by decide)
          ·
            exact leaf M [1, 5, 10] [6, 2, 3, 4, 11, 0] 3 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM5
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 11 (by decide)
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 11] [6, 2, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM5
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hM3)
              (by decide)
        ·
          exact leaf M [1, 0, 4] [6, 2, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hM4
                · exact hN 4 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3)
            (by decide)
        ·
          exact leaf M [1, 0, 5] [6, 2, 3, 10] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hM4
                · exact hN 5 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3)
            (by decide)
        · exact absurd (by decide) hN4
        ·
          exact leaf M [1, 0, 7] [6, 2, 3, 10] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hM4
                · exact hN 7 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3)
            (by decide)
        ·
          exact leaf M [1, 0, 8] [6, 2, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hM4
                · exact hM2)
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3)
            (by decide)
        ·
          exact leaf M [1, 0, 9, 4] [6, 2, 3, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hM4
                · exact hN 9 (by norm_num) 4 (by decide)
                · exact hN 4 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3)
            (by decide)
        ·
          obtain ⟨w12, hM12, hN12, hl12, hv12⟩ := hP 3 (by norm_num)
          interval_cases w12
          ·
            exact leaf M [1, 5, 7, 2, 9, 4] [6, 8, 3, 0] 6 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hN 5 (by norm_num) 7 (by decide)
                  · exact hN 7 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hN 9 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 8 (by decide)
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hM12
                  · exact hN 0 (by norm_num) 6 (by decide))
              (by decide)
          ·
            obtain ⟨w13, hM13, hN13, hl13, hv13⟩ := hP 11 (by norm_num)
            interval_cases w13
            · exact absurd (by decide) hN13
            · exact absurd (by decide) hN13
            ·
              exact leaf M [1, 0, 10] [6, 2, 3, 4, 11] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hM13)
                (by decide)
            ·
              exact leaf M [1, 0, 10] [6, 2, 3, 4, 11] 3 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hM13)
                (by decide)
            ·
              exact leaf M [1, 0, 10] [6, 2, 3, 4, 11] 3 5 0 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hM13)
                (by decide)
            ·
              exact leaf M [1, 0, 10] [6, 2, 3, 4, 11, 5, 7] 3 7 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hM13
                    · exact hN 5 (by norm_num) 7 (by decide)
                    · exact hN 7 (by norm_num) 2 (by decide))
                (by decide)
            ·
              exact leaf M [1, 0, 10] [6, 2, 3, 4, 11] 3 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hM13)
                (by decide)
            ·
              exact leaf M [1, 0, 10] [6, 2, 3, 4, 11, 7] 3 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hM13
                    · exact hN 7 (by norm_num) 2 (by decide))
                (by decide)
            ·
              exact leaf M [1, 0, 10] [6, 8, 3, 4, 11] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hM13)
                (by decide)
            ·
              exact leaf M [1, 0, 10] [6, 2, 9, 4, 11] 3 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hM4
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hN 9 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hM13)
                (by decide)
            ·
              obtain ⟨w14, hM14, hN14, hl14, hv14⟩ := hP 9 (by norm_num)
              interval_cases w14
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11, 10] 4 6 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM14)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM13
                      · exact hN 10 (by norm_num) 4 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 9] [6, 8, 3, 4, 11, 10] 4 6 0 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM14)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hM13
                      · exact hN 10 (by norm_num) 4 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 10] [6, 2, 9] 3 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM14)
                  (by decide)
              · exact absurd (by decide) hN14
              · exact absurd (by decide) hN14
              ·
                exact leaf M [1, 0, 10] [6, 2, 9, 5, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM14
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 10] [6, 2, 9] 3 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM14)
                  (by decide)
              ·
                exact leaf M [1, 0, 10] [6, 2, 9, 7] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM14
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 10] [6, 2, 9, 8] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM4
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM14
                      · exact hN 8 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd rfl hv14
              ·
                exact leaf M [1, 5, 7, 2, 9, 10] [6, 8, 3, 4, 11, 0] 6 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hN 7 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hM14
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 11 (by decide)
                      · exact hN 11 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
              ·
                obtain ⟨w15, hM15, hN15, hl15, hv15⟩ := hP 4 (by norm_num)
                interval_cases w15
                ·
                  exact leaf M [1, 5, 7, 2, 9, 11] [6, 8, 3, 4, 0] 6 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 5 (by decide)
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hM14
                        · exact hN 11 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 8 (by decide)
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM15
                        · exact hN 0 (by norm_num) 6 (by decide))
                    (by decide)
                · exact absurd (by decide) hN15
                ·
                  exact leaf M [1, 0, 10] [6, 2, 3, 4] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM4
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM15)
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 2, 3, 4] 3 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM4
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM15)
                    (by decide)
                · exact absurd rfl hv15
                ·
                  exact leaf M [1, 0, 10] [6, 2, 3, 4, 5, 7] 3 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM4
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM15
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 2, 3, 4] 3 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM4
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM15)
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 2, 3, 4, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM4
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM15
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 8, 3, 4] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM4
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 8 (by decide)
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM15)
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 2, 9, 4] 3 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM4
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hN 9 (by norm_num) 4 (by decide)
                        · exact hM15)
                    (by decide)
                ·
                  exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4, 10] 5 5 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hN 0 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hM14
                        · exact hN 11 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 8 (by decide)
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM15
                        · exact hN 10 (by norm_num) 4 (by decide))
                    (by decide)
                · exact absurd (by decide) hN15
            · exact absurd rfl hv13
          ·
            exact leaf M [1, 0, 10] [6, 2, 3] 3 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM4
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hM12)
              (by decide)
          · exact absurd rfl hv12
          · exact absurd (by decide) hN12
          ·
            exact leaf M [1, 0, 10] [6, 2, 3, 5, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM4
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hM12
                  · exact hN 5 (by norm_num) 7 (by decide)
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 0, 10] [6, 2, 3] 3 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM4
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hM12)
              (by decide)
          ·
            exact leaf M [1, 0, 10] [6, 2, 3, 7] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM4
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hM12
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 0, 10] [6, 8, 3] 3 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM4
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 8 (by decide)
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hM12)
              (by decide)
          ·
            exact leaf M [1, 0, 10] [6, 2, 3, 9] 3 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM4
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hM12
                  · exact hN 9 (by norm_num) 3 (by decide))
              (by decide)
          · exact absurd (by decide) hN12
          ·
            exact leaf M [1, 5, 7, 2, 9, 4] [6, 8, 3, 11, 0] 6 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hN 5 (by norm_num) 7 (by decide)
                  · exact hN 7 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hN 9 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 8 (by decide)
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hM12
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 6 (by decide))
              (by decide)
        ·
          exact leaf M [1, 0, 11] [6, 2, 3, 10] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hM4
                · exact hN 11 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3)
            (by decide)
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10] 5 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 10 (by decide)
              · exact hM3)
          (by decide)
      · exact absurd (by decide) hN3
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10, 5, 7] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 10 (by decide)
              · exact hM3
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hM0)
          (by decide)
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10] 5 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 10 (by decide)
              · exact hM3)
          (by decide)
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10, 7] 5 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 10 (by decide)
              · exact hM3
              · exact hM0)
          (by decide)
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10] 5 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 10 (by decide)
              · exact hM3)
          (by decide)
      ·
        obtain ⟨w16, hM16, hN16, hl16, hv16⟩ := hP 2 (by norm_num)
        interval_cases w16
        ·
          exact leaf M [1, 0, 2] [6, 8, 3, 10, 9] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM16)
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3
                · exact hN 9 (by norm_num) 3 (by decide))
            (by decide)
        ·
          exact leaf M [1, 0, 2] [6, 8, 3, 10, 9] 3 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM16)
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3
                · exact hN 9 (by norm_num) 3 (by decide))
            (by decide)
        · exact absurd rfl hv16
        · exact absurd (by decide) hN16
        ·
          exact leaf M [1, 0, 2, 4] [6, 8, 3, 10, 9] 4 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM16
                · exact hN 4 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3
                · exact hN 9 (by norm_num) 3 (by decide))
            (by decide)
        ·
          exact leaf M [1, 0, 2, 5] [6, 8, 3, 10, 9] 4 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM16
                · exact hN 5 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3
                · exact hN 9 (by norm_num) 3 (by decide))
            (by decide)
        ·
          obtain ⟨w17, hM17, hN17, hl17, hv17⟩ := hP 0 (by norm_num)
          interval_cases w17
          · exact absurd rfl hv17
          ·
            exact leaf M [1, 0] [6, 2] 2 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
          · exact absurd (by decide) hN17
          ·
            exact leaf M [1, 0, 3, 4] [6, 2] 4 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
          ·
            exact leaf M [1, 0, 4] [6, 2] 3 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
          ·
            exact leaf M [1, 0, 5] [6, 2] 3 2 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17
                  · exact hN 5 (by norm_num) 0 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
          · exact absurd (by decide) hN17
          ·
            exact leaf M [1, 0, 7] [6, 2] 3 2 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17
                  · exact hN 7 (by norm_num) 0 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
          ·
            exact leaf M [1, 0, 8] [6, 2] 3 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17
                  · exact hM2)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
          ·
            exact leaf M [1, 0, 9, 4] [6, 2] 4 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17
                  · exact hN 9 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
          ·
            exact leaf M [1, 0, 10] [6, 2] 3 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
          ·
            exact leaf M [1, 0, 11] [6, 2] 3 2 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM17
                  · exact hN 11 (by norm_num) 0 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16)
              (by decide)
        ·
          exact leaf M [1, 0, 2, 7] [6, 8, 3, 10, 9] 4 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM16
                · exact hN 7 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3
                · exact hN 9 (by norm_num) 3 (by decide))
            (by decide)
        ·
          obtain ⟨w18, hM18, hN18, hl18, hv18⟩ := hP 0 (by norm_num)
          interval_cases w18
          · exact absurd rfl hv18
          ·
            exact leaf M [1, 0] [6, 2, 8] 2 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16
                  · exact hN 8 (by norm_num) 2 (by decide))
              (by decide)
          · exact absurd (by decide) hN18
          ·
            exact leaf M [1, 0, 3, 4] [6, 2, 8] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16
                  · exact hN 8 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 0, 4] [6, 2, 8] 3 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16
                  · exact hN 8 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 0, 5] [6, 2, 8] 3 3 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18
                  · exact hN 5 (by norm_num) 0 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16
                  · exact hN 8 (by norm_num) 2 (by decide))
              (by decide)
          · exact absurd (by decide) hN18
          ·
            exact leaf M [1, 0, 7] [6, 2, 8] 3 3 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18
                  · exact hN 7 (by norm_num) 0 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16
                  · exact hN 8 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 0, 8] [6, 2, 3, 10, 9] 3 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18
                  · exact hM2)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hM3
                  · exact hN 9 (by norm_num) 3 (by decide))
              (by decide)
          ·
            exact leaf M [1, 0, 9, 4] [6, 2, 8] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18
                  · exact hN 9 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16
                  · exact hN 8 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 0, 10] [6, 2, 8] 3 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16
                  · exact hN 8 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 0, 11] [6, 2, 8] 3 3 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 0 (by decide)
                  · exact hM18
                  · exact hN 11 (by norm_num) 0 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM16
                  · exact hN 8 (by norm_num) 2 (by decide))
              (by decide)
        · exact absurd (by decide) hN16
        ·
          exact leaf M [1, 5, 7, 2, 10] [6, 8, 3, 4, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hN 7 (by norm_num) 2 (by decide)
                · exact hM16
                · exact hN 10 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 4 (by decide)
                · exact hN 4 (by norm_num) 11 (by decide)
                · exact hN 11 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 6 (by decide))
            (by decide)
        ·
          exact leaf M [1, 0, 2, 11] [6, 8, 3, 10, 9] 4 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM16
                · exact hN 11 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 10 (by decide)
                · exact hM3
                · exact hN 9 (by norm_num) 3 (by decide))
            (by decide)
      · exact absurd rfl hv3
      ·
        exact leaf M [1, 5, 7, 2, 9, 4] [6, 8, 3, 10, 11, 0] 6 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 10 (by decide)
              · exact hM3
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
    · exact absurd (by decide) hN2
    · exact absurd (by decide) hN2
    ·
      exact leaf M [1, 5, 7, 2, 3, 10] [6, 8, 4, 11, 0] 6 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 10 (by decide)
            · exact hN 10 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hM2
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 0, 2, 3, 4] [6, 8, 5, 7] 5 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hM2
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0)
        (by decide)
    ·
      exact leaf M [1, 0, 2, 3, 4] [6, 8] 5 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hM2)
        (by decide)
    ·
      exact leaf M [1, 0, 2, 3, 4] [6, 8, 7] 5 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hM2
            · exact hM0)
        (by decide)
    · exact absurd rfl hv2
    ·
      exact leaf M [1, 5, 7, 2, 3, 10] [6, 8, 9, 4, 11, 0] 6 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 10 (by decide)
            · exact hN 10 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hM2
            · exact hN 9 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      obtain ⟨w19, hM19, hN19, hl19, hv19⟩ := hP 3 (by norm_num)
      interval_cases w19
      ·
        exact leaf M [1, 5, 7, 2, 9, 4] [6, 8, 3, 0] 6 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hM19
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      ·
        exact leaf M [1, 5, 7, 2, 3] [6, 8, 10, 4, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 3 (by decide)
              · exact hM19)
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hM2
              · exact hN 10 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 11 (by decide)
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      ·
        exact leaf M [1, 5, 7, 2, 3] [6, 8, 10, 4, 11, 0] 5 6 3 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 3 (by decide)
              · exact hM19)
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hM2
              · exact hN 10 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 11 (by decide)
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      · exact absurd rfl hv19
      · exact absurd (by decide) hN19
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 5, 7] 5 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hM19
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hM0)
          (by decide)
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3] 5 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hM19)
          (by decide)
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 7] 5 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hM19
              · exact hM0)
          (by decide)
      ·
        exact leaf M [1, 0, 2, 9, 4] [6, 8, 3] 5 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hM19)
          (by decide)
      ·
        exact leaf M [1, 5, 7, 2, 3, 9] [6, 8, 10, 4, 11, 0] 6 6 4 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 3 (by decide)
              · exact hM19
              · exact hN 9 (by norm_num) 3 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hM2
              · exact hN 10 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 11 (by decide)
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      · exact absurd (by decide) hN19
      ·
        exact leaf M [1, 5, 7, 2, 9, 4] [6, 8, 3, 11, 0] 6 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hN 2 (by norm_num) 9 (by decide)
              · exact hN 9 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hM19
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
    ·
      exact leaf M [1, 5, 7, 2, 3, 4] [6, 8, 11, 0] 6 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hM2
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
  · exact absurd rfl hv0
  ·
    exact leaf M [1, 5, 7, 8, 3, 10] [6, 2, 9, 4, 11, 0] 6 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
          intro k hk
          interval_cases k
          · exact hN 1 (by norm_num) 5 (by decide)
          · exact hN 5 (by norm_num) 7 (by decide)
          · exact hM0
          · exact hN 8 (by norm_num) 3 (by decide)
          · exact hN 3 (by norm_num) 10 (by decide)
          · exact hN 10 (by norm_num) 1 (by decide))
      (by
          intro k hk
          interval_cases k
          · exact hN 6 (by norm_num) 2 (by decide)
          · exact hN 2 (by norm_num) 9 (by decide)
          · exact hN 9 (by norm_num) 4 (by decide)
          · exact hN 4 (by norm_num) 11 (by decide)
          · exact hN 11 (by norm_num) 0 (by decide)
          · exact hN 0 (by norm_num) 2 (by decide))
      (by decide)
  ·
    obtain ⟨w20, hM20, hN20, hl20, hv20⟩ := hP 2 (by norm_num)
    interval_cases w20
    ·
      exact leaf M [1, 5, 7, 9, 4] [6, 2, 0] 5 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 9 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hM20
            · exact hN 0 (by norm_num) 2 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 2] [6, 8, 3, 4, 11, 0] 4 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hM20)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    · exact absurd rfl hv20
    · exact absurd (by decide) hN20
    ·
      exact leaf M [1, 5, 7, 9, 3, 10] [6, 2, 4, 11, 0] 6 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 9 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 10 (by decide)
            · exact hN 10 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hM20
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 2 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 2] [6, 8, 3, 4, 11, 0] 4 6 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hM20)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 9, 4] [6, 2] 5 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 9 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hM20)
        (by decide)
    ·
      exact leaf M [1, 5, 7, 2] [6, 8, 3, 4, 11, 0] 4 6 2 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hM20)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 9, 4] [6, 2, 8] 5 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 9 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hM20
            · exact hN 8 (by norm_num) 2 (by decide))
        (by decide)
    · exact absurd (by decide) hN20
    ·
      exact leaf M [1, 5, 7, 2, 10] [6, 8, 3, 4, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hM20
            · exact hN 10 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 9, 4] [6, 2, 11, 0] 5 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 9 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hM20
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 2 (by decide))
        (by decide)
  ·
    exact leaf M [1, 5, 7, 10] [6, 2, 3, 4, 11, 0] 4 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
          intro k hk
          interval_cases k
          · exact hN 1 (by norm_num) 5 (by decide)
          · exact hN 5 (by norm_num) 7 (by decide)
          · exact hM0
          · exact hN 10 (by norm_num) 1 (by decide))
      (by
          intro k hk
          interval_cases k
          · exact hN 6 (by norm_num) 2 (by decide)
          · exact hN 2 (by norm_num) 3 (by decide)
          · exact hN 3 (by norm_num) 4 (by decide)
          · exact hN 4 (by norm_num) 11 (by decide)
          · exact hN 11 (by norm_num) 0 (by decide)
          · exact hN 0 (by norm_num) 2 (by decide))
      (by decide)
  ·
    obtain ⟨w21, hM21, hN21, hl21, hv21⟩ := hP 9 (by norm_num)
    interval_cases w21
    ·
      exact leaf M [1, 5, 7, 11] [6, 2, 9, 0] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 11 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM21
            · exact hN 0 (by norm_num) 2 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 2, 9] [6, 8, 3, 4, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM21)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 11] [6, 2, 9] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 11 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM21)
        (by decide)
    · exact absurd (by decide) hN21
    · exact absurd (by decide) hN21
    ·
      exact leaf M [1, 5, 7, 2, 9] [6, 8, 3, 4, 11, 0] 5 6 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM21)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 11] [6, 2, 9] 4 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 11 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM21)
        (by decide)
    ·
      exact leaf M [1, 5, 7, 2, 9] [6, 8, 3, 4, 11, 0] 5 6 2 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM21)
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      exact leaf M [1, 5, 7, 11] [6, 2, 9, 8] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hM0
            · exact hN 11 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM21
            · exact hN 8 (by norm_num) 2 (by decide))
        (by decide)
    · exact absurd rfl hv21
    ·
      exact leaf M [1, 5, 7, 2, 9, 10] [6, 8, 3, 4, 11, 0] 6 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by
            intro k hk
            interval_cases k
            · exact hN 1 (by norm_num) 5 (by decide)
            · exact hN 5 (by norm_num) 7 (by decide)
            · exact hN 7 (by norm_num) 2 (by decide)
            · exact hN 2 (by norm_num) 9 (by decide)
            · exact hM21
            · exact hN 10 (by norm_num) 1 (by decide))
        (by
            intro k hk
            interval_cases k
            · exact hN 6 (by norm_num) 8 (by decide)
            · exact hN 8 (by norm_num) 3 (by decide)
            · exact hN 3 (by norm_num) 4 (by decide)
            · exact hN 4 (by norm_num) 11 (by decide)
            · exact hN 11 (by norm_num) 0 (by decide)
            · exact hN 0 (by norm_num) 6 (by decide))
        (by decide)
    ·
      obtain ⟨w22, hM22, hN22, hl22, hv22⟩ := hP 2 (by norm_num)
      interval_cases w22
      ·
        exact leaf M [1, 5, 7, 11] [6, 2, 0] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hM0
              · exact hN 11 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 2 (by decide)
              · exact hM22
              · exact hN 0 (by norm_num) 2 (by decide))
          (by decide)
      ·
        exact leaf M [1, 5, 7, 2] [6, 8, 3, 4, 11, 0] 4 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hM22)
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 11 (by decide)
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      · exact absurd rfl hv22
      · exact absurd (by decide) hN22
      ·
        obtain ⟨w23, hM23, hN23, hl23, hv23⟩ := hP 4 (by norm_num)
        interval_cases w23
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 4, 0] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hM23
                · exact hN 0 (by norm_num) 2 (by decide))
            (by decide)
        · exact absurd (by decide) hN23
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 4] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hM23)
            (by decide)
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 3, 4] 4 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 4 (by decide)
                · exact hM23)
            (by decide)
        · exact absurd rfl hv23
        ·
          obtain ⟨w24, hM24, hN24, hl24, hv24⟩ := hP 1 (by norm_num)
          interval_cases w24
          · exact absurd (by decide) hN24
          · exact absurd rfl hv24
          ·
            exact leaf M [1, 2, 9, 11] [6, 8, 3, 4, 5, 0] 4 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM24
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hM21
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 8 (by decide)
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hM23
                  · exact hN 5 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 6 (by decide))
              (by decide)
          ·
            exact leaf M [1, 3, 4] [6, 2, 9, 11, 0] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM24
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hM21
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 4] [6, 2, 9, 11, 0] 2 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM24
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hM21
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          · exact absurd (by decide) hN24
          ·
            obtain ⟨w25, hM25, hN25, hl25, hv25⟩ := hP 5 (by norm_num)
            interval_cases w25
            · exact absurd (by decide) hN25
            ·
              exact leaf M [1, 5] [6, 2, 9, 11, 0] 2 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM25)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM21
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            ·
              obtain ⟨w26, hM26, hN26, hl26, hv26⟩ := hP 10 (by norm_num)
              interval_cases w26
              ·
                exact leaf M [1, 5, 7, 11] [6, 2, 3, 10, 0] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hM0
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM26
                      · exact hN 0 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd (by decide) hN26
              ·
                exact leaf M [1, 5, 7, 11] [6, 2, 3, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hM0
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM26)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 4] [6, 8, 3, 10] 4 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM26)
                  (by decide)
              · exact absurd (by decide) hN26
              ·
                obtain ⟨w27, hM27, hN27, hl27, hv27⟩ := hP 0 (by norm_num)
                interval_cases w27
                · exact absurd rfl hv27
                ·
                  exact leaf M [1, 0] [6, 2, 4, 5] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM27)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hM25)
                    (by decide)
                · exact absurd (by decide) hN27
                ·
                  exact leaf M [1, 0, 3, 10] [6, 2, 4, 5] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM27
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hM25)
                    (by decide)
                ·
                  exact leaf M [1, 0, 4] [6, 2, 3, 10, 5] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM27
                        · exact hN 4 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hM26
                        · exact hM25)
                    (by decide)
                ·
                  obtain ⟨w28, hM28, hN28, hl28, hv28⟩ := hP 11 (by norm_num)
                  interval_cases w28
                  · exact absurd (by decide) hN28
                  · exact absurd (by decide) hN28
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM27
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM28)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 3, 4, 11] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM27
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM28)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 4, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM27
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM28)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 2, 4] [6, 8, 3, 10, 5, 7, 11] 4 7 0 4 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hN 0 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 1 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 8 (by decide)
                          · exact hN 8 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 10 (by decide)
                          · exact hM26
                          · exact hN 5 (by norm_num) 7 (by decide)
                          · exact hM0
                          · exact hM28)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11] 3 4 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM27
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM28)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11, 7] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM27
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM28
                          · exact hN 7 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11, 8] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM27
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM28
                          · exact hN 8 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM27
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM28)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 4, 11, 10] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM27
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM28
                          · exact hN 10 (by norm_num) 4 (by decide))
                      (by decide)
                  · exact absurd rfl hv28
                · exact absurd (by decide) hN27
                ·
                  exact leaf M [1, 0, 7] [6, 2, 4, 5] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM27
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hM25)
                    (by decide)
                ·
                  exact leaf M [1, 0, 8, 3, 10] [6, 2, 4, 5] 5 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM27
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hM25)
                    (by decide)
                ·
                  exact leaf M [1, 0, 9, 11] [6, 2, 4, 5] 4 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM27
                        · exact hM21
                        · exact hN 11 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hM25)
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 2, 4, 5] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM27
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hM25)
                    (by decide)
                ·
                  exact leaf M [1, 0, 11] [6, 2, 4, 5] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM27
                        · exact hN 11 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hM25)
                    (by decide)
              ·
                exact leaf M [1, 0, 2, 4] [6, 8, 3, 10] 4 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM26)
                  (by decide)
              ·
                exact leaf M [1, 5, 2, 4] [6, 8, 3, 10, 7, 0] 4 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hM22
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM26
                      · exact hN 7 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 4] [6, 8, 3, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM26)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 4] [6, 8, 3, 10, 9] 4 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM26
                      · exact hN 9 (by norm_num) 3 (by decide))
                  (by decide)
              · exact absurd rfl hv26
              ·
                exact leaf M [1, 5, 2, 4] [6, 8, 3, 10, 11, 0] 4 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hM22
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM26
                      · exact hN 11 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
            ·
              exact leaf M [1, 5, 3, 4] [6, 2, 9, 11, 0] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM25
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM21
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            ·
              exact leaf M [1, 5, 4] [6, 2, 9, 11, 0] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM25
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM21
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            · exact absurd rfl hv25
            ·
              exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4, 5] 5 5 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM21
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hM23
                    · exact hM25)
                (by decide)
            · exact absurd (by decide) hN25
            ·
              exact leaf M [1, 0, 2, 9, 11] [6, 8, 3, 4, 5] 5 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM21
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hM23
                    · exact hM25)
                (by decide)
            ·
              exact leaf M [1, 5, 9, 3, 10] [6, 2, 4, 11, 0] 5 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM25
                    · exact hN 9 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 4 (by norm_num) 11 (by decide)
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            ·
              exact leaf M [1, 5, 10] [6, 2, 9, 11, 0] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM25
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hM21
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            ·
              obtain ⟨w29, hM29, hN29, hl29, hv29⟩ := hP 10 (by norm_num)
              interval_cases w29
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10, 0] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM29
                      · exact hN 0 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd (by decide) hN29
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM29)
                  (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10] 3 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM29)
                  (by decide)
              · exact absurd (by decide) hN29
              ·
                obtain ⟨w30, hM30, hN30, hl30, hv30⟩ := hP 0 (by norm_num)
                interval_cases w30
                · exact absurd rfl hv30
                ·
                  exact leaf M [1, 0] [6, 2, 4, 5, 7] 2 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM30)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                · exact absurd (by decide) hN30
                ·
                  exact leaf M [1, 0, 3, 10] [6, 2, 4, 5, 7] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM30
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 4] [6, 2, 3, 10, 5, 7] 3 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM30
                        · exact hN 4 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hM29
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  obtain ⟨w31, hM31, hN31, hl31, hv31⟩ := hP 11 (by norm_num)
                  interval_cases w31
                  · exact absurd (by decide) hN31
                  · exact absurd (by decide) hN31
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM31)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 3, 4, 11] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM31)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 4, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM31)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 2, 4] [6, 8, 3, 10, 5, 11] 4 6 0 4 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hN 0 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 1 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 8 (by decide)
                          · exact hN 8 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 10 (by decide)
                          · exact hM29
                          · exact hM25
                          · exact hM31)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11] 3 4 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM31)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11, 7] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM31
                          · exact hN 7 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11, 8] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM31
                          · exact hN 8 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM31)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 4, 11, 10] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM31
                          · exact hN 10 (by norm_num) 4 (by decide))
                      (by decide)
                  · exact absurd rfl hv31
                · exact absurd (by decide) hN30
                ·
                  obtain ⟨w32, hM32, hN32, hl32, hv32⟩ := hP 11 (by norm_num)
                  interval_cases w32
                  · exact absurd (by decide) hN32
                  · exact absurd (by decide) hN32
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 9, 11] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM32)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 3, 4, 11] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM32)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 4, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM32)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 9, 11, 5] 3 5 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM32
                          · exact hM25)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 9, 11] 3 4 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM32)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 2, 4] [6, 8, 3, 10, 5, 7, 11] 4 7 0 5 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hN 0 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 1 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 8 (by decide)
                          · exact hN 8 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 10 (by decide)
                          · exact hM29
                          · exact hN 5 (by norm_num) 7 (by decide)
                          · exact hM0
                          · exact hM32)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 9, 11, 8] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM32
                          · exact hN 8 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 9, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM32)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 4, 11, 10] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM30
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM32
                          · exact hN 10 (by norm_num) 4 (by decide))
                      (by decide)
                  · exact absurd rfl hv32
                ·
                  exact leaf M [1, 0, 8, 3, 10] [6, 2, 4, 5, 7] 5 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM30
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 9, 11] [6, 2, 4, 5, 7] 4 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM30
                        · exact hM21
                        · exact hN 11 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 2, 4, 5, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM30
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 11] [6, 2, 4, 5, 7] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM30
                        · exact hN 11 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM23
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10] 3 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM29)
                  (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM29
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 8, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM29)
                  (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10, 9] 3 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM25
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM29
                      · exact hN 9 (by norm_num) 3 (by decide))
                  (by decide)
              · exact absurd rfl hv29
              ·
                exact leaf M [1, 5, 7, 2, 4] [6, 8, 3, 10, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hN 7 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM29
                      · exact hN 11 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
          ·
            exact leaf M [1, 7, 11] [6, 2, 4, 5, 0] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM24
                  · exact hM0
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 5 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 8, 3, 4] [6, 2, 9, 11, 0] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM24
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hM21
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 9, 11] [6, 2, 4, 5, 0] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM24
                  · exact hM21
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 5 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 10] [6, 2, 9, 11, 0] 2 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM24
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hM21
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 11] [6, 2, 4, 5, 0] 2 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM24
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 5 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 4] 4 3 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hM23)
            (by decide)
        ·
          obtain ⟨w33, hM33, hN33, hl33, hv33⟩ := hP 5 (by norm_num)
          interval_cases w33
          · exact absurd (by decide) hN33
          ·
            exact leaf M [1, 5] [6, 2, 4, 7] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM33)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 2, 9, 11] [6, 8, 3, 4, 7, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM33
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hM21
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 8 (by decide)
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hM23
                  · exact hN 7 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 6 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 3, 10] [6, 2, 4, 7] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM33
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 4] [6, 2, 9, 11, 0] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM33
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 9 (by decide)
                  · exact hM21
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          · exact absurd rfl hv33
          ·
            obtain ⟨w34, hM34, hN34, hl34, hv34⟩ := hP 10 (by norm_num)
            interval_cases w34
            ·
              exact leaf M [1, 5, 7, 11] [6, 2, 3, 10, 0] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hN 5 (by norm_num) 7 (by decide)
                    · exact hM0
                    · exact hN 11 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM34
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            · exact absurd (by decide) hN34
            ·
              exact leaf M [1, 5, 7, 11] [6, 2, 3, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hN 5 (by norm_num) 7 (by decide)
                    · exact hM0
                    · exact hN 11 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM34)
                (by decide)
            ·
              exact leaf M [1, 0, 2, 4] [6, 8, 3, 10] 4 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM34)
                (by decide)
            · exact absurd (by decide) hN34
            ·
              exact leaf M [1, 0, 2, 4] [6, 8, 3, 10, 5] 4 5 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM34
                    · exact hM33)
                (by decide)
            ·
              exact leaf M [1, 0, 2, 4] [6, 8, 3, 10] 4 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM34)
                (by decide)
            ·
              obtain ⟨w35, hM35, hN35, hl35, hv35⟩ := hP 0 (by norm_num)
              interval_cases w35
              · exact absurd rfl hv35
              ·
                exact leaf M [1, 0] [6, 2, 4, 7] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM35)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hM23
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd (by decide) hN35
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 4, 7] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM35
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hM23
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 4] [6, 2, 3, 10, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM35
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM34
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 5] [6, 2, 4, 7] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM35
                      · exact hN 5 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hM23
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd (by decide) hN35
              ·
                obtain ⟨w36, hM36, hN36, hl36, hv36⟩ := hP 11 (by norm_num)
                interval_cases w36
                · exact absurd (by decide) hN36
                · exact absurd (by decide) hN36
                ·
                  exact leaf M [1, 0, 7] [6, 2, 9, 11] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM35
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hM21
                        · exact hM36)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 3, 4, 11] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM35
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hN 4 (by norm_num) 11 (by decide)
                        · exact hM36)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 4, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM35
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hN 4 (by norm_num) 11 (by decide)
                        · exact hM36)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 9, 11, 5] 3 5 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM35
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hM21
                        · exact hM36
                        · exact hM33)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 9, 11] 3 4 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM35
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hM21
                        · exact hM36)
                    (by decide)
                ·
                  exact leaf M [1, 0, 2, 4] [6, 8, 3, 10, 7, 11] 4 6 0 4 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hN 0 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hN 4 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 8 (by decide)
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hM34
                        · exact hM0
                        · exact hM36)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 9, 11, 8] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM35
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hM21
                        · exact hM36
                        · exact hN 8 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 9, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM35
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hM21
                        · exact hM36)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 4, 11, 10] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM35
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hN 4 (by norm_num) 11 (by decide)
                        · exact hM36
                        · exact hN 10 (by norm_num) 4 (by decide))
                    (by decide)
                · exact absurd rfl hv36
              ·
                exact leaf M [1, 0, 8, 3, 10] [6, 2, 4, 7] 5 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM35
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hM23
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 9, 11] [6, 2, 4, 7] 4 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM35
                      · exact hM21
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hM23
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 10] [6, 2, 4, 7] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM35
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hM23
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 11] [6, 2, 4, 7] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM35
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hM23
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
            ·
              exact leaf M [1, 0, 2, 4] [6, 8, 3, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM34)
                (by decide)
            ·
              exact leaf M [1, 0, 2, 4] [6, 8, 3, 10, 9] 4 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM34
                    · exact hN 9 (by norm_num) 3 (by decide))
                (by decide)
            · exact absurd rfl hv34
            ·
              exact leaf M [1, 5, 7, 2, 4] [6, 8, 3, 10, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hN 5 (by norm_num) 7 (by decide)
                    · exact hN 7 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM34
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 6 (by decide))
                (by decide)
          · exact absurd (by decide) hN33
          ·
            exact leaf M [1, 5, 8, 3, 10] [6, 2, 4, 7] 5 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM33
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 10 (by decide)
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 9, 11] [6, 2, 4, 7] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM33
                  · exact hM21
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 10] [6, 2, 4, 7] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM33
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 11] [6, 2, 4, 7] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM33
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hM23
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 4, 8] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hM23
                · exact hN 8 (by norm_num) 2 (by decide))
            (by decide)
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 9, 4] 4 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 9 (by decide)
                · exact hN 9 (by norm_num) 4 (by decide)
                · exact hM23)
            (by decide)
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 4, 10] 4 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hM23
                · exact hN 10 (by norm_num) 4 (by decide))
            (by decide)
        · exact absurd (by decide) hN23
      ·
        exact leaf M [1, 5, 7, 2] [6, 8, 3, 4, 11, 0] 4 6 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hM22)
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 11 (by decide)
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      ·
        exact leaf M [1, 5, 7, 11] [6, 2] 4 2 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hM0
              · exact hN 11 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 2 (by decide)
              · exact hM22)
          (by decide)
      ·
        exact leaf M [1, 5, 7, 2] [6, 8, 3, 4, 11, 0] 4 6 2 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hM22)
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 11 (by decide)
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      ·
        exact leaf M [1, 5, 7, 11] [6, 2, 8] 4 3 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hM0
              · exact hN 11 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 2 (by decide)
              · exact hM22
              · exact hN 8 (by norm_num) 2 (by decide))
          (by decide)
      · exact absurd (by decide) hN22
      ·
        exact leaf M [1, 5, 7, 2, 10] [6, 8, 3, 4, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by
              intro k hk
              interval_cases k
              · exact hN 1 (by norm_num) 5 (by decide)
              · exact hN 5 (by norm_num) 7 (by decide)
              · exact hN 7 (by norm_num) 2 (by decide)
              · exact hM22
              · exact hN 10 (by norm_num) 1 (by decide))
          (by
              intro k hk
              interval_cases k
              · exact hN 6 (by norm_num) 8 (by decide)
              · exact hN 8 (by norm_num) 3 (by decide)
              · exact hN 3 (by norm_num) 4 (by decide)
              · exact hN 4 (by norm_num) 11 (by decide)
              · exact hN 11 (by norm_num) 0 (by decide)
              · exact hN 0 (by norm_num) 6 (by decide))
          (by decide)
      ·
        obtain ⟨w37, hM37, hN37, hl37, hv37⟩ := hP 4 (by norm_num)
        interval_cases w37
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 3, 4, 0] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 4 (by decide)
                · exact hM37
                · exact hN 0 (by norm_num) 2 (by decide))
            (by decide)
        · exact absurd (by decide) hN37
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 3, 4] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 4 (by decide)
                · exact hM37)
            (by decide)
        ·
          exact leaf M [1, 0, 2, 11] [6, 8, 3, 4] 4 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hN 11 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 4 (by decide)
                · exact hM37)
            (by decide)
        · exact absurd rfl hv37
        ·
          obtain ⟨w38, hM38, hN38, hl38, hv38⟩ := hP 1 (by norm_num)
          interval_cases w38
          · exact absurd (by decide) hN38
          · exact absurd rfl hv38
          ·
            exact leaf M [1, 2, 11] [6, 8, 3, 4, 5, 0] 3 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM38
                  · exact hM22
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 8 (by decide)
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hM37
                  · exact hN 5 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 6 (by decide))
              (by decide)
          ·
            exact leaf M [1, 3, 4] [6, 2, 11, 0] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM38
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 4] [6, 2, 11, 0] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM38
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          · exact absurd (by decide) hN38
          ·
            obtain ⟨w39, hM39, hN39, hl39, hv39⟩ := hP 5 (by norm_num)
            interval_cases w39
            · exact absurd (by decide) hN39
            ·
              exact leaf M [1, 5] [6, 2, 11, 0] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM39)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            ·
              obtain ⟨w40, hM40, hN40, hl40, hv40⟩ := hP 10 (by norm_num)
              interval_cases w40
              ·
                exact leaf M [1, 5, 7, 11] [6, 2, 3, 10, 0] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hM0
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM40
                      · exact hN 0 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd (by decide) hN40
              ·
                exact leaf M [1, 5, 7, 11] [6, 2, 3, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hM0
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM40)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 11] [6, 8, 3, 10] 4 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM40)
                  (by decide)
              · exact absurd (by decide) hN40
              ·
                obtain ⟨w41, hM41, hN41, hl41, hv41⟩ := hP 0 (by norm_num)
                interval_cases w41
                · exact absurd rfl hv41
                ·
                  exact leaf M [1, 0] [6, 2, 3, 4, 5] 2 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM41)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hM39)
                    (by decide)
                · exact absurd (by decide) hN41
                ·
                  exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 5] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM41
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hN 9 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hM39)
                    (by decide)
                ·
                  exact leaf M [1, 0, 4] [6, 2, 3, 10, 5] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM41
                        · exact hN 4 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hM40
                        · exact hM39)
                    (by decide)
                ·
                  obtain ⟨w42, hM42, hN42, hl42, hv42⟩ := hP 11 (by norm_num)
                  interval_cases w42
                  · exact absurd (by decide) hN42
                  · exact absurd (by decide) hN42
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11] 3 3 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM41
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM42)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 3, 4, 11] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM41
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM42)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11, 4] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM41
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM42
                          · exact hN 4 (by norm_num) 11 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10, 5, 7, 11] 5 7 0 4 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hN 0 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hN 9 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 1 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 8 (by decide)
                          · exact hN 8 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 10 (by decide)
                          · exact hM40
                          · exact hN 5 (by norm_num) 7 (by decide)
                          · exact hM0
                          · exact hM42)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11] 3 3 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM41
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM42)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11, 7] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM41
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM42
                          · exact hN 7 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11, 8] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM41
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM42
                          · exact hN 8 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM41
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM42)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11, 10, 4] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM41
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM42
                          · exact hN 10 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide))
                      (by decide)
                  · exact absurd rfl hv42
                · exact absurd (by decide) hN41
                ·
                  exact leaf M [1, 0, 7] [6, 2, 3, 4, 5] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM41
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hM39)
                    (by decide)
                ·
                  exact leaf M [1, 0, 8, 3, 10] [6, 2, 9, 4, 5] 5 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM41
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hN 9 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hM39)
                    (by decide)
                ·
                  exact leaf M [1, 0, 9, 4] [6, 2, 3, 10, 5] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM41
                        · exact hN 9 (by norm_num) 4 (by decide)
                        · exact hN 4 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hM40
                        · exact hM39)
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 2, 3, 4, 5] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM41
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hM39)
                    (by decide)
                ·
                  exact leaf M [1, 0, 11] [6, 2, 3, 4, 5] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM41
                        · exact hN 11 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hM39)
                    (by decide)
              ·
                exact leaf M [1, 0, 2, 11] [6, 8, 3, 10] 4 4 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM40)
                  (by decide)
              ·
                exact leaf M [1, 5, 2, 11] [6, 8, 3, 10, 7, 0] 4 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hM22
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM40
                      · exact hN 7 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 11] [6, 8, 3, 10] 4 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM40)
                  (by decide)
              ·
                exact leaf M [1, 0, 2, 11] [6, 8, 3, 10, 9] 4 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 2 (by decide)
                      · exact hM22
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM40
                      · exact hN 9 (by norm_num) 3 (by decide))
                  (by decide)
              · exact absurd rfl hv40
              ·
                exact leaf M [1, 5, 2, 9, 4] [6, 8, 3, 10, 11, 0] 5 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM40
                      · exact hN 11 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
            ·
              exact leaf M [1, 5, 3, 4] [6, 2, 11, 0] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM39
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            ·
              exact leaf M [1, 5, 4] [6, 2, 11, 0] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM39
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            · exact absurd rfl hv39
            ·
              exact leaf M [1, 0, 2, 11] [6, 8, 3, 4, 5] 4 5 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hM37
                    · exact hM39)
                (by decide)
            · exact absurd (by decide) hN39
            ·
              exact leaf M [1, 0, 2, 11] [6, 8, 3, 4, 5] 4 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 4 (by decide)
                    · exact hM37
                    · exact hM39)
                (by decide)
            ·
              exact leaf M [1, 5, 9, 4] [6, 2, 11, 0] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM39
                    · exact hN 9 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            ·
              exact leaf M [1, 5, 10] [6, 2, 11, 0] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hM39
                    · exact hN 10 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            ·
              obtain ⟨w43, hM43, hN43, hl43, hv43⟩ := hP 10 (by norm_num)
              interval_cases w43
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10, 0] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM43
                      · exact hN 0 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd (by decide) hN43
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM43)
                  (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10] 3 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM43)
                  (by decide)
              · exact absurd (by decide) hN43
              ·
                obtain ⟨w44, hM44, hN44, hl44, hv44⟩ := hP 0 (by norm_num)
                interval_cases w44
                · exact absurd rfl hv44
                ·
                  exact leaf M [1, 0] [6, 2, 3, 4, 5, 7] 2 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM44)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                · exact absurd (by decide) hN44
                ·
                  exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 5, 7] 4 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM44
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hN 9 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 4] [6, 2, 3, 10, 5, 7] 3 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM44
                        · exact hN 4 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hM43
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  obtain ⟨w45, hM45, hN45, hl45, hv45⟩ := hP 11 (by norm_num)
                  interval_cases w45
                  · exact absurd (by decide) hN45
                  · exact absurd (by decide) hN45
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11] 3 3 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM45)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 3, 4, 11] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM45)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11, 4] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM45
                          · exact hN 4 (by norm_num) 11 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10, 5, 11] 5 6 0 4 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hN 0 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hN 9 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 1 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 8 (by decide)
                          · exact hN 8 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 10 (by decide)
                          · exact hM43
                          · exact hM39
                          · exact hM45)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11] 3 3 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM45)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11, 7] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM45
                          · exact hN 7 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11, 8] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM45
                          · exact hN 8 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 9, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM45)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 5] [6, 2, 11, 10, 4] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 5 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM45
                          · exact hN 10 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide))
                      (by decide)
                  · exact absurd rfl hv45
                · exact absurd (by decide) hN44
                ·
                  obtain ⟨w46, hM46, hN46, hl46, hv46⟩ := hP 11 (by norm_num)
                  interval_cases w46
                  · exact absurd (by decide) hN46
                  · exact absurd (by decide) hN46
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 11] 3 3 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM46)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 3, 4, 11] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide)
                          · exact hM46)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 11, 4] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM46
                          · exact hN 4 (by norm_num) 11 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 11, 5] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM46
                          · exact hM39)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 11] 3 3 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM46)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10, 5, 7, 11] 5 7 0 5 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hN 0 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hN 9 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 1 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 8 (by decide)
                          · exact hN 8 (by norm_num) 3 (by decide)
                          · exact hN 3 (by norm_num) 10 (by decide)
                          · exact hM43
                          · exact hN 5 (by norm_num) 7 (by decide)
                          · exact hM0
                          · exact hM46)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 11, 8] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM46
                          · exact hN 8 (by norm_num) 2 (by decide))
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 9, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hN 2 (by norm_num) 9 (by decide)
                          · exact hM21
                          · exact hM46)
                      (by decide)
                  ·
                    exact leaf M [1, 0, 7] [6, 2, 11, 10, 4] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 1 (by norm_num) 0 (by decide)
                          · exact hM44
                          · exact hN 7 (by norm_num) 0 (by decide))
                      (by
                          intro k hk
                          interval_cases k
                          · exact hN 6 (by norm_num) 2 (by decide)
                          · exact hM22
                          · exact hM46
                          · exact hN 10 (by norm_num) 4 (by decide)
                          · exact hN 4 (by norm_num) 11 (by decide))
                      (by decide)
                  · exact absurd rfl hv46
                ·
                  exact leaf M [1, 0, 8, 3, 10] [6, 2, 9, 4, 5, 7] 5 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM44
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hN 9 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 9, 4] [6, 2, 3, 10, 5, 7] 4 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM44
                        · exact hN 9 (by norm_num) 4 (by decide)
                        · exact hN 4 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hM43
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 10] [6, 2, 3, 4, 5, 7] 3 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM44
                        · exact hN 10 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 11] [6, 2, 3, 4, 5, 7] 3 6 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM44
                        · exact hN 11 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hM37
                        · exact hN 5 (by norm_num) 7 (by decide)
                        · exact hN 7 (by norm_num) 2 (by decide))
                    (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10] 3 4 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM43)
                  (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM43
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 8, 3, 10] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM43)
                  (by decide)
              ·
                exact leaf M [1, 5, 11] [6, 2, 3, 10, 9] 3 5 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hM39
                      · exact hN 11 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM43
                      · exact hN 9 (by norm_num) 3 (by decide))
                  (by decide)
              · exact absurd rfl hv43
              ·
                exact leaf M [1, 5, 7, 2, 9, 4] [6, 8, 3, 10, 11, 0] 6 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 5 (by decide)
                      · exact hN 5 (by norm_num) 7 (by decide)
                      · exact hN 7 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 8 (by decide)
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM43
                      · exact hN 11 (by norm_num) 0 (by decide)
                      · exact hN 0 (by norm_num) 6 (by decide))
                  (by decide)
          ·
            exact leaf M [1, 7, 11] [6, 2, 3, 4, 5, 0] 3 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM38
                  · exact hM0
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hM37
                  · exact hN 5 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 8, 3, 4] [6, 2, 11, 0] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM38
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 9, 4] [6, 2, 11, 0] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM38
                  · exact hN 9 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 10] [6, 2, 11, 0] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM38
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 11] [6, 2, 3, 4, 5, 0] 2 6 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hM38
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hM37
                  · exact hN 5 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
        ·
          exact leaf M [1, 0, 2, 11] [6, 8, 3, 4] 4 4 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hN 11 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 4 (by decide)
                · exact hM37)
            (by decide)
        ·
          obtain ⟨w47, hM47, hN47, hl47, hv47⟩ := hP 5 (by norm_num)
          interval_cases w47
          · exact absurd (by decide) hN47
          ·
            exact leaf M [1, 5] [6, 2, 11, 0] 2 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM47)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 2, 11] [6, 8, 3, 4, 7, 0] 4 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM47
                  · exact hM22
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 8 (by decide)
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hM37
                  · exact hN 7 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 6 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 3, 4] [6, 2, 11, 0] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM47
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 4] [6, 2, 11, 0] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM47
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          · exact absurd rfl hv47
          ·
            obtain ⟨w48, hM48, hN48, hl48, hv48⟩ := hP 10 (by norm_num)
            interval_cases w48
            ·
              exact leaf M [1, 5, 7, 11] [6, 2, 3, 10, 0] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hN 5 (by norm_num) 7 (by decide)
                    · exact hM0
                    · exact hN 11 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM48
                    · exact hN 0 (by norm_num) 2 (by decide))
                (by decide)
            · exact absurd (by decide) hN48
            ·
              exact leaf M [1, 5, 7, 11] [6, 2, 3, 10] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hN 5 (by norm_num) 7 (by decide)
                    · exact hM0
                    · exact hN 11 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM48)
                (by decide)
            ·
              exact leaf M [1, 0, 2, 11] [6, 8, 3, 10] 4 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM48)
                (by decide)
            · exact absurd (by decide) hN48
            ·
              exact leaf M [1, 0, 2, 11] [6, 8, 3, 10, 5] 4 5 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM48
                    · exact hM47)
                (by decide)
            ·
              exact leaf M [1, 0, 2, 11] [6, 8, 3, 10] 4 4 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM48)
                (by decide)
            ·
              obtain ⟨w49, hM49, hN49, hl49, hv49⟩ := hP 0 (by norm_num)
              interval_cases w49
              · exact absurd rfl hv49
              ·
                exact leaf M [1, 0] [6, 2, 3, 4, 7] 2 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM49)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM37
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd (by decide) hN49
              ·
                exact leaf M [1, 0, 3, 10] [6, 2, 9, 4, 7] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM49
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM37
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 4] [6, 2, 3, 10, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM49
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM48
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 5] [6, 2, 3, 4, 7] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM49
                      · exact hN 5 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM37
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              · exact absurd (by decide) hN49
              ·
                obtain ⟨w50, hM50, hN50, hl50, hv50⟩ := hP 11 (by norm_num)
                interval_cases w50
                · exact absurd (by decide) hN50
                · exact absurd (by decide) hN50
                ·
                  exact leaf M [1, 0, 7] [6, 2, 11] 3 3 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM49
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM50)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 3, 4, 11] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM49
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 4 (by decide)
                        · exact hN 4 (by norm_num) 11 (by decide)
                        · exact hM50)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 11, 4] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM49
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM50
                        · exact hN 4 (by norm_num) 11 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 11, 5] 3 4 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM49
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM50
                        · exact hM47)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 11] 3 3 1 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM49
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM50)
                    (by decide)
                ·
                  exact leaf M [1, 0, 2, 9, 4] [6, 8, 3, 10, 7, 11] 5 6 0 4 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hN 0 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hN 9 (by norm_num) 4 (by decide)
                        · exact hN 4 (by norm_num) 1 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 8 (by decide)
                        · exact hN 8 (by norm_num) 3 (by decide)
                        · exact hN 3 (by norm_num) 10 (by decide)
                        · exact hM48
                        · exact hM0
                        · exact hM50)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 11, 8] 3 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM49
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM50
                        · exact hN 8 (by norm_num) 2 (by decide))
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 9, 11] 3 4 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM49
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hN 2 (by norm_num) 9 (by decide)
                        · exact hM21
                        · exact hM50)
                    (by decide)
                ·
                  exact leaf M [1, 0, 7] [6, 2, 11, 10, 4] 3 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 1 (by norm_num) 0 (by decide)
                        · exact hM49
                        · exact hN 7 (by norm_num) 0 (by decide))
                    (by
                        intro k hk
                        interval_cases k
                        · exact hN 6 (by norm_num) 2 (by decide)
                        · exact hM22
                        · exact hM50
                        · exact hN 10 (by norm_num) 4 (by decide)
                        · exact hN 4 (by norm_num) 11 (by decide))
                    (by decide)
                · exact absurd rfl hv50
              ·
                exact leaf M [1, 0, 8, 3, 10] [6, 2, 9, 4, 7] 5 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM49
                      · exact hN 8 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 9 (by decide)
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hM37
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 9, 4] [6, 2, 3, 10, 7] 4 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM49
                      · exact hN 9 (by norm_num) 4 (by decide)
                      · exact hN 4 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 10 (by decide)
                      · exact hM48
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 10] [6, 2, 3, 4, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM49
                      · exact hN 10 (by norm_num) 1 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM37
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
              ·
                exact leaf M [1, 0, 11] [6, 2, 3, 4, 7] 3 5 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 1 (by norm_num) 0 (by decide)
                      · exact hM49
                      · exact hN 11 (by norm_num) 0 (by decide))
                  (by
                      intro k hk
                      interval_cases k
                      · exact hN 6 (by norm_num) 2 (by decide)
                      · exact hN 2 (by norm_num) 3 (by decide)
                      · exact hN 3 (by norm_num) 4 (by decide)
                      · exact hM37
                      · exact hN 7 (by norm_num) 2 (by decide))
                  (by decide)
            ·
              exact leaf M [1, 0, 2, 11] [6, 8, 3, 10] 4 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM48)
                (by decide)
            ·
              exact leaf M [1, 0, 2, 11] [6, 8, 3, 10, 9] 4 5 1 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 2 (by decide)
                    · exact hM22
                    · exact hN 11 (by norm_num) 0 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM48
                    · exact hN 9 (by norm_num) 3 (by decide))
                (by decide)
            · exact absurd rfl hv48
            ·
              exact leaf M [1, 5, 7, 2, 9, 4] [6, 8, 3, 10, 11, 0] 6 6 0 0 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 1 (by norm_num) 5 (by decide)
                    · exact hN 5 (by norm_num) 7 (by decide)
                    · exact hN 7 (by norm_num) 2 (by decide)
                    · exact hN 2 (by norm_num) 9 (by decide)
                    · exact hN 9 (by norm_num) 4 (by decide)
                    · exact hN 4 (by norm_num) 1 (by decide))
                (by
                    intro k hk
                    interval_cases k
                    · exact hN 6 (by norm_num) 8 (by decide)
                    · exact hN 8 (by norm_num) 3 (by decide)
                    · exact hN 3 (by norm_num) 10 (by decide)
                    · exact hM48
                    · exact hN 11 (by norm_num) 0 (by decide)
                    · exact hN 0 (by norm_num) 6 (by decide))
                (by decide)
          · exact absurd (by decide) hN47
          ·
            exact leaf M [1, 5, 8, 3, 4] [6, 2, 11, 0] 5 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM47
                  · exact hN 8 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 9, 4] [6, 2, 11, 0] 4 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM47
                  · exact hN 9 (by norm_num) 4 (by decide)
                  · exact hN 4 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 10] [6, 2, 11, 0] 3 4 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM47
                  · exact hN 10 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hM22
                  · exact hN 11 (by norm_num) 0 (by decide)
                  · exact hN 0 (by norm_num) 2 (by decide))
              (by decide)
          ·
            exact leaf M [1, 5, 11] [6, 2, 3, 4, 7] 3 5 0 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 1 (by norm_num) 5 (by decide)
                  · exact hM47
                  · exact hN 11 (by norm_num) 1 (by decide))
              (by
                  intro k hk
                  interval_cases k
                  · exact hN 6 (by norm_num) 2 (by decide)
                  · exact hN 2 (by norm_num) 3 (by decide)
                  · exact hN 3 (by norm_num) 4 (by decide)
                  · exact hM37
                  · exact hN 7 (by norm_num) 2 (by decide))
              (by decide)
        ·
          exact leaf M [1, 0, 2, 11] [6, 8, 3, 4] 4 4 1 1 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hN 11 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 4 (by decide)
                · exact hM37)
            (by decide)
        ·
          exact leaf M [1, 5, 7, 11] [6, 2, 9, 4] 4 4 0 2 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 5 (by decide)
                · exact hN 5 (by norm_num) 7 (by decide)
                · exact hM0
                · exact hN 11 (by norm_num) 1 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 2 (by decide)
                · exact hN 2 (by norm_num) 9 (by decide)
                · exact hN 9 (by norm_num) 4 (by decide)
                · exact hM37)
            (by decide)
        ·
          exact leaf M [1, 0, 2, 11] [6, 8, 3, 4, 10] 4 5 1 3 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by
                intro k hk
                interval_cases k
                · exact hN 1 (by norm_num) 0 (by decide)
                · exact hN 0 (by norm_num) 2 (by decide)
                · exact hM22
                · exact hN 11 (by norm_num) 0 (by decide))
            (by
                intro k hk
                interval_cases k
                · exact hN 6 (by norm_num) 8 (by decide)
                · exact hN 8 (by norm_num) 3 (by decide)
                · exact hN 3 (by norm_num) 4 (by decide)
                · exact hM37
                · exact hN 10 (by norm_num) 4 (by decide))
            (by decide)
        · exact absurd (by decide) hN37

