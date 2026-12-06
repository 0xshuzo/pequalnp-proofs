import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27535

private def ren (a b x : Fin 3) : Fin 3 :=
  if x = a then 0 else if x = b then 1 else 2

private theorem ren_ne :
    ∀ a b x y : Fin 3, a ≠ b → x ≠ y →
      ren a b x ≠ ren a b y := by
  decide

private theorem ren_first :
    ∀ a b : Fin 3, ren a b a = 0 := by
  decide

private theorem ren_second :
    ∀ a b : Fin 3, a ≠ b → ren a b b = 1 := by
  decide

private theorem ren_third :
    ∀ a b c : Fin 3, a ≠ c → b ≠ c → ren a b c = 2 := by
  decide

private theorem colors :
    ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by
  decide

private theorem two (a b c : Fin 3) (h : b ≠ c) :
    a ≠ b ∨ a ≠ c := by
  by_cases hb : a = b
  · exact Or.inr (fun hc => h (hb.symm.trans hc))
  · exact Or.inl hb

private theorem edge (a b c : Fin 3) (h : a ≠ b) :
    a ≠ c ∨ b ≠ c := by
  by_cases ha : a = c
  · exact Or.inr (fun hb => h (ha.trans hb.symm))
  · exact Or.inl ha

private def certLit (p : Nat → Prop) (l : Nat) : Prop :=
  if l % 2 = 0 then p (l / 2) else ¬ p (l / 2)

private def certFlip (l : Nat) : Nat :=
  if l % 2 = 0 then l + 1 else l - 1

private theorem flip_iff (p : Nat → Prop) (l : Nat) :
    certLit p (certFlip l) ↔ ¬ certLit p l := by
  classical
  have hp : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hp with h | h
  · have hm : (l + 1) % 2 = 1 := by omega
    have hd : (l + 1) / 2 = l / 2 := by omega
    simp [certFlip, certLit, h, hm, hd]
  · have h0 : l % 2 ≠ 0 := by omega
    have hm : (l - 1) % 2 = 0 := by omega
    have hd : (l - 1) / 2 = l / 2 := by omega
    simp [certFlip, certLit, h0, hm, hd]

private def certSat (p : Nat → Prop) (c : List Nat) : Prop :=
  ∃ l ∈ c, certLit p l

private def allSat (p : Nat → Prop)
    (cs : List (List Nat)) : Prop :=
  ∀ c ∈ cs, certSat p c

private theorem sat1 {p : Nat → Prop} {a : Nat}
    (h : certLit p a) : certSat p [a] :=
  ⟨a, by simp, h⟩

private theorem sat2 {p : Nat → Prop} {a b : Nat}
    (h : certLit p a ∨ certLit p b) : certSat p [a, b] := by
  rcases h with h | h
  · exact ⟨a, by simp, h⟩
  · exact ⟨b, by simp, h⟩

private theorem sat3 {p : Nat → Prop} {a b c : Nat}
    (h : certLit p a ∨ certLit p b ∨ certLit p c) :
    certSat p [a, b, c] := by
  rcases h with h | h | h
  · exact ⟨a, by simp, h⟩
  · exact ⟨b, by simp, h⟩
  · exact ⟨c, by simp, h⟩

private theorem cn {p : Nat → Prop} : allSat p [] := by
  simp [allSat]

private theorem cc {p : Nat → Prop}
    {c : List Nat} {cs : List (List Nat)}
    (hc : certSat p c) (hs : allSat p cs) :
    allSat p (c :: cs) := by
  intro d hd
  rcases List.mem_cons.mp hd with he | hm
  · subst d
    exact hc
  · exact hs d hm

private def checkRup : List (List Nat) → List Nat → Bool
  | [], _ => false
  | c :: cs, known =>
      match c.filter (fun j => decide (certFlip j ∉ known)) with
      | [] => true
      | [a] => checkRup cs (a :: known)
      | _ => false

private theorem check_bad {p : Nat → Prop}
    (cs : List (List Nat)) :
    ∀ known : List Nat,
      (∀ l ∈ known, certLit p l) →
      allSat p cs →
      checkRup cs known = true → False := by
  induction cs with
  | nil =>
    intro known hk hs h
    simp [checkRup] at h
  | cons c cs ih =>
    intro known hk hs h
    have hc : certSat p c := hs c (by simp)
    have hs' : allSat p cs := by
      intro d hd
      exact hs d (List.mem_cons.mpr (Or.inr hd))
    obtain ⟨l, hl, ht⟩ := hc
    have hn : certFlip l ∉ known := by
      intro hm
      exact (flip_iff p l).mp (hk _ hm) ht
    have hm :
        l ∈ c.filter (fun j => decide (certFlip j ∉ known)) := by
      exact List.mem_filter.mpr ⟨hl, decide_eq_true hn⟩
    cases hf : c.filter (fun j => decide (certFlip j ∉ known)) with
    | nil =>
      rw [hf] at hm
      simp at hm
    | cons a rest =>
      cases rest with
      | nil =>
        have he : l = a := by
          rw [hf] at hm
          simpa only [List.mem_singleton] using hm
        have ha : certLit p a := he ▸ ht
        refine ih (a :: known) ?_ hs' ?_
        · intro j hj
          rcases List.mem_cons.mp hj with hja | hj
          · subst j
            exact ha
          · exact hk j hj
        · simpa only [checkRup, hf] using h
      | cons b rest =>
        rw [checkRup, hf] at h <;> cases h

private theorem rup {p : Nat → Prop}
    (c : List Nat) {cs : List (List Nat)}
    (hs : allSat p cs)
    (h : checkRup cs (c.map certFlip) = true) :
    certSat p c := by
  classical
  by_contra hn
  refine check_bad (p := p) cs (c.map certFlip) ?_ hs h
  intro j hj
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hj
  apply (flip_iff p l).mpr
  intro ht
  exact hn ⟨l, hl, ht⟩

private theorem certUnsat {p : Nat → Prop}
    (h : certSat p []) : False := by
  obtain ⟨l, hl, ht⟩ := h
  simpa using hl

end PEqualNP.Outside.L_lib_27535

open PEqualNP.Outside.L_lib_27535

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 8192 in

theorem PEqualNP.Outside.L_lib_27535 : (
 ∀ (E : List (ℕ × ℕ)),
   E = [(0, 4), (0, 11), (0, 14), (0, 24), (1, 8), (1, 20), (1, 38), (1, 39), (2, 8), (2, 33), (2, 38), (2, 41), (3, 13), (3, 17), (3, 27), (3, 43), (4, 7), (4, 14), (5, 24), (5, 32), (5, 37), (6, 15), (6, 30), (6, 33), (6, 41), (7, 14), (7, 35), (8, 19), (9, 10), (9, 18), (9, 20), (9, 38), (10, 22), (10, 26), (10, 40), (11, 35), (11, 37), (12, 15), (12, 29), (12, 30), (12, 31), (13, 18), (13, 23), (13, 34), (15, 23), (15, 34), (16, 27), (16, 28), (16, 36), (16, 44), (17, 18), (17, 20), (17, 25), (18, 26), (19, 24), (19, 29), (19, 30), (19, 33), (19, 39), (19, 42), (20, 21), (21, 25), (21, 39), (21, 42), (22, 38), (22, 41), (22, 43), (23, 41), (23, 43), (24, 35), (24, 36), (25, 27), (25, 44), (26, 28), (26, 34), (27, 40), (28, 31), (28, 40), (29, 36), (31, 34), (31, 36), (32, 37), (32, 44), (40, 43), (42, 44)] →
   ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
 ) := by
  intro E he
  subst E
  rintro ⟨raw, hraw⟩
  have hab : raw 0 ≠ raw 4 := hraw (0, 4) (by decide)
  have hac : raw 0 ≠ raw 14 := hraw (0, 14) (by decide)
  have hbc : raw 4 ≠ raw 14 := hraw (4, 14) (by decide)
  let col : ℕ → Fin 3 := fun v => ren (raw 0) (raw 4) (raw v)
  let p (i : ℕ) : Prop := col (i / 3) = ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  have e0_11 : col 0 ≠ col 11 := ren_ne (raw 0) (raw 4) (raw 0) (raw 11) hab (hraw (0, 11) (by decide))
  have e0_24 : col 0 ≠ col 24 := ren_ne (raw 0) (raw 4) (raw 0) (raw 24) hab (hraw (0, 24) (by decide))
  have e1_8 : col 1 ≠ col 8 := ren_ne (raw 0) (raw 4) (raw 1) (raw 8) hab (hraw (1, 8) (by decide))
  have e1_20 : col 1 ≠ col 20 := ren_ne (raw 0) (raw 4) (raw 1) (raw 20) hab (hraw (1, 20) (by decide))
  have e1_38 : col 1 ≠ col 38 := ren_ne (raw 0) (raw 4) (raw 1) (raw 38) hab (hraw (1, 38) (by decide))
  have e1_39 : col 1 ≠ col 39 := ren_ne (raw 0) (raw 4) (raw 1) (raw 39) hab (hraw (1, 39) (by decide))
  have e2_8 : col 2 ≠ col 8 := ren_ne (raw 0) (raw 4) (raw 2) (raw 8) hab (hraw (2, 8) (by decide))
  have e2_33 : col 2 ≠ col 33 := ren_ne (raw 0) (raw 4) (raw 2) (raw 33) hab (hraw (2, 33) (by decide))
  have e2_38 : col 2 ≠ col 38 := ren_ne (raw 0) (raw 4) (raw 2) (raw 38) hab (hraw (2, 38) (by decide))
  have e2_41 : col 2 ≠ col 41 := ren_ne (raw 0) (raw 4) (raw 2) (raw 41) hab (hraw (2, 41) (by decide))
  have e3_13 : col 3 ≠ col 13 := ren_ne (raw 0) (raw 4) (raw 3) (raw 13) hab (hraw (3, 13) (by decide))
  have e3_17 : col 3 ≠ col 17 := ren_ne (raw 0) (raw 4) (raw 3) (raw 17) hab (hraw (3, 17) (by decide))
  have e3_27 : col 3 ≠ col 27 := ren_ne (raw 0) (raw 4) (raw 3) (raw 27) hab (hraw (3, 27) (by decide))
  have e3_43 : col 3 ≠ col 43 := ren_ne (raw 0) (raw 4) (raw 3) (raw 43) hab (hraw (3, 43) (by decide))
  have e4_7 : col 4 ≠ col 7 := ren_ne (raw 0) (raw 4) (raw 4) (raw 7) hab (hraw (4, 7) (by decide))
  have e5_24 : col 5 ≠ col 24 := ren_ne (raw 0) (raw 4) (raw 5) (raw 24) hab (hraw (5, 24) (by decide))
  have e5_32 : col 5 ≠ col 32 := ren_ne (raw 0) (raw 4) (raw 5) (raw 32) hab (hraw (5, 32) (by decide))
  have e5_37 : col 5 ≠ col 37 := ren_ne (raw 0) (raw 4) (raw 5) (raw 37) hab (hraw (5, 37) (by decide))
  have e6_15 : col 6 ≠ col 15 := ren_ne (raw 0) (raw 4) (raw 6) (raw 15) hab (hraw (6, 15) (by decide))
  have e6_30 : col 6 ≠ col 30 := ren_ne (raw 0) (raw 4) (raw 6) (raw 30) hab (hraw (6, 30) (by decide))
  have e6_33 : col 6 ≠ col 33 := ren_ne (raw 0) (raw 4) (raw 6) (raw 33) hab (hraw (6, 33) (by decide))
  have e6_41 : col 6 ≠ col 41 := ren_ne (raw 0) (raw 4) (raw 6) (raw 41) hab (hraw (6, 41) (by decide))
  have e7_14 : col 7 ≠ col 14 := ren_ne (raw 0) (raw 4) (raw 7) (raw 14) hab (hraw (7, 14) (by decide))
  have e7_35 : col 7 ≠ col 35 := ren_ne (raw 0) (raw 4) (raw 7) (raw 35) hab (hraw (7, 35) (by decide))
  have e8_19 : col 8 ≠ col 19 := ren_ne (raw 0) (raw 4) (raw 8) (raw 19) hab (hraw (8, 19) (by decide))
  have e9_10 : col 9 ≠ col 10 := ren_ne (raw 0) (raw 4) (raw 9) (raw 10) hab (hraw (9, 10) (by decide))
  have e9_18 : col 9 ≠ col 18 := ren_ne (raw 0) (raw 4) (raw 9) (raw 18) hab (hraw (9, 18) (by decide))
  have e9_20 : col 9 ≠ col 20 := ren_ne (raw 0) (raw 4) (raw 9) (raw 20) hab (hraw (9, 20) (by decide))
  have e9_38 : col 9 ≠ col 38 := ren_ne (raw 0) (raw 4) (raw 9) (raw 38) hab (hraw (9, 38) (by decide))
  have e10_22 : col 10 ≠ col 22 := ren_ne (raw 0) (raw 4) (raw 10) (raw 22) hab (hraw (10, 22) (by decide))
  have e10_26 : col 10 ≠ col 26 := ren_ne (raw 0) (raw 4) (raw 10) (raw 26) hab (hraw (10, 26) (by decide))
  have e10_40 : col 10 ≠ col 40 := ren_ne (raw 0) (raw 4) (raw 10) (raw 40) hab (hraw (10, 40) (by decide))
  have e11_35 : col 11 ≠ col 35 := ren_ne (raw 0) (raw 4) (raw 11) (raw 35) hab (hraw (11, 35) (by decide))
  have e11_37 : col 11 ≠ col 37 := ren_ne (raw 0) (raw 4) (raw 11) (raw 37) hab (hraw (11, 37) (by decide))
  have e12_15 : col 12 ≠ col 15 := ren_ne (raw 0) (raw 4) (raw 12) (raw 15) hab (hraw (12, 15) (by decide))
  have e12_29 : col 12 ≠ col 29 := ren_ne (raw 0) (raw 4) (raw 12) (raw 29) hab (hraw (12, 29) (by decide))
  have e12_30 : col 12 ≠ col 30 := ren_ne (raw 0) (raw 4) (raw 12) (raw 30) hab (hraw (12, 30) (by decide))
  have e12_31 : col 12 ≠ col 31 := ren_ne (raw 0) (raw 4) (raw 12) (raw 31) hab (hraw (12, 31) (by decide))
  have e13_18 : col 13 ≠ col 18 := ren_ne (raw 0) (raw 4) (raw 13) (raw 18) hab (hraw (13, 18) (by decide))
  have e13_23 : col 13 ≠ col 23 := ren_ne (raw 0) (raw 4) (raw 13) (raw 23) hab (hraw (13, 23) (by decide))
  have e13_34 : col 13 ≠ col 34 := ren_ne (raw 0) (raw 4) (raw 13) (raw 34) hab (hraw (13, 34) (by decide))
  have e15_23 : col 15 ≠ col 23 := ren_ne (raw 0) (raw 4) (raw 15) (raw 23) hab (hraw (15, 23) (by decide))
  have e15_34 : col 15 ≠ col 34 := ren_ne (raw 0) (raw 4) (raw 15) (raw 34) hab (hraw (15, 34) (by decide))
  have e16_27 : col 16 ≠ col 27 := ren_ne (raw 0) (raw 4) (raw 16) (raw 27) hab (hraw (16, 27) (by decide))
  have e16_28 : col 16 ≠ col 28 := ren_ne (raw 0) (raw 4) (raw 16) (raw 28) hab (hraw (16, 28) (by decide))
  have e16_36 : col 16 ≠ col 36 := ren_ne (raw 0) (raw 4) (raw 16) (raw 36) hab (hraw (16, 36) (by decide))
  have e16_44 : col 16 ≠ col 44 := ren_ne (raw 0) (raw 4) (raw 16) (raw 44) hab (hraw (16, 44) (by decide))
  have e17_18 : col 17 ≠ col 18 := ren_ne (raw 0) (raw 4) (raw 17) (raw 18) hab (hraw (17, 18) (by decide))
  have e17_20 : col 17 ≠ col 20 := ren_ne (raw 0) (raw 4) (raw 17) (raw 20) hab (hraw (17, 20) (by decide))
  have e17_25 : col 17 ≠ col 25 := ren_ne (raw 0) (raw 4) (raw 17) (raw 25) hab (hraw (17, 25) (by decide))
  have e18_26 : col 18 ≠ col 26 := ren_ne (raw 0) (raw 4) (raw 18) (raw 26) hab (hraw (18, 26) (by decide))
  have e19_24 : col 19 ≠ col 24 := ren_ne (raw 0) (raw 4) (raw 19) (raw 24) hab (hraw (19, 24) (by decide))
  have e19_29 : col 19 ≠ col 29 := ren_ne (raw 0) (raw 4) (raw 19) (raw 29) hab (hraw (19, 29) (by decide))
  have e19_30 : col 19 ≠ col 30 := ren_ne (raw 0) (raw 4) (raw 19) (raw 30) hab (hraw (19, 30) (by decide))
  have e19_33 : col 19 ≠ col 33 := ren_ne (raw 0) (raw 4) (raw 19) (raw 33) hab (hraw (19, 33) (by decide))
  have e19_39 : col 19 ≠ col 39 := ren_ne (raw 0) (raw 4) (raw 19) (raw 39) hab (hraw (19, 39) (by decide))
  have e19_42 : col 19 ≠ col 42 := ren_ne (raw 0) (raw 4) (raw 19) (raw 42) hab (hraw (19, 42) (by decide))
  have e20_21 : col 20 ≠ col 21 := ren_ne (raw 0) (raw 4) (raw 20) (raw 21) hab (hraw (20, 21) (by decide))
  have e21_25 : col 21 ≠ col 25 := ren_ne (raw 0) (raw 4) (raw 21) (raw 25) hab (hraw (21, 25) (by decide))
  have e21_39 : col 21 ≠ col 39 := ren_ne (raw 0) (raw 4) (raw 21) (raw 39) hab (hraw (21, 39) (by decide))
  have e21_42 : col 21 ≠ col 42 := ren_ne (raw 0) (raw 4) (raw 21) (raw 42) hab (hraw (21, 42) (by decide))
  have e22_38 : col 22 ≠ col 38 := ren_ne (raw 0) (raw 4) (raw 22) (raw 38) hab (hraw (22, 38) (by decide))
  have e22_41 : col 22 ≠ col 41 := ren_ne (raw 0) (raw 4) (raw 22) (raw 41) hab (hraw (22, 41) (by decide))
  have e22_43 : col 22 ≠ col 43 := ren_ne (raw 0) (raw 4) (raw 22) (raw 43) hab (hraw (22, 43) (by decide))
  have e23_41 : col 23 ≠ col 41 := ren_ne (raw 0) (raw 4) (raw 23) (raw 41) hab (hraw (23, 41) (by decide))
  have e23_43 : col 23 ≠ col 43 := ren_ne (raw 0) (raw 4) (raw 23) (raw 43) hab (hraw (23, 43) (by decide))
  have e24_35 : col 24 ≠ col 35 := ren_ne (raw 0) (raw 4) (raw 24) (raw 35) hab (hraw (24, 35) (by decide))
  have e24_36 : col 24 ≠ col 36 := ren_ne (raw 0) (raw 4) (raw 24) (raw 36) hab (hraw (24, 36) (by decide))
  have e25_27 : col 25 ≠ col 27 := ren_ne (raw 0) (raw 4) (raw 25) (raw 27) hab (hraw (25, 27) (by decide))
  have e25_44 : col 25 ≠ col 44 := ren_ne (raw 0) (raw 4) (raw 25) (raw 44) hab (hraw (25, 44) (by decide))
  have e26_28 : col 26 ≠ col 28 := ren_ne (raw 0) (raw 4) (raw 26) (raw 28) hab (hraw (26, 28) (by decide))
  have e26_34 : col 26 ≠ col 34 := ren_ne (raw 0) (raw 4) (raw 26) (raw 34) hab (hraw (26, 34) (by decide))
  have e27_40 : col 27 ≠ col 40 := ren_ne (raw 0) (raw 4) (raw 27) (raw 40) hab (hraw (27, 40) (by decide))
  have e28_31 : col 28 ≠ col 31 := ren_ne (raw 0) (raw 4) (raw 28) (raw 31) hab (hraw (28, 31) (by decide))
  have e28_40 : col 28 ≠ col 40 := ren_ne (raw 0) (raw 4) (raw 28) (raw 40) hab (hraw (28, 40) (by decide))
  have e29_36 : col 29 ≠ col 36 := ren_ne (raw 0) (raw 4) (raw 29) (raw 36) hab (hraw (29, 36) (by decide))
  have e31_34 : col 31 ≠ col 34 := ren_ne (raw 0) (raw 4) (raw 31) (raw 34) hab (hraw (31, 34) (by decide))
  have e31_36 : col 31 ≠ col 36 := ren_ne (raw 0) (raw 4) (raw 31) (raw 36) hab (hraw (31, 36) (by decide))
  have e32_37 : col 32 ≠ col 37 := ren_ne (raw 0) (raw 4) (raw 32) (raw 37) hab (hraw (32, 37) (by decide))
  have e32_44 : col 32 ≠ col 44 := ren_ne (raw 0) (raw 4) (raw 32) (raw 44) hab (hraw (32, 44) (by decide))
  have e40_43 : col 40 ≠ col 43 := ren_ne (raw 0) (raw 4) (raw 40) (raw 43) hab (hraw (40, 43) (by decide))
  have e42_44 : col 42 ≠ col 44 := ren_ne (raw 0) (raw 4) (raw 42) (raw 44) hab (hraw (42, 44) (by decide))
  have c0 : certSat p [6,8,10] := sat3 (p := p) (colors (col 1))
  have c1 : certSat p [7,11] := sat2 (p := p) (two (col 1) 0 2 (by decide))
  have c2 : certSat p [9,11] := sat2 (p := p) (two (col 1) 1 2 (by decide))
  have c3 : certSat p [12,14,16] := sat3 (p := p) (colors (col 2))
  have c4 : certSat p [13,15] := sat2 (p := p) (two (col 2) 0 1 (by decide))
  have c5 : certSat p [13,17] := sat2 (p := p) (two (col 2) 0 2 (by decide))
  have c6 : certSat p [15,17] := sat2 (p := p) (two (col 2) 1 2 (by decide))
  have c7 : certSat p [18,20,22] := sat3 (p := p) (colors (col 3))
  have c8 : certSat p [19,21] := sat2 (p := p) (two (col 3) 0 1 (by decide))
  have c9 : certSat p [19,23] := sat2 (p := p) (two (col 3) 0 2 (by decide))
  have c10 : certSat p [21,23] := sat2 (p := p) (two (col 3) 1 2 (by decide))
  have c11 : certSat p [30,32,34] := sat3 (p := p) (colors (col 5))
  have c12 : certSat p [36,38,40] := sat3 (p := p) (colors (col 6))
  have c13 : certSat p [37,39] := sat2 (p := p) (two (col 6) 0 1 (by decide))
  have c14 : certSat p [37,41] := sat2 (p := p) (two (col 6) 0 2 (by decide))
  have c15 : certSat p [42,44,46] := sat3 (p := p) (colors (col 7))
  have c16 : certSat p [48,50,52] := sat3 (p := p) (colors (col 8))
  have c17 : certSat p [54,56,58] := sat3 (p := p) (colors (col 9))
  have c18 : certSat p [55,57] := sat2 (p := p) (two (col 9) 0 1 (by decide))
  have c19 : certSat p [55,59] := sat2 (p := p) (two (col 9) 0 2 (by decide))
  have c20 : certSat p [60,62,64] := sat3 (p := p) (colors (col 10))
  have c21 : certSat p [61,63] := sat2 (p := p) (two (col 10) 0 1 (by decide))
  have c22 : certSat p [61,65] := sat2 (p := p) (two (col 10) 0 2 (by decide))
  have c23 : certSat p [63,65] := sat2 (p := p) (two (col 10) 1 2 (by decide))
  have c24 : certSat p [66,68,70] := sat3 (p := p) (colors (col 11))
  have c25 : certSat p [72,74,76] := sat3 (p := p) (colors (col 12))
  have c26 : certSat p [78,80,82] := sat3 (p := p) (colors (col 13))
  have c27 : certSat p [79,81] := sat2 (p := p) (two (col 13) 0 1 (by decide))
  have c28 : certSat p [81,83] := sat2 (p := p) (two (col 13) 1 2 (by decide))
  have c29 : certSat p [90,92,94] := sat3 (p := p) (colors (col 15))
  have c30 : certSat p [91,93] := sat2 (p := p) (two (col 15) 0 1 (by decide))
  have c31 : certSat p [93,95] := sat2 (p := p) (two (col 15) 1 2 (by decide))
  have c32 : certSat p [96,98,100] := sat3 (p := p) (colors (col 16))
  have c33 : certSat p [97,99] := sat2 (p := p) (two (col 16) 0 1 (by decide))
  have c34 : certSat p [97,101] := sat2 (p := p) (two (col 16) 0 2 (by decide))
  have c35 : certSat p [99,101] := sat2 (p := p) (two (col 16) 1 2 (by decide))
  have c36 : certSat p [102,104,106] := sat3 (p := p) (colors (col 17))
  have c37 : certSat p [103,105] := sat2 (p := p) (two (col 17) 0 1 (by decide))
  have c38 : certSat p [103,107] := sat2 (p := p) (two (col 17) 0 2 (by decide))
  have c39 : certSat p [105,107] := sat2 (p := p) (two (col 17) 1 2 (by decide))
  have c40 : certSat p [108,110,112] := sat3 (p := p) (colors (col 18))
  have c41 : certSat p [109,111] := sat2 (p := p) (two (col 18) 0 1 (by decide))
  have c42 : certSat p [109,113] := sat2 (p := p) (two (col 18) 0 2 (by decide))
  have c43 : certSat p [111,113] := sat2 (p := p) (two (col 18) 1 2 (by decide))
  have c44 : certSat p [114,116,118] := sat3 (p := p) (colors (col 19))
  have c45 : certSat p [115,117] := sat2 (p := p) (two (col 19) 0 1 (by decide))
  have c46 : certSat p [115,119] := sat2 (p := p) (two (col 19) 0 2 (by decide))
  have c47 : certSat p [117,119] := sat2 (p := p) (two (col 19) 1 2 (by decide))
  have c48 : certSat p [120,122,124] := sat3 (p := p) (colors (col 20))
  have c49 : certSat p [121,123] := sat2 (p := p) (two (col 20) 0 1 (by decide))
  have c50 : certSat p [121,125] := sat2 (p := p) (two (col 20) 0 2 (by decide))
  have c51 : certSat p [123,125] := sat2 (p := p) (two (col 20) 1 2 (by decide))
  have c52 : certSat p [126,128,130] := sat3 (p := p) (colors (col 21))
  have c53 : certSat p [127,129] := sat2 (p := p) (two (col 21) 0 1 (by decide))
  have c54 : certSat p [129,131] := sat2 (p := p) (two (col 21) 1 2 (by decide))
  have c55 : certSat p [132,134,136] := sat3 (p := p) (colors (col 22))
  have c56 : certSat p [133,135] := sat2 (p := p) (two (col 22) 0 1 (by decide))
  have c57 : certSat p [133,137] := sat2 (p := p) (two (col 22) 0 2 (by decide))
  have c58 : certSat p [135,137] := sat2 (p := p) (two (col 22) 1 2 (by decide))
  have c59 : certSat p [138,140,142] := sat3 (p := p) (colors (col 23))
  have c60 : certSat p [139,141] := sat2 (p := p) (two (col 23) 0 1 (by decide))
  have c61 : certSat p [139,143] := sat2 (p := p) (two (col 23) 0 2 (by decide))
  have c62 : certSat p [141,143] := sat2 (p := p) (two (col 23) 1 2 (by decide))
  have c63 : certSat p [144,146,148] := sat3 (p := p) (colors (col 24))
  have c64 : certSat p [150,152,154] := sat3 (p := p) (colors (col 25))
  have c65 : certSat p [151,155] := sat2 (p := p) (two (col 25) 0 2 (by decide))
  have c66 : certSat p [156,158,160] := sat3 (p := p) (colors (col 26))
  have c67 : certSat p [157,161] := sat2 (p := p) (two (col 26) 0 2 (by decide))
  have c68 : certSat p [159,161] := sat2 (p := p) (two (col 26) 1 2 (by decide))
  have c69 : certSat p [162,164,166] := sat3 (p := p) (colors (col 27))
  have c70 : certSat p [163,165] := sat2 (p := p) (two (col 27) 0 1 (by decide))
  have c71 : certSat p [163,167] := sat2 (p := p) (two (col 27) 0 2 (by decide))
  have c72 : certSat p [165,167] := sat2 (p := p) (two (col 27) 1 2 (by decide))
  have c73 : certSat p [168,170,172] := sat3 (p := p) (colors (col 28))
  have c74 : certSat p [169,171] := sat2 (p := p) (two (col 28) 0 1 (by decide))
  have c75 : certSat p [171,173] := sat2 (p := p) (two (col 28) 1 2 (by decide))
  have c76 : certSat p [174,176,178] := sat3 (p := p) (colors (col 29))
  have c77 : certSat p [175,179] := sat2 (p := p) (two (col 29) 0 2 (by decide))
  have c78 : certSat p [180,182,184] := sat3 (p := p) (colors (col 30))
  have c79 : certSat p [181,183] := sat2 (p := p) (two (col 30) 0 1 (by decide))
  have c80 : certSat p [181,185] := sat2 (p := p) (two (col 30) 0 2 (by decide))
  have c81 : certSat p [183,185] := sat2 (p := p) (two (col 30) 1 2 (by decide))
  have c82 : certSat p [186,188,190] := sat3 (p := p) (colors (col 31))
  have c83 : certSat p [187,189] := sat2 (p := p) (two (col 31) 0 1 (by decide))
  have c84 : certSat p [187,191] := sat2 (p := p) (two (col 31) 0 2 (by decide))
  have c85 : certSat p [192,194,196] := sat3 (p := p) (colors (col 32))
  have c86 : certSat p [198,200,202] := sat3 (p := p) (colors (col 33))
  have c87 : certSat p [199,201] := sat2 (p := p) (two (col 33) 0 1 (by decide))
  have c88 : certSat p [199,203] := sat2 (p := p) (two (col 33) 0 2 (by decide))
  have c89 : certSat p [201,203] := sat2 (p := p) (two (col 33) 1 2 (by decide))
  have c90 : certSat p [204,206,208] := sat3 (p := p) (colors (col 34))
  have c91 : certSat p [205,207] := sat2 (p := p) (two (col 34) 0 1 (by decide))
  have c92 : certSat p [205,209] := sat2 (p := p) (two (col 34) 0 2 (by decide))
  have c93 : certSat p [207,209] := sat2 (p := p) (two (col 34) 1 2 (by decide))
  have c94 : certSat p [210,212,214] := sat3 (p := p) (colors (col 35))
  have c95 : certSat p [216,218,220] := sat3 (p := p) (colors (col 36))
  have c96 : certSat p [219,221] := sat2 (p := p) (two (col 36) 1 2 (by decide))
  have c97 : certSat p [222,224,226] := sat3 (p := p) (colors (col 37))
  have c98 : certSat p [228,230,232] := sat3 (p := p) (colors (col 38))
  have c99 : certSat p [229,231] := sat2 (p := p) (two (col 38) 0 1 (by decide))
  have c100 : certSat p [231,233] := sat2 (p := p) (two (col 38) 1 2 (by decide))
  have c101 : certSat p [234,236,238] := sat3 (p := p) (colors (col 39))
  have c102 : certSat p [235,239] := sat2 (p := p) (two (col 39) 0 2 (by decide))
  have c103 : certSat p [237,239] := sat2 (p := p) (two (col 39) 1 2 (by decide))
  have c104 : certSat p [240,242,244] := sat3 (p := p) (colors (col 40))
  have c105 : certSat p [241,243] := sat2 (p := p) (two (col 40) 0 1 (by decide))
  have c106 : certSat p [241,245] := sat2 (p := p) (two (col 40) 0 2 (by decide))
  have c107 : certSat p [243,245] := sat2 (p := p) (two (col 40) 1 2 (by decide))
  have c108 : certSat p [246,248,250] := sat3 (p := p) (colors (col 41))
  have c109 : certSat p [247,249] := sat2 (p := p) (two (col 41) 0 1 (by decide))
  have c110 : certSat p [247,251] := sat2 (p := p) (two (col 41) 0 2 (by decide))
  have c111 : certSat p [249,251] := sat2 (p := p) (two (col 41) 1 2 (by decide))
  have c112 : certSat p [252,254,256] := sat3 (p := p) (colors (col 42))
  have c113 : certSat p [253,257] := sat2 (p := p) (two (col 42) 0 2 (by decide))
  have c114 : certSat p [258,260,262] := sat3 (p := p) (colors (col 43))
  have c115 : certSat p [259,263] := sat2 (p := p) (two (col 43) 0 2 (by decide))
  have c116 : certSat p [264,266,268] := sat3 (p := p) (colors (col 44))
  have c117 : certSat p [1,67] := sat2 (p := p) (edge (col 0) (col 11) 0 e0_11)
  have c118 : certSat p [1,145] := sat2 (p := p) (edge (col 0) (col 24) 0 e0_24)
  have c119 : certSat p [7,49] := sat2 (p := p) (edge (col 1) (col 8) 0 e1_8)
  have c120 : certSat p [9,51] := sat2 (p := p) (edge (col 1) (col 8) 1 e1_8)
  have c121 : certSat p [11,53] := sat2 (p := p) (edge (col 1) (col 8) 2 e1_8)
  have c122 : certSat p [7,121] := sat2 (p := p) (edge (col 1) (col 20) 0 e1_20)
  have c123 : certSat p [9,123] := sat2 (p := p) (edge (col 1) (col 20) 1 e1_20)
  have c124 : certSat p [11,125] := sat2 (p := p) (edge (col 1) (col 20) 2 e1_20)
  have c125 : certSat p [7,229] := sat2 (p := p) (edge (col 1) (col 38) 0 e1_38)
  have c126 : certSat p [9,231] := sat2 (p := p) (edge (col 1) (col 38) 1 e1_38)
  have c127 : certSat p [11,233] := sat2 (p := p) (edge (col 1) (col 38) 2 e1_38)
  have c128 : certSat p [7,235] := sat2 (p := p) (edge (col 1) (col 39) 0 e1_39)
  have c129 : certSat p [9,237] := sat2 (p := p) (edge (col 1) (col 39) 1 e1_39)
  have c130 : certSat p [11,239] := sat2 (p := p) (edge (col 1) (col 39) 2 e1_39)
  have c131 : certSat p [13,49] := sat2 (p := p) (edge (col 2) (col 8) 0 e2_8)
  have c132 : certSat p [15,51] := sat2 (p := p) (edge (col 2) (col 8) 1 e2_8)
  have c133 : certSat p [17,53] := sat2 (p := p) (edge (col 2) (col 8) 2 e2_8)
  have c134 : certSat p [13,199] := sat2 (p := p) (edge (col 2) (col 33) 0 e2_33)
  have c135 : certSat p [15,201] := sat2 (p := p) (edge (col 2) (col 33) 1 e2_33)
  have c136 : certSat p [17,203] := sat2 (p := p) (edge (col 2) (col 33) 2 e2_33)
  have c137 : certSat p [13,229] := sat2 (p := p) (edge (col 2) (col 38) 0 e2_38)
  have c138 : certSat p [15,231] := sat2 (p := p) (edge (col 2) (col 38) 1 e2_38)
  have c139 : certSat p [17,233] := sat2 (p := p) (edge (col 2) (col 38) 2 e2_38)
  have c140 : certSat p [13,247] := sat2 (p := p) (edge (col 2) (col 41) 0 e2_41)
  have c141 : certSat p [15,249] := sat2 (p := p) (edge (col 2) (col 41) 1 e2_41)
  have c142 : certSat p [17,251] := sat2 (p := p) (edge (col 2) (col 41) 2 e2_41)
  have c143 : certSat p [19,79] := sat2 (p := p) (edge (col 3) (col 13) 0 e3_13)
  have c144 : certSat p [21,81] := sat2 (p := p) (edge (col 3) (col 13) 1 e3_13)
  have c145 : certSat p [23,83] := sat2 (p := p) (edge (col 3) (col 13) 2 e3_13)
  have c146 : certSat p [19,103] := sat2 (p := p) (edge (col 3) (col 17) 0 e3_17)
  have c147 : certSat p [21,105] := sat2 (p := p) (edge (col 3) (col 17) 1 e3_17)
  have c148 : certSat p [23,107] := sat2 (p := p) (edge (col 3) (col 17) 2 e3_17)
  have c149 : certSat p [19,163] := sat2 (p := p) (edge (col 3) (col 27) 0 e3_27)
  have c150 : certSat p [21,165] := sat2 (p := p) (edge (col 3) (col 27) 1 e3_27)
  have c151 : certSat p [23,167] := sat2 (p := p) (edge (col 3) (col 27) 2 e3_27)
  have c152 : certSat p [19,259] := sat2 (p := p) (edge (col 3) (col 43) 0 e3_43)
  have c153 : certSat p [21,261] := sat2 (p := p) (edge (col 3) (col 43) 1 e3_43)
  have c154 : certSat p [23,263] := sat2 (p := p) (edge (col 3) (col 43) 2 e3_43)
  have c155 : certSat p [27,45] := sat2 (p := p) (edge (col 4) (col 7) 1 e4_7)
  have c156 : certSat p [33,147] := sat2 (p := p) (edge (col 5) (col 24) 1 e5_24)
  have c157 : certSat p [35,149] := sat2 (p := p) (edge (col 5) (col 24) 2 e5_24)
  have c158 : certSat p [31,193] := sat2 (p := p) (edge (col 5) (col 32) 0 e5_32)
  have c159 : certSat p [33,195] := sat2 (p := p) (edge (col 5) (col 32) 1 e5_32)
  have c160 : certSat p [35,197] := sat2 (p := p) (edge (col 5) (col 32) 2 e5_32)
  have c161 : certSat p [31,223] := sat2 (p := p) (edge (col 5) (col 37) 0 e5_37)
  have c162 : certSat p [33,225] := sat2 (p := p) (edge (col 5) (col 37) 1 e5_37)
  have c163 : certSat p [35,227] := sat2 (p := p) (edge (col 5) (col 37) 2 e5_37)
  have c164 : certSat p [37,91] := sat2 (p := p) (edge (col 6) (col 15) 0 e6_15)
  have c165 : certSat p [39,93] := sat2 (p := p) (edge (col 6) (col 15) 1 e6_15)
  have c166 : certSat p [41,95] := sat2 (p := p) (edge (col 6) (col 15) 2 e6_15)
  have c167 : certSat p [37,181] := sat2 (p := p) (edge (col 6) (col 30) 0 e6_30)
  have c168 : certSat p [39,183] := sat2 (p := p) (edge (col 6) (col 30) 1 e6_30)
  have c169 : certSat p [41,185] := sat2 (p := p) (edge (col 6) (col 30) 2 e6_30)
  have c170 : certSat p [37,199] := sat2 (p := p) (edge (col 6) (col 33) 0 e6_33)
  have c171 : certSat p [39,201] := sat2 (p := p) (edge (col 6) (col 33) 1 e6_33)
  have c172 : certSat p [41,203] := sat2 (p := p) (edge (col 6) (col 33) 2 e6_33)
  have c173 : certSat p [37,247] := sat2 (p := p) (edge (col 6) (col 41) 0 e6_41)
  have c174 : certSat p [39,249] := sat2 (p := p) (edge (col 6) (col 41) 1 e6_41)
  have c175 : certSat p [41,251] := sat2 (p := p) (edge (col 6) (col 41) 2 e6_41)
  have c176 : certSat p [47,89] := sat2 (p := p) (edge (col 7) (col 14) 2 e7_14)
  have c177 : certSat p [43,211] := sat2 (p := p) (edge (col 7) (col 35) 0 e7_35)
  have c178 : certSat p [49,115] := sat2 (p := p) (edge (col 8) (col 19) 0 e8_19)
  have c179 : certSat p [51,117] := sat2 (p := p) (edge (col 8) (col 19) 1 e8_19)
  have c180 : certSat p [53,119] := sat2 (p := p) (edge (col 8) (col 19) 2 e8_19)
  have c181 : certSat p [55,61] := sat2 (p := p) (edge (col 9) (col 10) 0 e9_10)
  have c182 : certSat p [57,63] := sat2 (p := p) (edge (col 9) (col 10) 1 e9_10)
  have c183 : certSat p [59,65] := sat2 (p := p) (edge (col 9) (col 10) 2 e9_10)
  have c184 : certSat p [55,109] := sat2 (p := p) (edge (col 9) (col 18) 0 e9_18)
  have c185 : certSat p [57,111] := sat2 (p := p) (edge (col 9) (col 18) 1 e9_18)
  have c186 : certSat p [59,113] := sat2 (p := p) (edge (col 9) (col 18) 2 e9_18)
  have c187 : certSat p [55,121] := sat2 (p := p) (edge (col 9) (col 20) 0 e9_20)
  have c188 : certSat p [57,123] := sat2 (p := p) (edge (col 9) (col 20) 1 e9_20)
  have c189 : certSat p [59,125] := sat2 (p := p) (edge (col 9) (col 20) 2 e9_20)
  have c190 : certSat p [55,229] := sat2 (p := p) (edge (col 9) (col 38) 0 e9_38)
  have c191 : certSat p [57,231] := sat2 (p := p) (edge (col 9) (col 38) 1 e9_38)
  have c192 : certSat p [59,233] := sat2 (p := p) (edge (col 9) (col 38) 2 e9_38)
  have c193 : certSat p [61,133] := sat2 (p := p) (edge (col 10) (col 22) 0 e10_22)
  have c194 : certSat p [63,135] := sat2 (p := p) (edge (col 10) (col 22) 1 e10_22)
  have c195 : certSat p [65,137] := sat2 (p := p) (edge (col 10) (col 22) 2 e10_22)
  have c196 : certSat p [61,157] := sat2 (p := p) (edge (col 10) (col 26) 0 e10_26)
  have c197 : certSat p [63,159] := sat2 (p := p) (edge (col 10) (col 26) 1 e10_26)
  have c198 : certSat p [65,161] := sat2 (p := p) (edge (col 10) (col 26) 2 e10_26)
  have c199 : certSat p [61,241] := sat2 (p := p) (edge (col 10) (col 40) 0 e10_40)
  have c200 : certSat p [63,243] := sat2 (p := p) (edge (col 10) (col 40) 1 e10_40)
  have c201 : certSat p [65,245] := sat2 (p := p) (edge (col 10) (col 40) 2 e10_40)
  have c202 : certSat p [69,213] := sat2 (p := p) (edge (col 11) (col 35) 1 e11_35)
  have c203 : certSat p [71,215] := sat2 (p := p) (edge (col 11) (col 35) 2 e11_35)
  have c204 : certSat p [69,225] := sat2 (p := p) (edge (col 11) (col 37) 1 e11_37)
  have c205 : certSat p [71,227] := sat2 (p := p) (edge (col 11) (col 37) 2 e11_37)
  have c206 : certSat p [73,91] := sat2 (p := p) (edge (col 12) (col 15) 0 e12_15)
  have c207 : certSat p [75,93] := sat2 (p := p) (edge (col 12) (col 15) 1 e12_15)
  have c208 : certSat p [77,95] := sat2 (p := p) (edge (col 12) (col 15) 2 e12_15)
  have c209 : certSat p [73,175] := sat2 (p := p) (edge (col 12) (col 29) 0 e12_29)
  have c210 : certSat p [75,177] := sat2 (p := p) (edge (col 12) (col 29) 1 e12_29)
  have c211 : certSat p [77,179] := sat2 (p := p) (edge (col 12) (col 29) 2 e12_29)
  have c212 : certSat p [73,181] := sat2 (p := p) (edge (col 12) (col 30) 0 e12_30)
  have c213 : certSat p [75,183] := sat2 (p := p) (edge (col 12) (col 30) 1 e12_30)
  have c214 : certSat p [77,185] := sat2 (p := p) (edge (col 12) (col 30) 2 e12_30)
  have c215 : certSat p [73,187] := sat2 (p := p) (edge (col 12) (col 31) 0 e12_31)
  have c216 : certSat p [75,189] := sat2 (p := p) (edge (col 12) (col 31) 1 e12_31)
  have c217 : certSat p [77,191] := sat2 (p := p) (edge (col 12) (col 31) 2 e12_31)
  have c218 : certSat p [79,109] := sat2 (p := p) (edge (col 13) (col 18) 0 e13_18)
  have c219 : certSat p [81,111] := sat2 (p := p) (edge (col 13) (col 18) 1 e13_18)
  have c220 : certSat p [83,113] := sat2 (p := p) (edge (col 13) (col 18) 2 e13_18)
  have c221 : certSat p [79,139] := sat2 (p := p) (edge (col 13) (col 23) 0 e13_23)
  have c222 : certSat p [81,141] := sat2 (p := p) (edge (col 13) (col 23) 1 e13_23)
  have c223 : certSat p [83,143] := sat2 (p := p) (edge (col 13) (col 23) 2 e13_23)
  have c224 : certSat p [79,205] := sat2 (p := p) (edge (col 13) (col 34) 0 e13_34)
  have c225 : certSat p [81,207] := sat2 (p := p) (edge (col 13) (col 34) 1 e13_34)
  have c226 : certSat p [83,209] := sat2 (p := p) (edge (col 13) (col 34) 2 e13_34)
  have c227 : certSat p [91,139] := sat2 (p := p) (edge (col 15) (col 23) 0 e15_23)
  have c228 : certSat p [93,141] := sat2 (p := p) (edge (col 15) (col 23) 1 e15_23)
  have c229 : certSat p [95,143] := sat2 (p := p) (edge (col 15) (col 23) 2 e15_23)
  have c230 : certSat p [91,205] := sat2 (p := p) (edge (col 15) (col 34) 0 e15_34)
  have c231 : certSat p [93,207] := sat2 (p := p) (edge (col 15) (col 34) 1 e15_34)
  have c232 : certSat p [95,209] := sat2 (p := p) (edge (col 15) (col 34) 2 e15_34)
  have c233 : certSat p [97,163] := sat2 (p := p) (edge (col 16) (col 27) 0 e16_27)
  have c234 : certSat p [99,165] := sat2 (p := p) (edge (col 16) (col 27) 1 e16_27)
  have c235 : certSat p [101,167] := sat2 (p := p) (edge (col 16) (col 27) 2 e16_27)
  have c236 : certSat p [97,169] := sat2 (p := p) (edge (col 16) (col 28) 0 e16_28)
  have c237 : certSat p [99,171] := sat2 (p := p) (edge (col 16) (col 28) 1 e16_28)
  have c238 : certSat p [101,173] := sat2 (p := p) (edge (col 16) (col 28) 2 e16_28)
  have c239 : certSat p [97,217] := sat2 (p := p) (edge (col 16) (col 36) 0 e16_36)
  have c240 : certSat p [99,219] := sat2 (p := p) (edge (col 16) (col 36) 1 e16_36)
  have c241 : certSat p [101,221] := sat2 (p := p) (edge (col 16) (col 36) 2 e16_36)
  have c242 : certSat p [97,265] := sat2 (p := p) (edge (col 16) (col 44) 0 e16_44)
  have c243 : certSat p [99,267] := sat2 (p := p) (edge (col 16) (col 44) 1 e16_44)
  have c244 : certSat p [101,269] := sat2 (p := p) (edge (col 16) (col 44) 2 e16_44)
  have c245 : certSat p [103,109] := sat2 (p := p) (edge (col 17) (col 18) 0 e17_18)
  have c246 : certSat p [105,111] := sat2 (p := p) (edge (col 17) (col 18) 1 e17_18)
  have c247 : certSat p [107,113] := sat2 (p := p) (edge (col 17) (col 18) 2 e17_18)
  have c248 : certSat p [103,121] := sat2 (p := p) (edge (col 17) (col 20) 0 e17_20)
  have c249 : certSat p [105,123] := sat2 (p := p) (edge (col 17) (col 20) 1 e17_20)
  have c250 : certSat p [107,125] := sat2 (p := p) (edge (col 17) (col 20) 2 e17_20)
  have c251 : certSat p [103,151] := sat2 (p := p) (edge (col 17) (col 25) 0 e17_25)
  have c252 : certSat p [105,153] := sat2 (p := p) (edge (col 17) (col 25) 1 e17_25)
  have c253 : certSat p [107,155] := sat2 (p := p) (edge (col 17) (col 25) 2 e17_25)
  have c254 : certSat p [109,157] := sat2 (p := p) (edge (col 18) (col 26) 0 e18_26)
  have c255 : certSat p [111,159] := sat2 (p := p) (edge (col 18) (col 26) 1 e18_26)
  have c256 : certSat p [113,161] := sat2 (p := p) (edge (col 18) (col 26) 2 e18_26)
  have c257 : certSat p [117,147] := sat2 (p := p) (edge (col 19) (col 24) 1 e19_24)
  have c258 : certSat p [119,149] := sat2 (p := p) (edge (col 19) (col 24) 2 e19_24)
  have c259 : certSat p [115,175] := sat2 (p := p) (edge (col 19) (col 29) 0 e19_29)
  have c260 : certSat p [117,177] := sat2 (p := p) (edge (col 19) (col 29) 1 e19_29)
  have c261 : certSat p [119,179] := sat2 (p := p) (edge (col 19) (col 29) 2 e19_29)
  have c262 : certSat p [115,181] := sat2 (p := p) (edge (col 19) (col 30) 0 e19_30)
  have c263 : certSat p [117,183] := sat2 (p := p) (edge (col 19) (col 30) 1 e19_30)
  have c264 : certSat p [119,185] := sat2 (p := p) (edge (col 19) (col 30) 2 e19_30)
  have c265 : certSat p [115,199] := sat2 (p := p) (edge (col 19) (col 33) 0 e19_33)
  have c266 : certSat p [117,201] := sat2 (p := p) (edge (col 19) (col 33) 1 e19_33)
  have c267 : certSat p [119,203] := sat2 (p := p) (edge (col 19) (col 33) 2 e19_33)
  have c268 : certSat p [115,235] := sat2 (p := p) (edge (col 19) (col 39) 0 e19_39)
  have c269 : certSat p [117,237] := sat2 (p := p) (edge (col 19) (col 39) 1 e19_39)
  have c270 : certSat p [119,239] := sat2 (p := p) (edge (col 19) (col 39) 2 e19_39)
  have c271 : certSat p [115,253] := sat2 (p := p) (edge (col 19) (col 42) 0 e19_42)
  have c272 : certSat p [117,255] := sat2 (p := p) (edge (col 19) (col 42) 1 e19_42)
  have c273 : certSat p [119,257] := sat2 (p := p) (edge (col 19) (col 42) 2 e19_42)
  have c274 : certSat p [121,127] := sat2 (p := p) (edge (col 20) (col 21) 0 e20_21)
  have c275 : certSat p [123,129] := sat2 (p := p) (edge (col 20) (col 21) 1 e20_21)
  have c276 : certSat p [125,131] := sat2 (p := p) (edge (col 20) (col 21) 2 e20_21)
  have c277 : certSat p [127,151] := sat2 (p := p) (edge (col 21) (col 25) 0 e21_25)
  have c278 : certSat p [129,153] := sat2 (p := p) (edge (col 21) (col 25) 1 e21_25)
  have c279 : certSat p [131,155] := sat2 (p := p) (edge (col 21) (col 25) 2 e21_25)
  have c280 : certSat p [127,235] := sat2 (p := p) (edge (col 21) (col 39) 0 e21_39)
  have c281 : certSat p [129,237] := sat2 (p := p) (edge (col 21) (col 39) 1 e21_39)
  have c282 : certSat p [131,239] := sat2 (p := p) (edge (col 21) (col 39) 2 e21_39)
  have c283 : certSat p [127,253] := sat2 (p := p) (edge (col 21) (col 42) 0 e21_42)
  have c284 : certSat p [129,255] := sat2 (p := p) (edge (col 21) (col 42) 1 e21_42)
  have c285 : certSat p [131,257] := sat2 (p := p) (edge (col 21) (col 42) 2 e21_42)
  have c286 : certSat p [133,229] := sat2 (p := p) (edge (col 22) (col 38) 0 e22_38)
  have c287 : certSat p [135,231] := sat2 (p := p) (edge (col 22) (col 38) 1 e22_38)
  have c288 : certSat p [137,233] := sat2 (p := p) (edge (col 22) (col 38) 2 e22_38)
  have c289 : certSat p [133,247] := sat2 (p := p) (edge (col 22) (col 41) 0 e22_41)
  have c290 : certSat p [135,249] := sat2 (p := p) (edge (col 22) (col 41) 1 e22_41)
  have c291 : certSat p [137,251] := sat2 (p := p) (edge (col 22) (col 41) 2 e22_41)
  have c292 : certSat p [133,259] := sat2 (p := p) (edge (col 22) (col 43) 0 e22_43)
  have c293 : certSat p [135,261] := sat2 (p := p) (edge (col 22) (col 43) 1 e22_43)
  have c294 : certSat p [137,263] := sat2 (p := p) (edge (col 22) (col 43) 2 e22_43)
  have c295 : certSat p [139,247] := sat2 (p := p) (edge (col 23) (col 41) 0 e23_41)
  have c296 : certSat p [141,249] := sat2 (p := p) (edge (col 23) (col 41) 1 e23_41)
  have c297 : certSat p [143,251] := sat2 (p := p) (edge (col 23) (col 41) 2 e23_41)
  have c298 : certSat p [139,259] := sat2 (p := p) (edge (col 23) (col 43) 0 e23_43)
  have c299 : certSat p [141,261] := sat2 (p := p) (edge (col 23) (col 43) 1 e23_43)
  have c300 : certSat p [143,263] := sat2 (p := p) (edge (col 23) (col 43) 2 e23_43)
  have c301 : certSat p [147,213] := sat2 (p := p) (edge (col 24) (col 35) 1 e24_35)
  have c302 : certSat p [149,215] := sat2 (p := p) (edge (col 24) (col 35) 2 e24_35)
  have c303 : certSat p [147,219] := sat2 (p := p) (edge (col 24) (col 36) 1 e24_36)
  have c304 : certSat p [149,221] := sat2 (p := p) (edge (col 24) (col 36) 2 e24_36)
  have c305 : certSat p [151,163] := sat2 (p := p) (edge (col 25) (col 27) 0 e25_27)
  have c306 : certSat p [153,165] := sat2 (p := p) (edge (col 25) (col 27) 1 e25_27)
  have c307 : certSat p [155,167] := sat2 (p := p) (edge (col 25) (col 27) 2 e25_27)
  have c308 : certSat p [151,265] := sat2 (p := p) (edge (col 25) (col 44) 0 e25_44)
  have c309 : certSat p [153,267] := sat2 (p := p) (edge (col 25) (col 44) 1 e25_44)
  have c310 : certSat p [155,269] := sat2 (p := p) (edge (col 25) (col 44) 2 e25_44)
  have c311 : certSat p [157,169] := sat2 (p := p) (edge (col 26) (col 28) 0 e26_28)
  have c312 : certSat p [159,171] := sat2 (p := p) (edge (col 26) (col 28) 1 e26_28)
  have c313 : certSat p [161,173] := sat2 (p := p) (edge (col 26) (col 28) 2 e26_28)
  have c314 : certSat p [157,205] := sat2 (p := p) (edge (col 26) (col 34) 0 e26_34)
  have c315 : certSat p [159,207] := sat2 (p := p) (edge (col 26) (col 34) 1 e26_34)
  have c316 : certSat p [161,209] := sat2 (p := p) (edge (col 26) (col 34) 2 e26_34)
  have c317 : certSat p [163,241] := sat2 (p := p) (edge (col 27) (col 40) 0 e27_40)
  have c318 : certSat p [165,243] := sat2 (p := p) (edge (col 27) (col 40) 1 e27_40)
  have c319 : certSat p [167,245] := sat2 (p := p) (edge (col 27) (col 40) 2 e27_40)
  have c320 : certSat p [169,187] := sat2 (p := p) (edge (col 28) (col 31) 0 e28_31)
  have c321 : certSat p [171,189] := sat2 (p := p) (edge (col 28) (col 31) 1 e28_31)
  have c322 : certSat p [173,191] := sat2 (p := p) (edge (col 28) (col 31) 2 e28_31)
  have c323 : certSat p [169,241] := sat2 (p := p) (edge (col 28) (col 40) 0 e28_40)
  have c324 : certSat p [171,243] := sat2 (p := p) (edge (col 28) (col 40) 1 e28_40)
  have c325 : certSat p [173,245] := sat2 (p := p) (edge (col 28) (col 40) 2 e28_40)
  have c326 : certSat p [175,217] := sat2 (p := p) (edge (col 29) (col 36) 0 e29_36)
  have c327 : certSat p [177,219] := sat2 (p := p) (edge (col 29) (col 36) 1 e29_36)
  have c328 : certSat p [179,221] := sat2 (p := p) (edge (col 29) (col 36) 2 e29_36)
  have c329 : certSat p [187,205] := sat2 (p := p) (edge (col 31) (col 34) 0 e31_34)
  have c330 : certSat p [189,207] := sat2 (p := p) (edge (col 31) (col 34) 1 e31_34)
  have c331 : certSat p [191,209] := sat2 (p := p) (edge (col 31) (col 34) 2 e31_34)
  have c332 : certSat p [187,217] := sat2 (p := p) (edge (col 31) (col 36) 0 e31_36)
  have c333 : certSat p [189,219] := sat2 (p := p) (edge (col 31) (col 36) 1 e31_36)
  have c334 : certSat p [191,221] := sat2 (p := p) (edge (col 31) (col 36) 2 e31_36)
  have c335 : certSat p [193,223] := sat2 (p := p) (edge (col 32) (col 37) 0 e32_37)
  have c336 : certSat p [195,225] := sat2 (p := p) (edge (col 32) (col 37) 1 e32_37)
  have c337 : certSat p [197,227] := sat2 (p := p) (edge (col 32) (col 37) 2 e32_37)
  have c338 : certSat p [195,267] := sat2 (p := p) (edge (col 32) (col 44) 1 e32_44)
  have c339 : certSat p [197,269] := sat2 (p := p) (edge (col 32) (col 44) 2 e32_44)
  have c340 : certSat p [241,259] := sat2 (p := p) (edge (col 40) (col 43) 0 e40_43)
  have c341 : certSat p [243,261] := sat2 (p := p) (edge (col 40) (col 43) 1 e40_43)
  have c342 : certSat p [245,263] := sat2 (p := p) (edge (col 40) (col 43) 2 e40_43)
  have c343 : certSat p [253,265] := sat2 (p := p) (edge (col 42) (col 44) 0 e42_44)
  have c344 : certSat p [255,267] := sat2 (p := p) (edge (col 42) (col 44) 1 e42_44)
  have c345 : certSat p [257,269] := sat2 (p := p) (edge (col 42) (col 44) 2 e42_44)
  have c346 : certSat p [0] := sat1 (p := p) (ren_first (raw 0) (raw 4))
  have c347 : certSat p [26] := sat1 (p := p) (ren_second (raw 0) (raw 4) hab)
  have c348 : certSat p [88] := sat1 (p := p) (ren_third (raw 0) (raw 4) (raw 14) hac hbc)
  have c349 : certSat p [81,54,124,104,18] :=
    rup _ (cc c144 (cc c219 (cc c7 (cc c148 (cc c36 (cc c245 (cc c248 (cc c40 (cc c48 (cc c186 (cc c188 (cc c17 cn)))))))))))) (by decide)
  have c350 : certSat p [79,156,184,178,218,170,36,112] :=
    rup _ (cc c218 (cc c224 (cc c40 (cc c255 (cc c66 (cc c313 (cc c316 (cc c73 (cc c90 (cc c320 (cc c231 (cc c330 (cc c82 (cc c217 (cc c334 (cc c95 (cc c326 (cc c76 (cc c210 (cc c25 (cc c206 (cc c212 (cc c29 (cc c78 (cc c166 (cc c168 (cc c12 cn))))))))))))))))))))))))))) (by decide)
  have c351 : certSat p [183,186,208,92,36] :=
    rup _ (cc c168 (cc c213 (cc c12 (cc c166 (cc c29 (cc c206 (cc c230 (cc c25 (cc c90 (cc c217 (cc c330 (cc c82 cn)))))))))))) (by decide)
  have c352 : certSat p [191,72,218,178] :=
    rup _ (cc c217 (cc c334 (cc c25 (cc c95 (cc c210 (cc c326 (cc c76 cn))))))) (by decide)
  have c353 : certSat p [186,92,208,218,178,184,36] :=
    rup _ (cc c351 (cc c78 (cc c212 (cc c352 (cc c82 (cc c216 (cc c330 (cc c25 (cc c90 (cc c208 (cc c230 (cc c29 cn)))))))))))) (by decide)
  have c354 : certSat p [59,80,218,178,184,36,138,170,62] :=
    rup _ (cc c183 (cc c186 (cc c20 (cc c196 (cc c350 (cc c26 (cc c223 (cc c226 (cc c59 (cc c228 (cc c353 (cc c320 (cc c329 (cc c73 (cc c90 (cc c313 (cc c315 (cc c66 cn)))))))))))))))))) (by decide)
  have c355 : certSat p [54,218,170,178,184,36,138,104,124,62,18] :=
    rup _ (cc c349 (cc c354 (cc c17 (cc c185 (cc c188 (cc c48 (cc c248 (cc c36 (cc c247 (cc c40 (cc c218 (cc c254 (cc c26 (cc c223 (cc c226 (cc c59 (cc c228 (cc c353 (cc c320 (cc c329 (cc c73 (cc c90 (cc c313 (cc c315 (cc c66 cn))))))))))))))))))))))))) (by decide)
  have c356 : certSat p [235,62,132,170,36,138,18,150,128,116] :=
    rup _ (cc c346 (cc c128 (cc c268 (cc c280 (cc c118 (cc c44 (cc c52 (cc c258 (cc c261 (cc c264 (cc c276 (cc c279 (cc c63 (cc c64 (cc c303 (cc c252 (cc c355 (cc c181 (cc c187 (cc c190 (cc c20 (cc c48 (cc c195 (cc c123 (cc c55 (cc c0 (cc c287 (cc c127 (cc c98 cn))))))))))))))))))))))))))))) (by decide)
  have c357 : certSat p [115,200,36,184] :=
    rup _ (cc c262 (cc c265 (cc c78 (cc c86 (cc c168 (cc c172 (cc c12 cn))))))) (by decide)
  have c358 : certSat p [233,184,116,36,234,12] :=
    rup _ (cc c127 (cc c139 (cc c3 (cc c132 (cc c135 (cc c357 (cc c44 (cc c180 (cc c270 (cc c16 (cc c101 (cc c119 (cc c129 (cc c0 cn)))))))))))))) (by decide)
  have c359 : certSat p [55,232,132,62] :=
    rup _ (cc c181 (cc c190 (cc c20 (cc c98 (cc c195 (cc c287 (cc c55 cn))))))) (by decide)
  have c360 : certSat p [57,8,128,170,218,178,36,138,184,54,62,18,150,232] :=
    rup _ (cc c188 (cc c191 (cc c98 (cc c125 (cc c0 (cc c124 (cc c48 (cc c355 (cc c274 (cc c252 (cc c52 (cc c64 (cc c279 cn))))))))))))) (by decide)
  have c361 : certSat p [124,184,150,170,218,178,36,138,128,54,62,18] :=
    rup _ (cc c355 (cc c249 (cc c252 (cc c48 (cc c64 (cc c274 (cc c279 (cc c52 cn)))))))) (by decide)
  have c362 : certSat p [184,218,36,116,128,170,12,178,138,62,18,150,132] :=
    rup _ (cc c356 (cc c358 (cc c359 (cc c361 (cc c189 (cc c17 (cc c360 (cc c120 (cc c129 (cc c101 (cc c270 (cc c44 (cc c178 (cc c357 (cc c16 (cc c135 (cc c133 (cc c3 cn)))))))))))))))))) (by decide)
  have c363 : certSat p [187,170,36,128,116,12,138,62,18,150,132,96] :=
    rup _ (cc c215 (cc c320 (cc c332 (cc c73 (cc c238 (cc c32 (cc c240 (cc c95 (cc c328 (cc c362 (cc c214 (cc c264 (cc c25 (cc c44 (cc c210 (cc c259 (cc c76 cn))))))))))))))))) (by decide)
  have c364 : certSat p [79,110,186,208,170] :=
    rup _ (cc c218 (cc c224 (cc c40 (cc c90 (cc c256 (cc c315 (cc c330 (cc c66 (cc c82 (cc c311 (cc c322 (cc c73 cn)))))))))))) (by decide)
  have c365 : certSat p [125,80,18,186,208,170,54] :=
    rup _ (cc c189 (cc c250 (cc c17 (cc c185 (cc c364 (cc c26 (cc c145 (cc c220 (cc c7 (cc c40 (cc c147 (cc c245 (cc c36 cn))))))))))))) (by decide)
  have c366 : certSat p [121,10,128,234] :=
    rup _ (cc c122 (cc c274 (cc c0 (cc c52 (cc c129 (cc c282 (cc c101 cn))))))) (by decide)
  have c367 : certSat p [123,54,230,10] :=
    rup _ (cc c123 (cc c188 (cc c0 (cc c17 (cc c125 (cc c192 (cc c98 cn))))))) (by decide)
  have c368 : certSat p [81,76,186,92,138] :=
    rup _ (cc c222 (cc c225 (cc c59 (cc c229 (cc c29 (cc c206 (cc c230 (cc c25 (cc c90 (cc c216 (cc c331 (cc c82 cn)))))))))))) (by decide)
  have c369 : certSat p [209,76,186,92] :=
    rup _ (cc c232 (cc c331 (cc c29 (cc c82 (cc c206 (cc c216 (cc c25 cn))))))) (by decide)
  have c370 : certSat p [54,120,18,186,80,170,208,230,10] :=
    rup _ (cc c365 (cc c367 (cc c48 cn))) (by decide)
  have c371 : certSat p [205,108,160,80] :=
    rup _ (cc c224 (cc c314 (cc c26 (cc c66 (cc c220 (cc c255 (cc c40 cn))))))) (by decide)
  have c372 : certSat p [185,170,186,62,18,138,128,234,12,116,36] :=
    rup _ (cc c169 (cc c214 (cc c264 (cc c12 (cc c44 (cc c165 (cc c171 (cc c178 (cc c265 (cc c368 (cc c369 (cc c86 (cc c136 (cc c3 (cc c132 (cc c138 (cc c16 (cc c121 (cc c366 (cc c370 (cc c181 (cc c184 (cc c20 (cc c198 (cc c371 (cc c90 (cc c315 (cc c330 (cc c66 (cc c82 (cc c311 (cc c322 (cc c73 cn))))))))))))))))))))))))))))))))) (by decide)
  have c373 : certSat p [119,170,132,128,36,12,150,138,62,18] :=
    rup _ (cc c346 (cc c47 (cc c258 (cc c261 (cc c264 (cc c118 (cc c362 (cc c63 (cc c303 cn))))))))) (by decide)
  have c374 : certSat p [208,80,138,186,183,36] :=
    rup _ (cc c351 (cc c228 (cc c231 (cc c59 (cc c90 (cc c223 (cc c224 (cc c26 cn)))))))) (by decide)
  have c375 : certSat p [59,160,108,62] :=
    rup _ (cc c183 (cc c186 (cc c20 (cc c40 (cc c196 (cc c255 (cc c66 cn))))))) (by decide)
  have c376 : certSat p [80,8,128,150,232,54,62,138,186,183,36] :=
    rup _ (cc c374 (cc c226 (cc c316 (cc c26 (cc c218 (cc c375 (cc c17 (cc c185 (cc c188 (cc c191 (cc c40 (cc c98 (cc c247 (cc c125 (cc c0 (cc c124 (cc c48 (cc c248 (cc c274 (cc c36 (cc c52 (cc c252 (cc c279 (cc c64 cn)))))))))))))))))))))))) (by decide)
  have c377 : certSat p [57,232,150,128,81,18,8] :=
    rup _ (cc c18 (cc c188 (cc c191 (cc c98 (cc c125 (cc c0 (cc c124 (cc c48 (cc c349 (cc c274 (cc c252 (cc c52 (cc c64 (cc c279 cn)))))))))))))) (by decide)
  have c378 : certSat p [243,36,150,18,138,128,12,116,132,96] :=
    rup _ (cc c200 (cc c324 (cc c356 (cc c363 (cc c373 (cc c372 (cc c44 (cc c358 (cc c178 (cc c262 (cc c357 (cc c359 (cc c78 (cc c135 (cc c3 (cc c133 (cc c16 (cc c120 (cc c376 (cc c377 (cc c17 (cc c189 (cc c349 (cc c249 (cc c252 (cc c48 (cc c64 (cc c274 (cc c279 (cc c52 cn)))))))))))))))))))))))))))))) (by decide)
  have c379 : certSat p [185,81,36,128,116,12,138,62,18,150,132,96,156] :=
    rup _ (cc c169 (cc c214 (cc c225 (cc c12 (cc c165 (cc c368 (cc c329 (cc c363 (cc c90 (cc c312 (cc c316 (cc c66 cn)))))))))))) (by decide)
  have c380 : certSat p [81,234,36,116,12,150,128,57,18,138,132,96,156] :=
    rup _ (cc c182 (cc c379 (cc c358 (cc c377 (cc c120 (cc c129 (cc c101 (cc c270 (cc c44 (cc c178 (cc c357 (cc c16 (cc c135 (cc c133 (cc c3 cn))))))))))))))) (by decide)
  have c381 : certSat p [105,54,128,150,12,138,36,116,18,132,96,64] :=
    rup _ (cc c147 (cc c246 (cc c249 (cc c252 (cc c7 (cc c64 (cc c145 (cc c279 (cc c52 (cc c274 (cc c280 (cc c48 (cc c189 (cc c17 (cc c182 (cc c20 (cc c196 (cc c380 (cc c26 (cc c218 (cc c40 (cc c256 (cc c66 (cc c312 (cc c363 (cc c373 (cc c372 (cc c44 (cc c358 (cc c178 (cc c262 (cc c357 (cc c78 (cc c135 (cc c376 (cc c3 (cc c120 (cc c133 (cc c16 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c382 : certSat p [62,178,218,184,138,80,36,96,64,132,235,18,150,128,116] :=
    rup _ (cc c20 (cc c356 (cc c196 (cc c237 (cc c312 (cc c321 (cc c32 (cc c66 (cc c241 (cc c316 (cc c95 (cc c332 (cc c82 (cc c374 (cc c352 (cc c78 (cc c212 cn))))))))))))))))) (by decide)
  have c383 : certSat p [171,178,138,80,36,184,218,96] :=
    rup _ (cc c237 (cc c321 (cc c32 (cc c241 (cc c95 (cc c332 (cc c82 (cc c331 (cc c352 (cc c374 (cc c212 (cc c78 cn)))))))))))) (by decide)
  have c384 : certSat p [9,80,184,36,138,172,96,64,132,18,150,128,116,104,52] :=
    rup _ (cc c346 (cc c120 (cc c129 (cc c118 (cc c16 (cc c178 (cc c44 (cc c258 (cc c261 (cc c270 (cc c63 (cc c101 (cc c303 (cc c382 (cc c383 (cc c197 (cc c73 (cc c311 (cc c320 (cc c66 (cc c256 (cc c316 (cc c350 (cc c353 (cc c26 (cc c228 (cc c223 (cc c59 cn)))))))))))))))))))))))))))) (by decide)
  have c385 : certSat p [63,186,80,184,138,36,156,170,116,54] :=
    rup _ (cc c346 (cc c182 (cc c197 (cc c118 (cc c17 (cc c66 (cc c186 (cc c316 (cc c374 (cc c78 (cc c262 (cc c44 (cc c258 (cc c261 (cc c63 (cc c303 (cc c350 (cc c353 (cc c26 (cc c228 (cc c223 (cc c59 cn)))))))))))))))))))))) (by decide)
  have c386 : certSat p [170,80,116,128,150,184,54,8,138,232,36,132,12,18,172] :=
    rup _ (cc c73 (cc c311 (cc c320 (cc c385 (cc c373 (cc c376 (cc c44 (cc c78 (cc c262 cn))))))))) (by decide)
  have c387 : certSat p [119,80,138,36,96,171] :=
    rup _ (cc c346 (cc c258 (cc c261 (cc c264 (cc c118 (cc c383 (cc c63 (cc c303 cn)))))))) (by decide)
  have c388 : certSat p [187,174,220,74] :=
    rup _ (cc c215 (cc c332 (cc c25 (cc c95 (cc c211 (cc c327 (cc c76 cn))))))) (by decide)
  have c389 : certSat p [80,52,36,184,116,96,128,150,54,232,132,12,18,172,64,138] :=
    rup _ (cc c381 (cc c384 (cc c386 (cc c237 (cc c321 (cc c387 (cc c32 (cc c44 (cc c241 (cc c259 (cc c262 (cc c78 (cc c213 (cc c388 (cc c82 (cc c374 (cc c331 cn))))))))))))))))) (by decide)
  have c390 : certSat p [81,54,116,12,150,128,18,138,132,96,64,36] :=
    rup _ (cc c381 (cc c349 (cc c189 (cc c276 (cc c17 (cc c52 (cc c182 (cc c280 (cc c20 (cc c380 (cc c196 cn))))))))))) (by decide)
  have c391 : certSat p [171,234,104,54,128,64,48,12,198,36,180,138,80,186] :=
    rup _ (cc c312 (cc c321 (cc c82 (cc c331 (cc c374 (cc c78 (cc c169 (cc c12 (cc c171 (cc c86 (cc c136 (cc c3 (cc c132 (cc c138 (cc c16 (cc c121 (cc c366 (cc c367 (cc c48 (cc c189 (cc c250 (cc c17 (cc c36 (cc c182 (cc c185 (cc c245 (cc c20 (cc c40 (cc c196 (cc c256 (cc c66 cn))))))))))))))))))))))))))))))) (by decide)
  have c392 : certSat p [185,170,18,54,80,186,128,234,48,12,198,36] :=
    rup _ (cc c169 (cc c214 (cc c12 (cc c165 (cc c171 (cc c369 (cc c86 (cc c136 (cc c3 (cc c132 (cc c138 (cc c16 (cc c121 (cc c366 (cc c370 cn))))))))))))))) (by decide)
  have c393 : certSat p [115,186,36,116,96,128,150,54,132,18,172,64,138,12] :=
    rup _ (cc c178 (cc c262 (cc c265 (cc c268 (cc c381 (cc c390 (cc c391 (cc c392 (cc c357 (cc c358 (cc c135 (cc c389 (cc c3 (cc c133 cn)))))))))))))) (by decide)
  have c394 : certSat p [186,54,36,116,138,132,128,12,150,18,172,96,64] :=
    rup _ (cc c390 (cc c393 (cc c44 (cc c264 (cc c387 (cc c73 (cc c373 (cc c311 (cc c385 cn))))))))) (by decide)
  have c395 : certSat p [54,64,128,12,36,116,96,138,172,132,150,18] :=
    rup _ (cc c381 (cc c390 (cc c394 (cc c320 (cc c73 (cc c237 (cc c312 (cc c387 (cc c32 (cc c44 (cc c241 (cc c178 (cc c259 (cc c262 (cc c265 (cc c268 (cc c388 (cc c213 (cc c78 (cc c169 (cc c12 (cc c171 (cc c86 (cc c136 (cc c3 (cc c132 (cc c138 (cc c16 (cc c121 (cc c366 (cc c367 (cc c48 (cc c189 (cc c250 (cc c17 (cc c36 (cc c182 (cc c185 (cc c245 (cc c20 (cc c40 (cc c196 (cc c256 (cc c66 cn)))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c396 : certSat p [80,171,36,202,116,96,138] :=
    rup _ (cc c237 (cc c321 (cc c387 (cc c32 (cc c44 (cc c241 (cc c259 (cc c262 (cc c265 (cc c86 (cc c171 (cc c12 (cc c169 (cc c78 (cc c213 (cc c388 (cc c82 (cc c374 (cc c331 cn))))))))))))))))))) (by decide)
  have c397 : certSat p [171,36,202,116,138,108,96] :=
    rup _ (cc c346 (cc c237 (cc c312 (cc c321 (cc c396 (cc c118 (cc c32 (cc c219 (cc c225 (cc c241 (cc c40 (cc c256 (cc c66 (cc c314 (cc c90 (cc c331 (cc c82 (cc c332 (cc c95 (cc c303 (cc c63 (cc c258 (cc c44 (cc c259 (cc c262 (cc c265 (cc c388 (cc c86 (cc c213 (cc c171 (cc c78 (cc c12 (cc c169 cn))))))))))))))))))))))))))))))))) (by decide)
  have c398 : certSat p [185,202,116,36] :=
    rup _ (cc c169 (cc c264 (cc c12 (cc c44 (cc c171 (cc c265 (cc c86 cn))))))) (by decide)
  have c399 : certSat p [247,116,240,96,18,128,150] :=
    rup _ (cc c346 (cc c140 (cc c173 (cc c289 (cc c295 (cc c118 (cc c378 (cc c104 (cc c201 (cc c325 (cc c395 (cc c181 (cc c184 (cc c190 (cc c20 (cc c194 (cc c197 (cc c55 (cc c288 (cc c98 (cc c138 (cc c3 (cc c136 (cc c397 (cc c398 (cc c73 (cc c311 (cc c320 (cc c66 (cc c256 (cc c316 (cc c40 (cc c219 (cc c374 (cc c78 (cc c262 (cc c44 (cc c258 (cc c261 (cc c63 (cc c303 (cc c350 (cc c353 (cc c26 (cc c228 (cc c223 (cc c59 cn))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c400 : certSat p [208,80,138,206,218,184,178,186,36] :=
    rup _ (cc c90 (cc c353 (cc c224 (cc c228 (cc c26 (cc c59 (cc c223 cn))))))) (by decide)
  have c401 : certSat p [12,160,170,240,132,128,36,150,138,119,18,116,96] :=
    rup _ (cc c373 (cc c378 (cc c197 (cc c104 (cc c66 (cc c325 (cc c311 (cc c73 cn)))))))) (by decide)
  have c402 : certSat p [63,160,240,170] :=
    rup _ (cc c197 (cc c200 (cc c66 (cc c104 (cc c311 (cc c325 (cc c73 cn))))))) (by decide)
  have c403 : certSat p [80,170,184,132,36,138,240,128,150,119,18,116,96,206,186] :=
    rup _ (cc c346 (cc c258 (cc c261 (cc c267 (cc c399 (cc c118 (cc c63 (cc c303 (cc c400 (cc c316 (cc c401 (cc c402 (cc c134 (cc c137 (cc c354 (cc c86 (cc c171 (cc c12 (cc c175 (cc c108 (cc c290 (cc c55 (cc c288 (cc c98 (cc c359 (cc c191 (cc c17 cn))))))))))))))))))))))))))) (by decide)
  have c404 : certSat p [62,81,128,150,18,232,218,184,178,36,138,170,238,132,116] :=
    rup _ (cc c359 (cc c356 (cc c361 (cc c101 (cc c189 (cc c129 (cc c17 (cc c360 cn)))))))) (by decide)
  have c405 : certSat p [189,186,150,240,18,184,36,138,132,116,119,96,128] :=
    rup _ (cc c321 (cc c330 (cc c333 (cc c261 (cc c270 (cc c399 (cc c403 (cc c144 (cc c219 (cc c222 (cc c7 (cc c59 (cc c148 (cc c297 (cc c108 (cc c290 (cc c55 (cc c288 (cc c404 (cc c182 (cc c402 (cc c256 (cc c40 (cc c184 (cc c245 (cc c17 (cc c36 (cc c189 (cc c249 (cc c252 (cc c48 (cc c64 (cc c274 (cc c279 (cc c52 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c406 : certSat p [63,106,150,128,110,156] :=
    rup _ (cc c182 (cc c197 (cc c66 (cc c256 (cc c40 (cc c184 (cc c245 (cc c17 (cc c36 (cc c189 (cc c249 (cc c252 (cc c48 (cc c64 (cc c274 (cc c279 (cc c52 cn))))))))))))))))) (by decide)
  have c407 : certSat p [186,119,150,36,116,138,96,18,132,184,240,128] :=
    rup _ (cc c346 (cc c258 (cc c261 (cc c267 (cc c270 (cc c399 (cc c405 (cc c118 (cc c82 (cc c63 (cc c331 (cc c303 (cc c353 (cc c165 (cc c231 (cc c12 (cc c90 (cc c400 (cc c175 (cc c314 (cc c144 (cc c219 (cc c108 (cc c7 (cc c290 (cc c148 (cc c55 (cc c406 (cc c195 (cc c288 (cc c359 (cc c404 (cc c390 (cc c397 (cc c137 (cc c245 (cc c98 (cc c36 (cc c191 (cc c249 (cc c252 (cc c17 (cc c64 (cc c189 (cc c279 (cc c48 (cc c52 (cc c274 cn)))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c408 : certSat p [119,36,96,138,128,18,150,132,240] :=
    rup _ (cc c346 (cc c47 (cc c258 (cc c261 (cc c264 (cc c267 (cc c270 (cc c118 (cc c399 (cc c407 (cc c63 (cc c320 (cc c332 (cc c303 (cc c95 (cc c241 (cc c32 (cc c237 (cc c73 (cc c313 (cc c401 (cc c402 (cc c134 (cc c137 (cc c86 (cc c171 (cc c12 (cc c175 (cc c108 (cc c290 (cc c55 (cc c288 (cc c98 (cc c359 (cc c404 (cc c191 (cc c354 (cc c17 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c409 : certSat p [12,54,128,64,36,116,96,138,240,132,150,18] :=
    rup _ (cc c378 (cc c395 (cc c104 (cc c325 cn)))) (by decide)
  have c410 : certSat p [80,62,59,128,150,183,54,8,138,232,36,82,202,116,96] :=
    rup _ (cc c376 (cc c26 (cc c396 (cc c320 (cc c218 (cc c73 (cc c375 (cc c313 cn)))))))) (by decide)
  have c411 : certSat p [62,183,150,18,128,138,232,36,82,202,116,96,64,240,132] :=
    rup _ (cc c359 (cc c409 (cc c137 (cc c98 (cc c126 (cc c191 (cc c17 (cc c189 (cc c410 (cc c349 (cc c249 (cc c252 (cc c48 (cc c64 (cc c274 (cc c279 (cc c52 cn))))))))))))))))) (by decide)
  have c412 : certSat p [81,54,128,63,150,18] :=
    rup _ (cc c144 (cc c219 (cc c182 (cc c7 (cc c17 (cc c148 (cc c186 (cc c406 (cc c40 (cc c254 cn)))))))))) (by decide)
  have c413 : certSat p [54,63,184,138,36,116,240,202,96,128,150,18] :=
    rup _ (cc c200 (cc c412 (cc c104 (cc c396 (cc c325 (cc c402 (cc c73 (cc c67 (cc c320 (cc c385 cn)))))))))) (by decide)
  have c414 : certSat p [36,184,240,116,96,138,128,150,18,132] :=
    rup _ (cc c399 (cc c408 (cc c44 (cc c262 (cc c357 (cc c78 (cc c89 (cc c171 (cc c12 (cc c175 (cc c108 (cc c290 (cc c296 (cc c55 (cc c59 (cc c195 (cc c288 (cc c223 (cc c411 (cc c200 (cc c413 (cc c104 (cc c184 (cc c325 (cc c397 (cc c73 (cc c402 (cc c320 (cc c256 (cc c316 (cc c40 (cc c374 (cc c219 cn))))))))))))))))))))))))))))))))) (by decide)
  have c415 : certSat p [81,60,74,96,240,150,128,116,132,138,108,18] :=
    rup _ (cc c346 (cc c144 (cc c219 (cc c222 (cc c225 (cc c399 (cc c118 (cc c7 (cc c40 (cc c59 (cc c148 (cc c256 (cc c297 (cc c108 (cc c290 (cc c55 (cc c195 (cc c20 (cc c402 (cc c406 (cc c237 (cc c321 (cc c314 (cc c32 (cc c90 (cc c241 (cc c331 (cc c82 (cc c332 (cc c388 (cc c95 (cc c259 (cc c303 (cc c44 (cc c63 (cc c258 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c416 : certSat p [63,204,74,116,90,138,246,96,132,240,160] :=
    rup _ (cc c346 (cc c194 (cc c402 (cc c118 (cc c55 (cc c237 (cc c321 (cc c291 (cc c32 (cc c108 (cc c241 (cc c296 (cc c59 (cc c229 (cc c29 (cc c231 (cc c90 (cc c331 (cc c82 (cc c332 (cc c388 (cc c95 (cc c259 (cc c303 (cc c44 (cc c63 (cc c258 cn))))))))))))))))))))))))))) (by decide)
  have c417 : certSat p [160,60,90,138,246,240,132,74,116,96,108,80] :=
    rup _ (cc c371 (cc c416 (cc c20 (cc c195 (cc c201 (cc c55 (cc c104 (cc c290 (cc c324 (cc c108 (cc c297 (cc c59 (cc c228 (cc c29 (cc c208 (cc c232 (cc c25 (cc c90 (cc c215 (cc c315 (cc c330 (cc c66 (cc c82 (cc c311 (cc c322 (cc c73 cn)))))))))))))))))))))))))) (by decide)
  have c418 : certSat p [55,90,138,132,240,74,116,96,150,128,18] :=
    rup _ (cc c181 (cc c184 (cc c399 (cc c415 (cc c417 (cc c198 (cc c316 (cc c20 (cc c194 (cc c55 (cc c291 (cc c108 (cc c296 (cc c59 (cc c223 (cc c229 (cc c26 (cc c29 (cc c224 (cc c231 (cc c90 cn))))))))))))))))))))) (by decide)
  have c419 : certSat p [15,170,54,208,80,18,186,230,128,116,198] :=
    rup _ (cc c132 (cc c135 (cc c86 (cc c267 (cc c44 (cc c178 (cc c268 (cc c16 (cc c121 (cc c366 (cc c370 cn))))))))))) (by decide)
  have c420 : certSat p [170,186,128,18,54,208,80,116,230,16,198] :=
    rup _ (cc c419 (cc c3 (cc c131 (cc c137 (cc c98 (cc c127 (cc c370 (cc c122 (cc c366 (cc c0 (cc c268 (cc c120 (cc c44 (cc c16 (cc c180 cn))))))))))))))) (by decide)
  have c421 : certSat p [119,6,230,16,198] :=
    rup _ (cc c180 (cc c267 (cc c86 (cc c135 (cc c3 (cc c131 (cc c137 (cc c16 (cc c98 (cc c120 (cc c127 (cc c0 cn)))))))))))) (by decide)
  have c422 : certSat p [121,16,230,128,116,198] :=
    rup _ (cc c122 (cc c421 (cc c44 (cc c178 (cc c268 (cc c366 (cc c121 (cc c127 (cc c16 (cc c98 (cc c132 (cc c137 (cc c3 cn))))))))))))) (by decide)
  have c423 : certSat p [11,16,116,230,198] :=
    rup _ (cc c1 (cc c121 (cc c127 (cc c421 (cc c98 (cc c44 (cc c137 (cc c178 (cc c3 (cc c16 (cc c132 cn))))))))))) (by decide)
  have c424 : certSat p [125,80,18,112,54] :=
    rup _ (cc c189 (cc c250 (cc c17 (cc c185 (cc c40 (cc c218 (cc c245 (cc c26 (cc c36 (cc c145 (cc c147 (cc c7 cn)))))))))))) (by decide)
  have c425 : certSat p [143,80,90,208] :=
    rup _ (cc c223 (cc c229 (cc c26 (cc c29 (cc c224 (cc c231 (cc c90 cn))))))) (by decide)
  have c426 : certSat p [80,208,116,198,128,132,246,138,90,54,18,112] :=
    rup _ (cc c425 (cc c424 (cc c59 (cc c296 (cc c108 (cc c142 (cc c291 (cc c55 (cc c287 (cc c422 (cc c423 (cc c48 (cc c367 cn))))))))))))) (by decide)
  have c427 : certSat p [161,54,150,128,18,116,132,246,138,198,90] :=
    rup _ (cc c256 (cc c316 (cc c426 (cc c144 (cc c219 (cc c222 (cc c7 (cc c40 (cc c59 (cc c148 (cc c245 (cc c297 (cc c36 (cc c108 (cc c249 (cc c252 (cc c141 (cc c290 (cc c64 (cc c55 (cc c279 (cc c288 (cc c52 (cc c274 (cc c280 (cc c48 (cc c189 (cc c17 (cc c191 (cc c377 (cc c98 (cc c120 (cc c129 (cc c137 (cc c101 (cc c3 (cc c270 (cc c133 (cc c44 (cc c16 (cc c178 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c428 : certSat p [230,10,128,14,116,120,54,232] :=
    rup _ (cc c367 (cc c98 (cc c48 (cc c125 (cc c137 (cc c276 (cc c0 (cc c3 (cc c52 (cc c120 (cc c129 (cc c133 (cc c280 (cc c16 (cc c101 (cc c178 (cc c270 (cc c44 cn)))))))))))))))))) (by decide)
  have c429 : certSat p [124,120,81,54,18] :=
    rup _ (cc c48 (cc c349 (cc c249 cn))) (by decide)
  have c430 : certSat p [120,14,128,54,116,232,81,18] :=
    rup _ (cc c429 (cc c124 (cc c189 (cc c428 (cc c17 (cc c191 cn)))))) (by decide)
  have c431 : certSat p [81,54,128,150,18,116,132,246,138] :=
    rup _ (cc c222 (cc c59 (cc c297 (cc c108 (cc c141 (cc c290 (cc c55 (cc c288 (cc c430 (cc c50 (cc c274 (cc c349 (cc c52 (cc c252 (cc c279 (cc c64 cn)))))))))))))))) (by decide)
  have c432 : certSat p [112,54,160,80,74,116,90,138,246,96,132,240,198,128,18] :=
    rup _ (cc c426 (cc c92 (cc c226 (cc c416 (cc c26 (cc c218 (cc c40 (cc c375 (cc c185 (cc c17 cn)))))))))) (by decide)
  have c433 : certSat p [121,106,128,150] :=
    rup _ (cc c248 (cc c274 (cc c36 (cc c52 (cc c252 (cc c279 (cc c64 cn))))))) (by decide)
  have c434 : certSat p [184,128,116,150,132,138,240,96,18] :=
    rup _ (cc c399 (cc c414 (cc c164 (cc c167 (cc c170 (cc c78 (cc c213 (cc c418 (cc c427 (cc c431 (cc c432 (cc c42 (cc c186 (cc c247 (cc c371 (cc c417 (cc c17 (cc c433 (cc c196 (cc c188 (cc c191 (cc c66 (cc c48 (cc c315 (cc c124 (cc c90 (cc c232 (cc c29 (cc c228 (cc c59 (cc c297 (cc c108 (cc c141 (cc c290 (cc c428 (cc c55 (cc c288 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c435 : certSat p [90,112,54,116,138,96,132,240,128,18,150] :=
    rup _ (cc c399 (cc c434 (cc c431 (cc c264 (cc c44 (cc c265 (cc c426 (cc c427 (cc c232 (cc c432 (cc c29 (cc c207 cn)))))))))))) (by decide)
  have c436 : certSat p [11,54,116,128,132,96,138,240,150,18,120] :=
    rup _ (cc c124 (cc c399 (cc c434 (cc c48 (cc c169 (cc c264 (cc c188 (cc c44 (cc c17 (cc c265 (cc c186 (cc c435 (cc c164 (cc c12 (cc c398 (cc c174 (cc c136 (cc c108 (cc c423 (cc c291 (cc c287 (cc c55 cn)))))))))))))))))))))) (by decide)
  have c437 : certSat p [231,54,116,138,96,132,240,128,18,150] :=
    rup _ (cc c191 (cc c287 (cc c399 (cc c434 (cc c17 (cc c55 (cc c169 (cc c186 (cc c291 (cc c435 (cc c108 (cc c164 (cc c174 (cc c12 cn)))))))))))))) (by decide)
  have c438 : certSat p [171,62,240,160] :=
    rup _ (cc c312 (cc c324 (cc c66 (cc c104 (cc c196 (cc c201 (cc c20 cn))))))) (by decide)
  have c439 : certSat p [187,220,96,170] :=
    rup _ (cc c320 (cc c332 (cc c73 (cc c95 (cc c238 (cc c240 (cc c32 cn))))))) (by decide)
  have c440 : certSat p [187,170,76,96,174] :=
    rup _ (cc c215 (cc c439 (cc c25 (cc c328 (cc c210 (cc c76 cn)))))) (by decide)
  have c441 : certSat p [54,120,128,132,116,138,96,240,18,150] :=
    rup _ (cc c399 (cc c434 (cc c436 (cc c437 (cc c431 (cc c214 (cc c264 (cc c367 (cc c44 (cc c48 (cc c259 (cc c189 (cc c424 (cc c17 (cc c43 (cc c220 (cc c256 (cc c182 (cc c26 (cc c438 (cc c440 (cc c364 (cc c369 (cc c228 (cc c59 (cc c297 (cc c108 (cc c141 (cc c290 (cc c428 (cc c55 (cc c288 cn)))))))))))))))))))))))))))))))) (by decide)
  have c442 : certSat p [93,55,132,240,138,116,96,150,128,18] :=
    rup _ (cc c30 (cc c207 (cc c418 cn))) (by decide)
  have c443 : certSat p [74,55,132,240,138,116,96,150,128,18] :=
    rup _ (cc c418 (cc c434 (cc c206 (cc c214 (cc c25 cn))))) (by decide)
  have c444 : certSat p [91,188,40,76,96,174,240,60,132,246] :=
    rup _ (cc c30 (cc c164 (cc c206 (cc c230 (cc c12 (cc c25 (cc c174 (cc c210 (cc c108 (cc c76 (cc c291 (cc c328 (cc c55 (cc c194 (cc c20 (cc c198 (cc c438 (cc c439 (cc c82 (cc c369 (cc c322 (cc c90 (cc c73 (cc c315 (cc c311 (cc c66 cn)))))))))))))))))))))))))) (by decide)
  have c445 : certSat p [55,116,240,132,138,96,150,128,18] :=
    rup _ (cc c181 (cc c184 (cc c399 (cc c434 (cc c442 (cc c443 (cc c169 (cc c214 (cc c264 (cc c210 (cc c216 (cc c44 (cc c259 (cc c76 (cc c444 (cc c328 (cc c29 (cc c229 (cc c232 (cc c59 (cc c222 (cc c296 (cc c108 (cc c291 (cc c55 (cc c194 (cc c20 (cc c198 (cc c371 (cc c438 (cc c90 (cc c439 (cc c315 (cc c82 (cc c66 (cc c322 (cc c311 (cc c73 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c446 : certSat p [255,138,96,132,240,18,150] :=
    rup _ (cc c272 (cc c284 (cc c434 (cc c445 (cc c264 (cc c437 (cc c441 (cc c44 (cc c433 (cc c265 (cc c247 (cc c422 (cc c435 (cc c136 (cc c164 (cc c398 cn)))))))))))))))) (by decide)
  have c447 : certSat p [231,200,36,50,132,10] :=
    rup _ (cc c126 (cc c138 (cc c287 (cc c0 (cc c55 (cc c119 (cc c291 (cc c16 (cc c133 (cc c3 (cc c134 (cc c140 (cc c86 (cc c108 (cc c172 (cc c174 (cc c12 cn))))))))))))))))) (by decide)
  have c448 : certSat p [208,54,186,18,170,10,120,230,204] :=
    rup _ (cc c370 (cc c90 (cc c225 cn))) (by decide)
  have c449 : certSat p [54,120,92,18,170,186,204,36,132,234,128,138,96,240,150] :=
    rup _ (cc c346 (cc c441 (cc c118 (cc c179 (cc c257 (cc c260 (cc c266 (cc c269 (cc c63 (cc c101 (cc c304 (cc c130 (cc c447 (cc c448 (cc c331 (cc c369 (cc c82 (cc c211 (cc c333 (cc c76 (cc c95 (cc c326 cn)))))))))))))))))))))) (by decide)
  have c450 : certSat p [209,220,176,186,92] :=
    rup _ (cc c331 (cc c369 (cc c82 (cc c211 (cc c333 (cc c76 (cc c95 (cc c326 cn)))))))) (by decide)
  have c451 : certSat p [128,186,170,204,92,132,36,240,138,96,150,18,130] :=
    rup _ (cc c346 (cc c52 (cc c118 (cc c274 (cc c280 (cc c449 (cc c181 (cc c190 (cc c445 (cc c179 (cc c257 (cc c260 (cc c266 (cc c269 (cc c63 (cc c101 (cc c304 (cc c130 (cc c450 (cc c447 (cc c90 (cc c98 (cc c315 (cc c330 (cc c288 (cc c82 (cc c55 (cc c322 (cc c194 (cc c73 (cc c20 (cc c311 (cc c198 (cc c66 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c452 : certSat p [55,230,132,64] :=
    rup _ (cc c181 (cc c190 (cc c20 (cc c98 (cc c194 (cc c288 (cc c55 cn))))))) (by decide)
  have c453 : certSat p [105,80,186,208,170,18] :=
    rup _ (cc c147 (cc c246 (cc c7 (cc c364 (cc c145 (cc c26 cn)))))) (by decide)
  have c454 : certSat p [117,10,36,132,231] :=
    rup _ (cc c179 (cc c266 (cc c447 cn))) (by decide)
  have c455 : certSat p [208,122,96,240,132,118,18,91,106,186,170] :=
    rup _ (cc c30 (cc c164 (cc c230 (cc c351 (cc c90 (cc c225 (cc c315 (cc c330 (cc c453 (cc c82 (cc c36 (cc c217 (cc c322 (cc c248 (cc c73 (cc c48 (cc c311 (cc c124 (cc c365 (cc c66 (cc c181 (cc c198 (cc c452 (cc c138 (cc c454 (cc c44 (cc c259 (cc c262 (cc c78 (cc c169 (cc c398 (cc c444 (cc c136 (cc c140 (cc c3 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c456 : certSat p [117,209,186,92] :=
    rup _ (cc c346 (cc c257 (cc c260 (cc c118 (cc c450 (cc c63 (cc c304 cn))))))) (by decide)
  have c457 : certSat p [231,122,10,132,62] :=
    rup _ (cc c100 (cc c126 (cc c191 (cc c359 (cc c0 (cc c17 (cc c122 (cc c189 (cc c48 cn))))))))) (by decide)
  have c458 : certSat p [229,48,14,10] :=
    rup _ (cc c125 (cc c137 (cc c0 (cc c3 (cc c120 (cc c133 (cc c16 cn))))))) (by decide)
  have c459 : certSat p [186,91,118,240,170,96,18,132,150,138,130] :=
    rup _ (cc c30 (cc c164 (cc c230 (cc c451 (cc c275 (cc c278 (cc c281 (cc c64 (cc c253 (cc c455 (cc c316 (cc c369 (cc c456 (cc c402 (cc c214 (cc c44 (cc c178 (cc c268 (cc c357 (cc c101 (cc c135 (cc c171 (cc c130 (cc c12 (cc c457 (cc c458 (cc c175 (cc c98 (cc c288 (cc c358 (cc c55 (cc c140 (cc c290 (cc c108 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c460 : certSat p [91,170,240,96,130,150,18,132,118] :=
    rup _ (cc c346 (cc c164 (cc c227 (cc c118 (cc c459 (cc c320 (cc c439 (cc c73 (cc c304 (cc c313 (cc c63 (cc c402 (cc c257 (cc c44 (cc c178 (cc c259 (cc c262 (cc c268 (cc c440 (cc c214 (cc c78 (cc c357 (cc c414 (cc c168 (cc c135 (cc c275 (cc c281 (cc c12 (cc c101 (cc c175 (cc c130 (cc c457 (cc c458 (cc c98 (cc c288 (cc c358 (cc c55 (cc c140 (cc c290 (cc c108 cn)))))))))))))))))))))))))))))))))))))))) (by decide)
  have c461 : certSat p [103,186,170,208,90,138,246,240,132,116,96,80,230,18,10] :=
    rup _ (cc c245 (cc c248 (cc c370 (cc c181 (cc c452 (cc c198 (cc c371 (cc c417 (cc c90 (cc c216 (cc c315 (cc c82 (cc c66 (cc c322 (cc c311 (cc c73 cn)))))))))))))))) (by decide)
  have c462 : certSat p [116,16,18,170,80,230,208,198,240,132,138,96,150,90,246,10,76,118] :=
    rup _ (cc c44 (cc c259 (cc c440 (cc c453 (cc c461 (cc c36 (cc c253 (cc c64 (cc c278 (cc c420 (cc c445 cn))))))))))) (by decide)
  have c463 : certSat p [121,104,130,150] :=
    rup _ (cc c248 (cc c274 (cc c36 (cc c52 (cc c253 (cc c278 (cc c64 cn))))))) (by decide)
  have c464 : certSat p [13,230,132,170,18,130,150,96,240,138,118] :=
    rup _ (cc c346 (cc c5 (cc c134 (cc c137 (cc c140 (cc c460 (cc c118 (cc c98 (cc c127 (cc c288 (cc c55 (cc c290 (cc c108 (cc c297 (cc c59 (cc c222 (cc c228 (cc c29 (cc c208 (cc c232 (cc c462 (cc c257 (cc c63 (cc c304 (cc c439 (cc c453 (cc c463 (cc c370 (cc c184 (cc c452 (cc c198 (cc c371 (cc c90 (cc c315 (cc c330 (cc c66 (cc c82 (cc c311 (cc c322 (cc c73 cn)))))))))))))))))))))))))))))))))))))))) (by decide)
  have c465 : certSat p [207,186,170,160] :=
    rup _ (cc c315 (cc c330 (cc c66 (cc c82 (cc c311 (cc c322 (cc c73 cn))))))) (by decide)
  have c466 : certSat p [209,117,138,186,248] :=
    rup _ (cc c346 (cc c331 (cc c257 (cc c260 (cc c263 (cc c456 (cc c118 (cc c82 (cc c165 (cc c207 (cc c228 (cc c63 (cc c333 (cc c59 (cc c304 (cc c297 (cc c95 (cc c108 (cc c326 (cc c173 (cc c76 (cc c12 (cc c211 (cc c169 (cc c25 (cc c78 (cc c212 cn))))))))))))))))))))))))))) (by decide)
  have c467 : certSat p [117,186,248,90,138,108,160,206] :=
    rup _ (cc c346 (cc c257 (cc c260 (cc c263 (cc c466 (cc c118 (cc c90 (cc c63 (cc c371 (cc c304 (cc c222 (cc c59 (cc c229 (cc c297 (cc c29 (cc c108 (cc c165 (cc c207 (cc c173 (cc c12 (cc c169 (cc c78 (cc c212 (cc c25 (cc c211 (cc c217 (cc c76 (cc c82 (cc c326 (cc c333 (cc c95 cn))))))))))))))))))))))))))))))) (by decide)
  have c468 : certSat p [93,40,138,248] :=
    rup _ (cc c165 (cc c228 (cc c12 (cc c59 (cc c173 (cc c297 (cc c108 cn))))))) (by decide)
  have c469 : certSat p [186,108,160,138,90,248,200,118,170] :=
    rup _ (cc c465 (cc c467 (cc c44 (cc c265 (cc c86 (cc c172 (cc c468 (cc c29 (cc c208 (cc c232 (cc c368 (cc c90 (cc c371 cn))))))))))))) (by decide)
  have c470 : certSat p [55,12,90,170,96,118,138,132,230] :=
    rup _ (cc c346 (cc c184 (cc c190 (cc c452 (cc c118 (cc c98 (cc c195 (cc c198 (cc c139 (cc c55 (cc c3 (cc c290 (cc c135 (cc c469 (cc c439 (cc c304 (cc c63 (cc c257 (cc c44 (cc c259 (cc c265 (cc c440 (cc c86 (cc c208 (cc c172 (cc c29 (cc c468 cn))))))))))))))))))))))))))) (by decide)
  have c471 : certSat p [36,10,230,184,115,12,116] :=
    rup _ (cc c178 (cc c268 (cc c357 (cc c358 (cc c135 (cc c98 (cc c458 cn))))))) (by decide)
  have c472 : certSat p [187,230,12,138,150,132,240,96,18,90,170,118] :=
    rup _ (cc c346 (cc c439 (cc c118 (cc c304 (cc c63 (cc c257 (cc c44 (cc c178 (cc c259 (cc c268 (cc c440 (cc c208 (cc c214 (cc c29 (cc c434 (cc c281 (cc c101 (cc c130 (cc c471 (cc c14 (cc c468 (cc c141 (cc c3 (cc c458 (cc c139 (cc c98 cn)))))))))))))))))))))))))) (by decide)
  have c473 : certSat p [117,218,178] :=
    rup _ (cc c346 (cc c257 (cc c260 (cc c118 (cc c76 (cc c63 (cc c326 (cc c304 (cc c95 cn))))))))) (by decide)
  have c474 : certSat p [77,230,150,132,138,240,96,18,118,12,186,90] :=
    rup _ (cc c208 (cc c211 (cc c214 (cc c217 (cc c29 (cc c82 (cc c333 (cc c473 (cc c44 (cc c434 (cc c178 (cc c268 (cc c281 (cc c101 (cc c130 (cc c471 (cc c14 (cc c468 (cc c141 (cc c3 (cc c458 (cc c139 (cc c98 cn))))))))))))))))))))))) (by decide)
  have c475 : certSat p [233,198,150,186,170,18,54,12,76,138,130] :=
    rup _ (cc c100 (cc c127 (cc c139 (cc c3 (cc c135 (cc c141 (cc c86 (cc c172 (cc c468 (cc c368 (cc c369 (cc c370 (cc c453 (cc c463 cn)))))))))))))) (by decide)
  have c476 : certSat p [92,116,132,54,138,96,240,18,150,130,186,170,76] :=
    rup _ (cc c368 (cc c369 (cc c365 (cc c453 (cc c463 (cc c48 (cc c441 (cc c275 cn)))))))) (by decide)
  have c477 : certSat p [15,93,138,198] :=
    rup _ (cc c135 (cc c141 (cc c86 (cc c468 (cc c172 cn))))) (by decide)
  have c478 : certSat p [116,230,138,96,240,18,150,130,170,132,118] :=
    rup _ (cc c44 (cc c460 (cc c464 (cc c178 (cc c265 (cc c268 (cc c470 (cc c472 (cc c474 (cc c475 (cc c476 (cc c98 (cc c477 (cc c458 (cc c130 (cc c101 (cc c281 (cc c52 (cc c436 (cc c274 cn)))))))))))))))))))) (by decide)
  have c479 : certSat p [93,36,76,182] :=
    rup _ (cc c165 (cc c207 (cc c12 (cc c25 (cc c169 (cc c212 (cc c78 cn))))))) (by decide)
  have c480 : certSat p [92,236,130,18,54,170,186,230,150,76,138] :=
    rup _ (cc c369 (cc c368 (cc c365 (cc c453 (cc c463 (cc c48 (cc c370 (cc c275 (cc c130 (cc c52 (cc c101 (cc c280 cn)))))))))))) (by decide)
  have c481 : certSat p [230,170,130,18,138,150,96,240,132,118] :=
    rup _ (cc c460 (cc c464 (cc c478 (cc c470 (cc c472 (cc c263 (cc c266 (cc c269 (cc c474 (cc c480 (cc c479 (cc c170 (cc c86 (cc c477 (cc c136 (cc c3 cn)))))))))))))))) (by decide)
  have c482 : certSat p [11,120,132,138,96,150,18,240,130] :=
    rup _ (cc c124 (cc c130 (cc c48 (cc c275 (cc c52 (cc c280 (cc c101 (cc c269 (cc c436 (cc c445 cn)))))))))) (by decide)
  have c483 : certSat p [55,143,90,240,170,132,232] :=
    rup _ (cc c184 (cc c359 (cc c402 (cc c256 (cc c316 (cc c40 (cc c425 (cc c219 cn)))))))) (by decide)
  have c484 : certSat p [80,59,240,170,90,143] :=
    rup _ (cc c223 (cc c425 (cc c26 (cc c316 (cc c218 (cc c402 (cc c375 cn))))))) (by decide)
  have c485 : certSat p [93,170,96,14,118,8,150,18,240,138,56,132,232] :=
    rup _ (cc c346 (cc c30 (cc c228 (cc c118 (cc c59 (cc c483 (cc c17 (cc c189 (cc c484 (cc c349 (cc c429 (cc c39 (cc c122 (cc c433 (cc c0 (cc c281 (cc c121 (cc c130 (cc c101 (cc c268 (cc c44 (cc c179 (cc c257 (cc c263 (cc c266 (cc c16 (cc c63 (cc c131 (cc c304 (cc c3 (cc c439 (cc c136 (cc c86 (cc c170 (cc c479 (cc c211 (cc c217 (cc c473 (cc c82 (cc c333 cn)))))))))))))))))))))))))))))))))))))))) (by decide)
  have c486 : certSat p [170,18,96,130,150,132,138,240,118] :=
    rup _ (cc c346 (cc c460 (cc c481 (cc c118 (cc c100 (cc c126 (cc c138 (cc c191 (cc c287 (cc c485 (cc c55 (cc c29 (cc c291 (cc c166 (cc c229 (cc c232 (cc c59 (cc c222 (cc c296 (cc c108 (cc c140 (cc c173 (cc c3 (cc c12 (cc c136 (cc c171 (cc c86 (cc c265 (cc c44 (cc c257 (cc c454 (cc c63 (cc c482 (cc c304 (cc c463 (cc c439 (cc c453 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c487 : certSat p [113,54,171,240] :=
    rup _ (cc c186 (cc c256 (cc c17 (cc c438 (cc c182 cn))))) (by decide)
  have c488 : certSat p [11,138,240,118,18,130,150,132,96] :=
    rup _ (cc c121 (cc c130 (cc c482 (cc c486 (cc c187 (cc c274 (cc c463 (cc c312 (cc c321 (cc c487 (cc c52 (cc c147 (cc c246 (cc c281 (cc c7 (cc c40 (cc c101 (cc c145 (cc c218 (cc c254 (cc c268 (cc c26 (cc c66 (cc c44 (cc c222 (cc c225 (cc c316 (cc c179 (cc c263 (cc c266 (cc c59 (cc c90 (cc c16 (cc c229 (cc c230 (cc c329 (cc c131 (cc c29 (cc c82 (cc c217 (cc c479 (cc c170 (cc c86 (cc c477 (cc c136 (cc c3 cn)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c489 : certSat p [121,112,118,10,132,138,246,90,198,18,130,150] :=
    rup _ (cc c122 (cc c463 (cc c0 (cc c147 (cc c246 (cc c126 (cc c7 (cc c40 (cc c145 (cc c218 (cc c26 (cc c222 (cc c59 (cc c229 (cc c297 (cc c29 (cc c108 (cc c477 (cc c290 (cc c55 (cc c288 (cc c98 (cc c137 (cc c458 (cc c3 (cc c178 (cc c136 (cc c44 (cc c86 (cc c266 cn)))))))))))))))))))))))))))))) (by decide)
  have c490 : certSat p [125,112,118,198,132,138,246,90,54,18] :=
    rup _ (cc c124 (cc c189 (cc c424 (cc c17 (cc c222 (cc c191 (cc c59 (cc c229 (cc c297 (cc c29 (cc c108 (cc c477 (cc c290 (cc c55 (cc c288 (cc c98 (cc c137 (cc c458 (cc c3 (cc c178 (cc c136 (cc c44 (cc c86 (cc c266 cn)))))))))))))))))))))))) (by decide)
  have c491 : certSat p [54,90,138,246,180,132,96,240,18,150,118,198,130] :=
    rup _ (cc c486 (cc c488 (cc c321 (cc c487 (cc c489 (cc c490 (cc c48 (cc c429 (cc c275 (cc c367 (cc c435 (cc c287 (cc c263 (cc c55 (cc c78 (cc c291 (cc c214 (cc c108 (cc c296 (cc c59 (cc c229 (cc c425 (cc c29 (cc c331 (cc c207 (cc c82 (cc c25 (cc c215 cn)))))))))))))))))))))))))))) (by decide)
  have c492 : certSat p [209,74,180,188,63,90,138,246,96,132,240] :=
    rup _ (cc c92 (cc c316 (cc c331 (cc c416 (cc c82 (cc c263 (cc c215 (cc c78 (cc c25 (cc c214 cn)))))))))) (by decide)
  have c493 : certSat p [37,138,96,132,240,18,150,118,130] :=
    rup _ (cc c164 (cc c167 (cc c170 (cc c173 (cc c486 (cc c491 (cc c312 (cc c321 (cc c324 (cc c181 (cc c184 (cc c104 (cc c201 (cc c20 (cc c194 (cc c55 (cc c291 (cc c108 (cc c296 (cc c59 (cc c229 (cc c29 (cc c207 (cc c231 (cc c492 (cc c90 (cc c425 (cc c314 (cc c219 (cc c66 (cc c40 (cc c256 cn)))))))))))))))))))))))))))))))) (by decide)
  have c494 : certSat p [205,81,18,138,132,96,240,150,118,130] :=
    rup _ (cc c230 (cc c314 (cc c329 (cc c144 (cc c219 (cc c222 (cc c486 (cc c488 (cc c493 (cc c7 (cc c59 (cc c312 (cc c321 (cc c148 (cc c229 (cc c66 (cc c82 (cc c29 (cc c256 (cc c217 (cc c40 (cc c479 (cc c184 (cc c245 (cc c79 (cc c81 (cc c263 (cc c36 (cc c44 (cc c249 (cc c265 (cc c491 (cc c140 (cc c471 (cc c126 (cc c191 (cc c0 (cc c17 (cc c122 (cc c189 (cc c48 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c495 : certSat p [81,138,96,132,240,18,150,118,130] :=
    rup _ (cc c219 (cc c222 (cc c225 (cc c486 (cc c488 (cc c493 (cc c494 (cc c59 (cc c312 (cc c324 (cc c90 (cc c297 (cc c104 (cc c316 (cc c201 (cc c66 (cc c254 (cc c40 (cc c487 (cc c452 (cc c138 (cc c454 (cc c397 (cc c136 (cc c172 (cc c3 (cc c12 (cc c140 (cc c174 (cc c108 cn)))))))))))))))))))))))))))))) (by decide)
  have c496 : certSat p [231,36,171,80,96,138,132,10] :=
    rup _ (cc c138 (cc c287 (cc c454 (cc c55 (cc c396 (cc c291 (cc c136 (cc c172 (cc c3 (cc c12 (cc c140 (cc c174 (cc c108 cn))))))))))))) (by decide)
  have c497 : certSat p [259,150,96,252] :=
    rup _ (cc c152 (cc c292 (cc c298 (cc c340 (cc c446 (cc c112 (cc c273 (cc c285 (cc c486 (cc c488 (cc c493 (cc c495 (cc c324 (cc c496 (cc c104 (cc c201 (cc c452 (cc c367 (cc c487 (cc c424 (cc c48 (cc c463 (cc c147 (cc c246 (cc c7 (cc c40 (cc c145 (cc c218 (cc c26 cn))))))))))))))))))))))))))))) (by decide)
  have c498 : certSat p [18,240,80,150,230,10,132,112,138,96,252] :=
    rup _ (cc c446 (cc c497 (cc c112 (cc c273 (cc c285 (cc c481 (cc c324 (cc c104 (cc c201 (cc c342 (cc c452 (cc c114 (cc c367 (cc c424 (cc c153 (cc c48 (cc c7 (cc c463 (cc c145 (cc c246 (cc c26 (cc c40 (cc c218 cn))))))))))))))))))))))) (by decide)
  have c499 : certSat p [54,208,112,170,36,92,218,80,138,62,116,10,128,124,230] :=
    rup _ (cc c367 (cc c48 (cc c366 (cc c268 (cc c44 (cc c261 (cc c264 (cc c353 (cc c354 (cc c320 (cc c329 (cc c17 (cc c73 (cc c90 (cc c185 (cc c313 (cc c315 (cc c40 (cc c66 (cc c254 cn)))))))))))))))))))) (by decide)
  have c500 : certSat p [119,248,36,233,234] :=
    rup _ (cc c47 (cc c264 (cc c267 (cc c358 (cc c134 (cc c140 (cc c86 (cc c108 (cc c171 (cc c175 (cc c12 cn))))))))))) (by decide)
  have c501 : certSat p [240,36,116,96,10,80,132,230,112,138,150,252] :=
    rup _ (cc c497 (cc c498 (cc c143 (cc c146 (cc c149 (cc c26 (cc c223 (cc c226 (cc c59 (cc c228 (cc c296 (cc c299 (cc c114 (cc c294 (cc c342 (cc c55 (cc c104 (cc c194 (cc c318 (cc c324 (cc c69 (cc c235 (cc c307 (cc c32 (cc c64 (cc c240 (cc c252 (cc c278 (cc c36 (cc c250 (cc c499 (cc c184 (cc c187 (cc c359 (cc c452 (cc c48 (cc c198 (cc c123 (cc c371 (cc c0 (cc c90 (cc c128 (cc c465 (cc c500 (cc c44 (cc c259 (cc c262 (cc c440 (cc c214 (cc c78 (cc c358 (cc c168 (cc c140 (cc c12 (cc c108 (cc c175 cn)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c502 : certSat p [170,76,160,92,204,174,96] :=
    rup _ (cc c440 (cc c369 (cc c465 (cc c90 cn)))) (by decide)
  have c503 : certSat p [165,104,150,22] :=
    rup _ (cc c150 (cc c306 (cc c7 (cc c64 (cc c146 (cc c253 (cc c36 cn))))))) (by decide)
  have c504 : certSat p [55,115,36,116,96,162,150,138,258,80,132,230,112] :=
    rup _ (cc c184 (cc c190 (cc c259 (cc c262 (cc c268 (cc c452 (cc c40 (cc c98 (cc c195 (cc c198 (cc c246 (cc c55 (cc c371 (cc c290 (cc c293 (cc c114 (cc c154 (cc c300 (cc c503 (cc c59 (cc c69 (cc c228 (cc c235 (cc c32 (cc c237 (cc c502 (cc c214 (cc c78 (cc c358 (cc c168 (cc c140 (cc c12 (cc c108 (cc c175 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c505 : certSat p [57,204,80,112,60] :=
    rup _ (cc c182 (cc c185 (cc c20 (cc c40 (cc c198 (cc c218 (cc c254 (cc c26 (cc c66 (cc c226 (cc c315 (cc c90 cn)))))))))))) (by decide)
  have c506 : certSat p [59,234,138,112,258,150,132,10,80,122,60] :=
    rup _ (cc c183 (cc c189 (cc c20 (cc c48 (cc c194 (cc c366 (cc c55 (cc c54 (cc c294 (cc c463 (cc c114 (cc c246 (cc c299 (cc c40 (cc c59 (cc c218 (cc c223 (cc c26 cn)))))))))))))))))) (by decide)
  have c507 : certSat p [115,36,112,80,138,116,10,230,150,162,96,168,60,258,132] :=
    rup _ (cc c268 (cc c504 (cc c367 (cc c506 (cc c17 (cc c182 (cc c185 (cc c505 (cc c20 (cc c40 (cc c92 (cc c230 (cc c314 (cc c198 (cc c245 (cc c425 (cc c66 (cc c59 (cc c312 (cc c228 (cc c73 (cc c238 (cc c32 (cc c234 (cc c240 (cc c69 (cc c307 (cc c64 (cc c252 (cc c278 (cc c36 (cc c499 (cc c250 cn))))))))))))))))))))))))))))))))) (by decide)
  have c508 : certSat p [205,178,80,138,184,218,36] :=
    rup _ (cc c91 (cc c92 (cc c329 (cc c400 cn)))) (by decide)
  have c509 : certSat p [65,128,10,36,119,132,56] :=
    rup _ (cc c23 (cc c183 (cc c195 (cc c17 (cc c55 (cc c187 (cc c359 (cc c290 (cc c500 (cc c128 (cc c280 (cc c0 (cc c52 (cc c123 (cc c276 (cc c48 cn)))))))))))))))) (by decide)
  have c510 : certSat p [36,10,138,132,80,112,96,252,116,230,150] :=
    rup _ (cc c346 (cc c497 (cc c501 (cc c118 (cc c199 (cc c317 (cc c323 (cc c507 (cc c44 (cc c258 (cc c261 (cc c264 (cc c273 (cc c387 (cc c63 (cc c112 (cc c73 (cc c303 (cc c284 (cc c238 (cc c508 (cc c32 (cc c505 (cc c234 (cc c509 (cc c69 (cc c20 (cc c151 (cc c194 (cc c55 (cc c294 (cc c114 (cc c153 (cc c299 (cc c7 (cc c59 (cc c143 (cc c223 (cc c26 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c511 : certSat p [128,121,258,138,132,246,80,150,198,230,116] :=
    rup _ (cc c433 (cc c422 (cc c148 (cc c142 (cc c108 (cc c290 (cc c296 (cc c55 (cc c59 (cc c294 (cc c223 (cc c114 (cc c26 (cc c153 (cc c143 (cc c7 cn)))))))))))))))) (by decide)
  have c512 : certSat p [59,122,138,112,150,132,10,80,258,246,90,198,116,252,230] :=
    rup _ (cc c189 (cc c48 (cc c511 (cc c54 (cc c278 (cc c284 (cc c463 (cc c64 (cc c112 (cc c246 (cc c307 (cc c273 (cc c40 (cc c44 (cc c489 (cc c218 (cc c268 (cc c149 (cc c26 (cc c506 (cc c69 (cc c223 (cc c199 (cc c318 (cc c59 (cc c104 (cc c299 (cc c342 (cc c114 cn))))))))))))))))))))))))))))) (by decide)
  have c513 : certSat p [54,204,116,150,138,80,10,132,112,96,252,230] :=
    rup _ (cc c497 (cc c367 (cc c510 (cc c164 (cc c170 (cc c173 (cc c512 (cc c17 (cc c185 (cc c505 (cc c40 (cc c199 (cc c218 (cc c245 (cc c498 (cc c26 (cc c149 (cc c223 (cc c59 (cc c296 (cc c299 (cc c108 (cc c114 (cc c142 (cc c342 (cc c104 (cc c318 (cc c69 (cc c307 (cc c64 (cc c252 (cc c278 (cc c36 (cc c422 (cc c250 (cc c48 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c514 : certSat p [175,76,116,180] :=
    rup _ (cc c209 (cc c259 (cc c25 (cc c44 (cc c213 (cc c264 (cc c78 cn))))))) (by decide)
  have c515 : certSat p [204,10,116,150,138,132,112,230,80,96,252] :=
    rup _ (cc c497 (cc c510 (cc c513 (cc c14 (cc c164 (cc c167 (cc c184 (cc c452 (cc c40 (cc c23 (cc c195 (cc c198 (cc c246 (cc c55 (cc c290 (cc c293 (cc c468 (cc c114 (cc c29 (cc c154 (cc c208 (cc c503 (cc c514 (cc c502 (cc c237 (cc c438 (cc c32 (cc c317 (cc c235 (cc c69 cn)))))))))))))))))))))))))))))) (by decide)
  have c516 : certSat p [153,122,198,230,116,16,102] :=
    rup _ (cc c252 (cc c278 (cc c36 (cc c422 (cc c250 (cc c48 cn)))))) (by decide)
  have c517 : certSat p [160,164,80,150,198,230,116,16,10,205] :=
    rup _ (cc c92 (cc c314 (cc c329 (cc c371 (cc c66 (cc c184 (cc c245 (cc c312 (cc c367 (cc c516 (cc c64 (cc c253 (cc c307 (cc c36 (cc c69 (cc c453 (cc c149 cn))))))))))))))))) (by decide)
  have c518 : certSat p [164,10,230,116,80,150,132,112,138,96,252] :=
    rup _ (cc c510 (cc c515 (cc c164 (cc c170 (cc c173 (cc c92 (cc c425 (cc c59 (cc c296 (cc c108 (cc c142 (cc c291 (cc c517 (cc c55 (cc c198 (cc c194 (cc c452 (cc c20 (cc c367 (cc c199 (cc c498 (cc c146 (cc c149 (cc c516 (cc c69 (cc c64 (cc c307 cn))))))))))))))))))))))))))) (by decide)
  have c519 : certSat p [10,112,230,116,80,150,132,96,138,252] :=
    rup _ (cc c497 (cc c510 (cc c515 (cc c518 (cc c164 (cc c173 (cc c92 (cc c314 (cc c234 (cc c318 (cc c425 (cc c32 (cc c59 (cc c238 (cc c296 (cc c299 (cc c108 (cc c114 (cc c291 (cc c342 (cc c55 (cc c104 (cc c194 (cc c199 (cc c323 (cc c20 (cc c73 (cc c198 (cc c312 (cc c66 cn)))))))))))))))))))))))))))))) (by decide)
  have c520 : certSat p [129,238,252,116] :=
    rup _ (cc c281 (cc c284 (cc c101 (cc c112 (cc c268 (cc c273 (cc c44 cn))))))) (by decide)
  have c521 : certSat p [198,40,258,138,132,128,80,150,121,230,116,11] :=
    rup _ (cc c422 (cc c511 (cc c136 (cc c173 (cc c86 (cc c12 (cc c171 cn))))))) (by decide)
  have c522 : certSat p [205,121,138,116,258,132,128,150,80,230,11] :=
    rup _ (cc c346 (cc c92 (cc c230 (cc c329 (cc c118 (cc c425 (cc c59 (cc c228 (cc c29 (cc c166 (cc c521 (cc c88 (cc c170 (cc c265 (cc c398 (cc c44 (cc c258 (cc c261 (cc c63 (cc c353 (cc c303 cn))))))))))))))))))))) (by decide)
  have c523 : certSat p [199,92,112,204,80,54,62,138,132,12,150,128,116,96] :=
    rup _ (cc c346 (cc c88 (cc c170 (cc c265 (cc c118 (cc c396 (cc c398 (cc c44 (cc c258 (cc c261 (cc c373 (cc c63 (cc c143 (cc c303 (cc c26 (cc c354 (cc c226 (cc c17 (cc c90 (cc c353 (cc c505 (cc c315 (cc c320 (cc c196 (cc c73 (cc c66 (cc c313 cn))))))))))))))))))))))))))) (by decide)
  have c524 : certSat p [186,208,184,116,92,218,36,8,150,128,54,62,138,80,232] :=
    rup _ (cc c351 (cc c353 (cc c78 (cc c261 (cc c262 (cc c44 cn)))))) (by decide)
  have c525 : certSat p [19,62,112,204,54,80,170,36,138,184,96,116,92,8,150,128,232,164] :=
    rup _ (cc c143 (cc c149 (cc c26 (cc c69 (cc c226 (cc c235 (cc c90 (cc c32 (cc c315 (cc c240 (cc c524 (cc c320 (cc c439 (cc c73 (cc c328 (cc c313 (cc c354 (cc c66 (cc c17 (cc c196 (cc c505 cn))))))))))))))))))))) (by decide)
  have c526 : certSat p [141,121,128,138,80,116,132,96,112,258,150,230,11] :=
    rup _ (cc c228 (cc c299 (cc c187 (cc c433 (cc c2 (cc c127 (cc c522 (cc c114 (cc c39 (cc c148 (cc c98 (cc c294 (cc c503 (cc c137 (cc c55 (cc c194 (cc c523 (cc c422 (cc c511 (cc c521 (cc c136 (cc c173 (cc c169 (cc c396 (cc c525 (cc c363 (cc c373 (cc c376 (cc c44 (cc c78 (cc c262 cn))))))))))))))))))))))))))))))) (by decide)
  have c527 : certSat p [121,128,80,138,258,116,132,96,112,150,230,11] :=
    rup _ (cc c433 (cc c526 (cc c148 (cc c59 (cc c223 (cc c300 (cc c26 (cc c114 (cc c143 (cc c153 (cc c7 cn))))))))))) (by decide)
  have c528 : certSat p [18,128,80,116,54,96,138,12,132,150,64,258,120] :=
    rup _ (cc c346 (cc c441 (cc c118 (cc c199 (cc c317 (cc c323 (cc c20 (cc c194 (cc c55 (cc c294 (cc c114 (cc c153 (cc c299 (cc c7 (cc c59 (cc c151 (cc c229 (cc c69 (cc c234 (cc c32 (cc c238 (cc c241 (cc c73 (cc c395 (cc c321 (cc c164 (cc c29 (cc c425 (cc c207 (cc c331 (cc c82 (cc c332 (cc c388 (cc c95 (cc c259 (cc c303 (cc c44 (cc c63 (cc c258 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c529 : certSat p [37,248,230,116,11] :=
    rup _ (cc c170 (cc c173 (cc c423 (cc c108 (cc c142 cn))))) (by decide)
  have c530 : certSat p [184,112,19,54,80,62,138,36,96,116,8,150,128,232,164] :=
    rup _ (cc c143 (cc c149 (cc c26 (cc c69 (cc c223 (cc c226 (cc c235 (cc c59 (cc c32 (cc c228 (cc c237 (cc c240 (cc c525 (cc c524 (cc c329 cn))))))))))))))) (by decide)
  have c531 : certSat p [112,132,116,80,138,96,150,230,252] :=
    rup _ (cc c497 (cc c519 (cc c2 (cc c124 (cc c127 (cc c130 (cc c98 (cc c520 (cc c137 (cc c190 (cc c527 (cc c48 (cc c188 (cc c249 (cc c17 (cc c183 (cc c528 (cc c9 (cc c143 (cc c503 (cc c26 (cc c223 (cc c59 (cc c296 (cc c299 (cc c529 (cc c114 (cc c294 (cc c55 (cc c194 (cc c530 (cc c398 (cc c88 (cc c136 (cc c423 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c532 : certSat p [240,128,132,18,138,96,116,120,150] :=
    rup _ (cc c441 (cc c445 cn)) (by decide)
  have c533 : certSat p [185,92,204,160,170,96,116] :=
    rup _ (cc c80 (cc c214 (cc c502 (cc c514 cn)))) (by decide)
  have c534 : certSat p [13,184,36,116,248,234,230,10,54,128,120] :=
    rup _ (cc c4 (cc c140 (cc c428 (cc c108 (cc c500 (cc c175 (cc c44 (cc c12 (cc c357 (cc c171 cn)))))))))) (by decide)
  have c535 : certSat p [54,128,132,18,150,138,116,36,230,120,204,160,96,258,58] :=
    rup _ (cc c441 (cc c17 (cc c199 (cc c317 (cc c182 (cc c188 (cc c20 (cc c48 (cc c195 (cc c124 (cc c276 (cc c55 (cc c52 (cc c290 (cc c293 (cc c280 (cc c114 (cc c154 (cc c300 (cc c7 (cc c59 (cc c150 (cc c228 (cc c69 (cc c235 (cc c32 (cc c237 (cc c533 (cc c534 (cc c373 (cc c471 (cc c44 cn)))))))))))))))))))))))))))))))) (by decide)
  have c536 : certSat p [128,36,230,116,204,160,96,138,18,258,132,150,58,106] :=
    rup _ (cc c433 (cc c532 (cc c535 (cc c317 (cc c18 (cc c190 (cc c452 (cc c98 (cc c195 (cc c127 (cc c55 (cc c509 (cc c290 (cc c293 (cc c44 (cc c114 (cc c262 (cc c268 (cc c154 (cc c300 (cc c7 (cc c59 (cc c150 (cc c228 (cc c69 (cc c235 (cc c32 (cc c237 (cc c533 (cc c78 (cc c358 (cc c168 (cc c140 (cc c12 (cc c108 (cc c175 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c537 : certSat p [184,36,230,132,115,10,116] :=
    rup _ (cc c357 (cc c471 (cc c171 (cc c137 (cc c140 (cc c12 (cc c98 (cc c175 (cc c288 (cc c108 (cc c55 (cc c290 cn)))))))))))) (by decide)
  have c538 : certSat p [135,166,18,258,160,171] :=
    rup _ (cc c194 (cc c293 (cc c438 (cc c114 (cc c317 (cc c154 (cc c69 (cc c7 (cc c150 cn))))))))) (by decide)
  have c539 : certSat p [36,58,230,132,18,160,204,96,116,150,252,138,106] :=
    rup _ (cc c497 (cc c536 (cc c278 (cc c520 (cc c64 (cc c130 (cc c270 (cc c307 (cc c44 (cc c259 (cc c537 (cc c81 (cc c214 (cc c479 (cc c502 (cc c312 (cc c538 (cc c66 (cc c55 (cc c196 (cc c195 (cc c20 (cc c452 (cc c182 (cc c17 cn))))))))))))))))))))))))) (by decide)
  have c540 : certSat p [137,48,150,252,116,106,58,246,230] :=
    rup _ (cc c57 (cc c195 (cc c288 (cc c291 (cc c452 (cc c98 (cc c108 (cc c17 (cc c141 (cc c188 (cc c458 (cc c124 (cc c130 (cc c48 (cc c520 (cc c433 cn)))))))))))))))) (by decide)
  have c541 : certSat p [171,58,230,132,18,258,160,96] :=
    rup _ (cc c237 (cc c312 (cc c32 (cc c66 (cc c235 (cc c196 (cc c538 (cc c55 (cc c195 (cc c20 (cc c452 (cc c182 (cc c17 cn))))))))))))) (by decide)
  have c542 : certSat p [137,62,96,138,132,18,150,116,252,106,58,246,230] :=
    rup _ (cc c195 (cc c540 (cc c20 (cc c178 (cc c199 (cc c44 (cc c446 (cc c273 (cc c112 cn))))))))) (by decide)
  have c543 : certSat p [92,160,204,170,96,116,180,90] :=
    rup _ (cc c29 (cc c208 (cc c502 (cc c514 cn)))) (by decide)
  have c544 : certSat p [132,138,96,230,150,116,252,80] :=
    rup _ (cc c497 (cc c531 (cc c42 (cc c186 (cc c220 (cc c247 (cc c256 (cc c26 (cc c371 (cc c143 (cc c539 (cc c541 (cc c14 (cc c164 (cc c167 (cc c173 (cc c543 (cc c468 (cc c290 (cc c55 (cc c195 (cc c542 (cc c452 (cc c182 (cc c17 cn))))))))))))))))))))))))) (by decide)
  have c545 : certSat p [241,170,96,166] :=
    rup _ (cc c317 (cc c323 (cc c69 (cc c73 (cc c234 (cc c238 (cc c32 cn))))))) (by decide)
  have c546 : certSat p [170,242,60,160,96,166] :=
    rup _ (cc c545 (cc c104 (cc c402 (cc c201 (cc c20 cn))))) (by decide)
  have c547 : certSat p [93,60,96,116,258,80,138] :=
    rup _ (cc c346 (cc c30 (cc c207 (cc c228 (cc c118 (cc c59 (cc c223 (cc c300 (cc c425 (cc c26 (cc c114 (cc c316 (cc c331 (cc c143 (cc c153 (cc c341 (cc c7 (cc c151 (cc c546 (cc c237 (cc c321 (cc c32 (cc c82 (cc c241 (cc c332 (cc c388 (cc c95 (cc c259 (cc c303 (cc c44 (cc c63 (cc c258 cn)))))))))))))))))))))))))))))))) (by decide)
  have c548 : certSat p [175,220,116] :=
    rup _ (cc c346 (cc c259 (cc c326 (cc c118 (cc c44 (cc c95 (cc c258 (cc c303 (cc c63 cn))))))))) (by decide)
  have c549 : certSat p [22,165,80,150,108] :=
    rup _ (cc c150 (cc c503 (cc c7 (cc c246 (cc c143 (cc c40 (cc c26 (cc c220 cn)))))))) (by decide)
  have c550 : certSat p [143,171,116,80,96,92,246] :=
    rup _ (cc c61 (cc c229 (cc c297 (cc c29 (cc c108 (cc c164 (cc c174 (cc c396 (cc c12 (cc c172 cn)))))))))) (by decide)
  have c551 : certSat p [171,60,58,80,150,258,138,116,96,246] :=
    rup _ (cc c237 (cc c312 (cc c324 (cc c547 (cc c32 (cc c550 (cc c235 (cc c59 (cc c299 (cc c114 (cc c154 (cc c342 (cc c104 (cc c317 (cc c69 (cc c549 (cc c184 (cc c254 (cc c17 (cc c66 (cc c182 (cc c198 (cc c20 cn))))))))))))))))))))))) (by decide)
  have c552 : certSat p [199,205,138,80,116] :=
    rup _ (cc c346 (cc c88 (cc c170 (cc c265 (cc c91 (cc c92 (cc c329 (cc c118 (cc c398 (cc c44 (cc c258 (cc c261 (cc c63 (cc c400 (cc c303 cn))))))))))))))) (by decide)
  have c553 : certSat p [109,60,170,96,80,150,230,116,10,16,138,58] :=
    rup _ (cc c42 (cc c184 (cc c17 (cc c182 (cc c505 (cc c20 (cc c552 (cc c198 (cc c517 (cc c72 (cc c318 (cc c546 cn)))))))))))) (by decide)
  have c554 : certSat p [205,170,258,60,138,80,108] :=
    rup _ (cc c92 (cc c230 (cc c371 (cc c425 (cc c198 (cc c313 (cc c59 (cc c20 (cc c73 (cc c299 (cc c200 (cc c323 (cc c114 (cc c104 (cc c342 cn))))))))))))))) (by decide)
  have c555 : certSat p [161,92,116,246,80,138,258,204,170,60] :=
    rup _ (cc c198 (cc c313 (cc c316 (cc c20 (cc c73 (cc c90 (cc c200 (cc c320 (cc c323 (cc c330 (cc c104 (cc c82 (cc c342 (cc c217 (cc c334 (cc c114 (cc c548 (cc c299 (cc c59 (cc c297 (cc c425 (cc c108 (cc c164 (cc c206 (cc c174 (cc c351 (cc c25 (cc c12 (cc c210 (cc c169 (cc c76 (cc c78 (cc c261 (cc c262 (cc c44 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c556 : certSat p [143,60,170,96,160,258,80] :=
    rup _ (cc c223 (cc c300 (cc c26 (cc c114 (cc c143 (cc c153 (cc c341 (cc c7 (cc c546 (cc c151 cn)))))))))) (by decide)
  have c557 : certSat p [121,128,60,204,58,80,150] :=
    rup _ (cc c187 (cc c433 (cc c17 (cc c247 (cc c505 cn))))) (by decide)
  have c558 : certSat p [235,120,128,10] :=
    rup _ (cc c128 (cc c280 (cc c0 (cc c52 (cc c123 (cc c276 (cc c48 cn))))))) (by decide)
  have c559 : certSat p [36,234,116,233,248,184,40] :=
    rup _ (cc c500 (cc c12 (cc c44 (cc c171 (cc c357 cn))))) (by decide)
  have c560 : certSat p [37,92,170,96,116,204,160] :=
    rup _ (cc c164 (cc c167 (cc c543 cn))) (by decide)
  have c561 : certSat p [138,116,150,252,80,96,230] :=
    rup _ (cc c497 (cc c544 (cc c193 (cc c286 (cc c289 (cc c547 (cc c98 (cc c127 (cc c139 (cc c192 (cc c551 (cc c553 (cc c554 (cc c555 (cc c533 (cc c556 (cc c560 (cc c59 (cc c296 (cc c108 (cc c175 (cc c559 (cc c102 (cc c520 (cc c557 (cc c558 cn)))))))))))))))))))))))))) (by decide)
  have c562 : certSat p [229,160,108,136,56] :=
    rup _ (cc c190 (cc c286 (cc c17 (cc c55 (cc c375 (cc c194 cn)))))) (by decide)
  have c563 : certSat p [235,10,116,252,120] :=
    rup _ (cc c102 (cc c558 (cc c520 cn))) (by decide)
  have c564 : certSat p [160,36,204,116,96,252,230,80,150] :=
    rup _ (cc c497 (cc c561 (cc c221 (cc c227 (cc c295 (cc c26 (cc c145 (cc c220 (cc c226 (cc c90 (cc c231 (cc c315 (cc c29 (cc c66 (cc c166 (cc c196 (cc c254 (cc c12 (cc c505 (cc c549 (cc c174 (cc c108 (cc c291 (cc c562 (cc c98 (cc c127 (cc c192 (cc c17 (cc c187 (cc c563 (cc c559 (cc c533 (cc c237 (cc c324 (cc c32 (cc c235 (cc c69 (cc c149 (cc c317 (cc c7 (cc c104 (cc c153 (cc c342 (cc c114 cn)))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c565 : certSat p [163,242,258,22] :=
    rup _ (cc c149 (cc c317 (cc c7 (cc c104 (cc c153 (cc c342 (cc c114 cn))))))) (by decide)
  have c566 : certSat p [61,242,258,136] :=
    rup _ (cc c193 (cc c199 (cc c55 (cc c104 (cc c293 (cc c342 (cc c114 cn))))))) (by decide)
  have c567 : certSat p [171,136,230,64,80,112,204,258,150,22,96] :=
    rup _ (cc c237 (cc c324 (cc c32 (cc c565 (cc c566 (cc c235 (cc c20 (cc c505 (cc c69 (cc c194 (cc c549 (cc c55 (cc c184 (cc c286 (cc c17 (cc c98 (cc c192 cn))))))))))))))))) (by decide)
  have c568 : certSat p [60,240,150,22,230,80,258,136,64,112,204] :=
    rup _ (cc c20 (cc c505 (cc c194 (cc c200 (cc c55 (cc c104 (cc c565 (cc c286 (cc c319 (cc c98 (cc c69 (cc c192 (cc c549 (cc c17 (cc c184 cn))))))))))))))) (by decide)
  have c569 : certSat p [198,153,54,102,116,16,230] :=
    rup _ (cc c423 (cc c516 (cc c367 cn))) (by decide)
  have c570 : certSat p [167,102,92,36,186,116,54,208,16,230,150,96] :=
    rup _ (cc c235 (cc c307 (cc c32 (cc c64 (cc c240 (cc c569 (cc c88 (cc c265 (cc c398 (cc c44 (cc c353 (cc c261 cn)))))))))))) (by decide)
  have c571 : certSat p [199,186,92,116,208] :=
    rup _ (cc c346 (cc c88 (cc c170 (cc c265 (cc c118 (cc c398 (cc c44 (cc c258 (cc c261 (cc c63 (cc c353 (cc c303 cn)))))))))))) (by decide)
  have c572 : certSat p [18,186,150,54,208,80,170,230,116,16,198] :=
    rup _ (cc c453 (cc c420 (cc c423 (cc c54 (cc c370 (cc c463 cn)))))) (by decide)
  have c573 : certSat p [36,204,230,150,96,80,116,252] :=
    rup _ (cc c497 (cc c561 (cc c564 (cc c221 (cc c227 (cc c295 (cc c198 (cc c256 (cc c313 (cc c316 (cc c26 (cc c90 (cc c145 (cc c231 (cc c29 (cc c166 (cc c12 (cc c174 (cc c108 (cc c142 (cc c291 (cc c567 (cc c73 (cc c320 (cc c323 (cc c571 (cc c568 (cc c181 (cc c566 (cc c572 (cc c318 (cc c146 (cc c149 (cc c570 (cc c69 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c574 : certSat p [243,166,150,54,208,80,230,116,258,76,96,204,37,246] :=
    rup _ (cc c200 (cc c318 (cc c324 (cc c341 (cc c90 (cc c164 (cc c167 (cc c170 (cc c69 (cc c114 (cc c231 (cc c514 (cc c149 (cc c294 (cc c543 (cc c440 (cc c198 (cc c572 (cc c20 (cc c142 (cc c193 (cc c108 (cc c55 (cc c290 cn)))))))))))))))))))))))) (by decide)
  have c575 : certSat p [48,14,150,252,116,122,106,229,137,246,230] :=
    rup _ (cc c458 (cc c124 (cc c130 (cc c48 (cc c520 (cc c433 cn)))))) (by decide)
  have c576 : certSat p [17,122,116,54,230,106,150,252,246] :=
    rup _ (cc c6 (cc c139 (cc c142 (cc c98 (cc c108 (cc c286 (cc c290 (cc c55 (cc c575 (cc c178 (cc c44 (cc c270 (cc c520 (cc c433 (cc c48 (cc c428 (cc c124 cn))))))))))))))))) (by decide)
  have c577 : certSat p [128,242,230,116,54,258,246,64,16,198,150,110,156,106] :=
    rup _ (cc c422 (cc c423 (cc c406 (cc c20 (cc c566 (cc c288 (cc c291 (cc c428 (cc c108 (cc c141 cn)))))))))) (by decide)
  have c578 : certSat p [58,242,258,80,112,204,150,252,116,106,48,246,230,54] :=
    rup _ (cc c540 (cc c17 (cc c566 (cc c505 cn)))) (by decide)
  have c579 : certSat p [166,54,230,80,204,96,252,116,150] :=
    rup _ (cc c497 (cc c561 (cc c573 (cc c221 (cc c227 (cc c295 (cc c170 (cc c26 (cc c145 (cc c220 (cc c226 (cc c90 (cc c231 (cc c315 (cc c29 (cc c208 (cc c574 (cc c565 (cc c69 (cc c503 (cc c549 (cc c39 (cc c246 (cc c249 (cc c254 (cc c576 (cc c66 (cc c423 (cc c198 (cc c577 (cc c520 (cc c270 (cc c44 (cc c178 (cc c578 (cc c192 (cc c98 (cc c286 (cc c458 (cc c141 (cc c108 (cc c291 (cc c55 (cc c566 (cc c194 (cc c20 cn)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c580 : certSat p [54,204,230,150,80,96,116,252] :=
    rup _ (cc c497 (cc c561 (cc c573 (cc c579 (cc c221 (cc c227 (cc c295 (cc c167 (cc c170 (cc c235 (cc c307 (cc c319 (cc c26 (cc c32 (cc c64 (cc c226 (cc c237 (cc c278 (cc c90 (cc c231 (cc c29 (cc c543 (cc c208 (cc c198 (cc c313 (cc c514 (cc c73 (cc c440 (cc c323 (cc c104 (cc c200 (cc c341 (cc c20 (cc c114 (cc c193 (cc c294 (cc c55 (cc c290 (cc c108 (cc c142 (cc c420 (cc c569 (cc c146 cn))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c581 : certSat p [243,92,96,116,204,37,150,22,230,80,258,60,136,112] :=
    rup _ (cc c105 (cc c324 (cc c568 (cc c560 (cc c198 cn))))) (by decide)
  have c582 : certSat p [204,116,96,150,230,80,252] :=
    rup _ (cc c497 (cc c561 (cc c573 (cc c580 (cc c221 (cc c227 (cc c167 (cc c181 (cc c184 (cc c190 (cc c26 (cc c98 (cc c145 (cc c220 (cc c226 (cc c288 (cc c549 (cc c90 (cc c231 (cc c29 (cc c581 (cc c208 (cc c565 (cc c514 (cc c69 (cc c235 (cc c319 (cc c32 (cc c104 (cc c237 (cc c323 (cc c502 (cc c73 (cc c313 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c583 : certSat p [63,136,96,80,150,22,230,258,172] :=
    rup _ (cc c182 (cc c194 (cc c200 (cc c55 (cc c565 (cc c286 (cc c98 (cc c192 (cc c17 (cc c184 (cc c549 (cc c69 (cc c235 (cc c319 (cc c32 (cc c104 (cc c237 (cc c323 (cc c73 cn))))))))))))))))))) (by decide)
  have c584 : certSat p [198,153,16,116,54,230,150,208,80,170,186] :=
    rup _ (cc c569 (cc c572 (cc c146 cn))) (by decide)
  have c585 : certSat p [199,40,186,116,208] :=
    rup _ (cc c170 (cc c571 (cc c12 (cc c165 cn)))) (by decide)
  have c586 : certSat p [136,64,116,230,208,80,186,246,258,150,96,22,172] :=
    rup _ (cc c583 (cc c20 (cc c181 (cc c193 (cc c566 (cc c55 (cc c318 (cc c324 (cc c290 (cc c108 (cc c142 (cc c175 (cc c585 (cc c572 (cc c584 (cc c149 (cc c64 (cc c69 (cc c307 cn))))))))))))))))))) (by decide)
  have c587 : certSat p [105,54,116,230,17,150,252,246] :=
    rup _ (cc c39 (cc c249 (cc c576 cn))) (by decide)
  have c588 : certSat p [161,116,150,96,230,252,80] :=
    rup _ (cc c198 (cc c313 (cc c316 (cc c497 (cc c561 (cc c582 (cc c221 (cc c295 (cc c329 (cc c26 (cc c145 (cc c586 (cc c57 (cc c288 (cc c291 (cc c294 (cc c452 (cc c98 (cc c108 (cc c114 (cc c137 (cc c141 (cc c341 (cc c3 (cc c565 (cc c587 (cc c503 (cc c69 (cc c235 (cc c319 (cc c32 (cc c104 (cc c237 (cc c323 (cc c73 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c589 : certSat p [17,136,246,230] :=
    rup _ (cc c139 (cc c142 (cc c98 (cc c108 (cc c286 (cc c290 (cc c55 cn))))))) (by decide)
  have c590 : certSat p [16,153,186,116,208,54,102,246,230] :=
    rup _ (cc c569 (cc c134 (cc c585 (cc c3 (cc c175 (cc c141 (cc c108 cn))))))) (by decide)
  have c591 : certSat p [167,62,258,246,230,186,116,208,54,102,150] :=
    rup _ (cc c307 (cc c319 (cc c64 (cc c590 (cc c589 (cc c195 (cc c294 (cc c20 (cc c114 (cc c199 (cc c341 (cc c104 cn)))))))))))) (by decide)
  have c592 : certSat p [17,22,258,166,150,246,230,116,54,252] :=
    rup _ (cc c589 (cc c587 (cc c294 (cc c503 (cc c114 (cc c69 (cc c341 (cc c565 cn)))))))) (by decide)
  have c593 : certSat p [116,80,96,230,150,252] :=
    rup _ (cc c497 (cc c561 (cc c582 (cc c588 (cc c221 (cc c295 (cc c92 (cc c314 (cc c329 (cc c371 (cc c26 (cc c66 (cc c184 (cc c245 (cc c145 (cc c197 (cc c312 (cc c591 (cc c592 (cc c590 (cc c64 (cc c253 (cc c36 (cc c453 (cc c149 (cc c69 (cc c318 (cc c546 (cc c566 (cc c288 (cc c291 (cc c98 (cc c108 (cc c137 (cc c141 (cc c3 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c594 : certSat p [240,138,80,150,230,54,132,18,96,252] :=
    rup _ (cc c446 (cc c544 (cc c112 (cc c47 (cc c285 (cc c481 (cc c488 (cc c487 (cc c498 cn))))))))) (by decide)
  have c595 : certSat p [123,54,130,230,236] :=
    rup _ (cc c275 (cc c367 (cc c52 (cc c130 (cc c280 (cc c101 cn)))))) (by decide)
  have c596 : certSat p [79,171,132,258,230,96,110] :=
    rup _ (cc c143 (cc c218 (cc c40 (cc c186 (cc c256 (cc c541 cn)))))) (by decide)
  have c597 : certSat p [77,186,117] :=
    rup _ (cc c211 (cc c217 (cc c473 (cc c82 (cc c333 cn))))) (by decide)
  have c598 : certSat p [36,110,140,80,250,186,170,117] :=
    rup _ (cc c263 (cc c597 (cc c479 (cc c369 (cc c364 (cc c26 (cc c223 (cc c59 (cc c227 (cc c295 (cc c29 (cc c108 (cc c166 (cc c174 (cc c12 cn))))))))))))))) (by decide)
  have c599 : certSat p [37,12,250,200] :=
    rup _ (cc c170 (cc c173 (cc c86 (cc c108 (cc c136 (cc c141 (cc c3 cn))))))) (by decide)
  have c600 : certSat p [138,54,80,150,132,230,96,252,20,140] :=
    rup _ (cc c497 (cc c544 (cc c59 (cc c269 (cc c272 (cc c223 (cc c112 (cc c26 (cc c285 (cc c143 (cc c595 (cc c7 (cc c594 (cc c151 (cc c545 (cc c596 (cc c43 (cc c246 (cc c424 (cc c463 (cc c48 cn))))))))))))))))))))) (by decide)
  have c601 : certSat p [137,80,150,230,96,252] :=
    rup _ (cc c57 (cc c195 (cc c288 (cc c291 (cc c294 (cc c497 (cc c593 (cc c452 (cc c98 (cc c114 (cc c263 (cc c266 (cc c137 (cc c153 (cc c299 (cc c599 (cc c600 (cc c221 (cc c227 (cc c295 (cc c26 (cc c108 (cc c226 (cc c174 (cc c12 (cc c166 (cc c29 (cc c231 (cc c479 (cc c90 (cc c597 (cc c329 cn)))))))))))))))))))))))))))))))) (by decide)
  have c602 : certSat p [83,54,230,136,96,204,171,258,150] :=
    rup _ (cc c28 (cc c145 (cc c220 (cc c324 (cc c567 (cc c566 (cc c183 (cc c505 (cc c17 cn))))))))) (by decide)
  have c603 : certSat p [65,138,36,200,258,80,150,108,96,230,166,18,171] :=
    rup _ (cc c23 (cc c183 (cc c195 (cc c198 (cc c438 (cc c541 (cc c317 (cc c289 (cc c69 (cc c589 (cc c549 (cc c154 (cc c114 (cc c299 (cc c59 (cc c297 (cc c108 (cc c141 (cc c174 (cc c3 (cc c12 (cc c134 (cc c172 (cc c86 cn)))))))))))))))))))))))) (by decide)
  have c604 : certSat p [54,36,136,230,200,258,80,150,96,166,171,204] :=
    rup _ (cc c324 (cc c602 (cc c566 (cc c26 (cc c143 (cc c218 (cc c221 (cc c603 (cc c20 (cc c182 (cc c194 (cc c17 (cc c55 (cc c192 (cc c286 (cc c98 cn)))))))))))))))) (by decide)
  have c605 : certSat p [249,36,200,16] :=
    rup _ (cc c141 (cc c174 (cc c3 (cc c12 (cc c134 (cc c172 (cc c86 cn))))))) (by decide)
  have c606 : certSat p [22,166,80,150,108,258,242] :=
    rup _ (cc c549 (cc c565 (cc c69 cn))) (by decide)
  have c607 : certSat p [77,136,258,80,150,230,96,117] :=
    rup _ (cc c211 (cc c214 (cc c263 (cc c266 (cc c597 (cc c473 (cc c78 (cc c329 (cc c96 (cc c240 (cc c167 (cc c439 (cc c32 (cc c324 (cc c235 (cc c604 (cc c184 (cc c190 (cc c606 (cc c98 (cc c145 (cc c154 (cc c139 (cc c26 (cc c114 (cc c605 (cc c221 (cc c293 (cc c299 (cc c55 (cc c59 (cc c289 (cc c297 (cc c108 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c608 : certSat p [23,248,136,258,80] :=
    rup _ (cc c145 (cc c154 (cc c26 (cc c114 (cc c221 (cc c293 (cc c299 (cc c55 (cc c59 (cc c289 (cc c297 (cc c108 cn)))))))))))) (by decide)
  have c609 : certSat p [22,158,80,150,166,258,242,96,136,230,172] :=
    rup _ (cc c606 (cc c566 (cc c583 (cc c254 (cc c20 (cc c66 (cc c198 cn))))))) (by decide)
  have c610 : certSat p [171,76,80,200,136,230,258,150,96] :=
    rup _ (cc c75 (cc c237 (cc c312 (cc c321 (cc c324 (cc c32 (cc c235 (cc c609 (cc c145 (cc c608 (cc c26 (cc c109 (cc c296 (cc c221 (cc c589 (cc c59 (cc c605 (cc c229 (cc c164 (cc c29 (cc c425 (cc c207 (cc c331 (cc c25 (cc c82 (cc c215 cn)))))))))))))))))))))))))) (by decide)
  have c611 : certSat p [23,80,200,170,96,136,230,118,150,130,258] :=
    rup _ (cc c145 (cc c151 (cc c154 (cc c608 (cc c26 (cc c114 (cc c109 (cc c296 (cc c221 (cc c341 (cc c589 (cc c59 (cc c566 (cc c605 (cc c546 (cc c164 (cc c316 (cc c425 cn)))))))))))))))))) (by decide)
  have c612 : certSat p [143,60,96,170,258,80,90] :=
    rup _ (cc c556 (cc c425 (cc c316 cn))) (by decide)
  have c613 : certSat p [161,60,80,150,136,230,258,22,96] :=
    rup _ (cc c198 (cc c313 (cc c20 (cc c583 cn)))) (by decide)
  have c614 : certSat p [18,208,150,186,130,54,80,10,170,230] :=
    rup _ (cc c453 (cc c370 (cc c463 cn))) (by decide)
  have c615 : certSat p [166,162,170,60,96,160] :=
    rup _ (cc c69 (cc c546 (cc c318 cn))) (by decide)
  have c616 : certSat p [249,37,150,170,96,186,80,230,236,136,258,22,50,130,200] :=
    rup _ (cc c111 (cc c290 (cc c296 (cc c164 (cc c599 (cc c55 (cc c131 (cc c193 (cc c16 (cc c612 (cc c613 (cc c121 (cc c59 (cc c465 (cc c221 (cc c26 (cc c226 (cc c90 (cc c371 (cc c184 (cc c245 (cc c367 (cc c614 (cc c149 (cc c615 (cc c307 (cc c64 (cc c252 (cc c36 (cc c463 (cc c250 (cc c48 cn)))))))))))))))))))))))))))))))) (by decide)
  have c617 : certSat p [109,120,104,130,230,236] :=
    rup _ (cc c184 (cc c245 (cc c595 (cc c36 (cc c48 (cc c250 cn)))))) (by decide)
  have c618 : certSat p [108,206,80,117,186,90,248,160] :=
    rup _ (cc c371 (cc c467 (cc c90 (cc c221 (cc c226 (cc c26 cn)))))) (by decide)
  have c619 : certSat p [105,160,136,170,96,258,150,80,208,186] :=
    rup _ (cc c252 (cc c453 (cc c64 (cc c149 (cc c307 (cc c69 (cc c615 (cc c318 (cc c566 cn))))))))) (by decide)
  have c620 : certSat p [160,90,230,150,136,96,258,80,117,130,248] :=
    rup _ (cc c346 (cc c257 (cc c266 (cc c269 (cc c607 (cc c118 (cc c610 (cc c63 (cc c304 (cc c439 (cc c465 (cc c618 (cc c218 (cc c26 (cc c226 (cc c619 (cc c463 (cc c617 cn)))))))))))))))))) (by decide)
  have c621 : certSat p [104,109,130,230,236,150] :=
    rup _ (cc c617 (cc c463 cn)) (by decide)
  have c622 : certSat p [105,164,150,80,208,186,170] :=
    rup _ (cc c252 (cc c453 (cc c64 (cc c149 (cc c307 (cc c69 cn)))))) (by decide)
  have c623 : certSat p [161,130,230,236,150,80,186,170,258,136,22,96] :=
    rup _ (cc c256 (cc c316 (cc c613 (cc c181 (cc c566 (cc c595 (cc c318 (cc c622 (cc c463 (cc c621 (cc c48 (cc c40 (cc c189 (cc c185 (cc c17 cn))))))))))))))) (by decide)
  have c624 : certSat p [93,80,96,150,230,136,258,130,117] :=
    rup _ (cc c30 (cc c207 (cc c47 (cc c179 (cc c263 (cc c266 (cc c269 (cc c607 (cc c25 (cc c479 (cc c610 (cc c215 (cc c611 (cc c616 (cc c623 (cc c620 cn)))))))))))))))) (by decide)
  have c625 : certSat p [80,230,150,96,252] :=
    rup _ (cc c346 (cc c497 (cc c593 (cc c601 (cc c118 (cc c47 (cc c257 (cc c266 (cc c269 (cc c272 (cc c607 (cc c63 (cc c112 (cc c610 (cc c304 (cc c285 (cc c439 (cc c611 (cc c624 (cc c623 (cc c369 (cc c465 (cc c619 (cc c90 (cc c621 (cc c371 cn)))))))))))))))))))))))))) (by decide)
  have c626 : certSat p [92,250,12,122,54,230,106,150,252,81,186,90] :=
    rup _ (cc c29 (cc c166 (cc c208 (cc c368 (cc c295 (cc c108 (cc c141 (cc c174 (cc c3 (cc c12 (cc c576 (cc c599 (cc c266 cn))))))))))))) (by decide)
  have c627 : certSat p [117,250,12,93,186] :=
    rup _ (cc c263 (cc c266 (cc c597 (cc c599 (cc c479 cn))))) (by decide)
  have c628 : certSat p [108,160,252,230,96,170,186,90,150,104,62] :=
    rup _ (cc c497 (cc c625 (cc c375 (cc c144 (cc c219 (cc c40 (cc c247 (cc c36 (cc c146 (cc c248 (cc c7 (cc c151 (cc c154 (cc c545 (cc c114 (cc c341 (cc c546 (cc c181 (cc c193 (cc c566 (cc c17 (cc c349 (cc c288 (cc c291 (cc c188 (cc c124 (cc c276 (cc c98 (cc c125 (cc c137 (cc c0 (cc c626 (cc c129 (cc c627 (cc c563 (cc c101 (cc c270 (cc c44 (cc c478 (cc c178 (cc c295 (cc c540 cn)))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c629 : certSat p [247,62,244,258,140] :=
    rup _ (cc c289 (cc c295 (cc c59 (cc c300 (cc c114 (cc c293 (cc c341 (cc c55 (cc c104 (cc c195 (cc c199 (cc c20 cn)))))))))))) (by decide)
  have c630 : certSat p [160,170,104,230,150,186,208,96,252] :=
    rup _ (cc c465 (cc c497 (cc c625 (cc c90 (cc c144 (cc c222 (cc c230 (cc c314 (cc c66 (cc c197 (cc c628 (cc c184 (cc c245 (cc c36 (cc c148 (cc c7 (cc c503 (cc c149 (cc c69 (cc c319 (cc c629 (cc c591 (cc c269 (cc c272 (cc c621 (cc c112 (cc c285 cn))))))))))))))))))))))))))) (by decide)
  have c631 : certSat p [170,208,104,230,150,186,252,96] :=
    rup _ (cc c497 (cc c625 (cc c630 (cc c144 (cc c219 (cc c222 (cc c256 (cc c313 (cc c40 (cc c73 (cc c184 (cc c245 (cc c323 (cc c36 (cc c148 (cc c7 (cc c503 (cc c149 (cc c69 (cc c319 (cc c104 (cc c200 (cc c629 (cc c591 (cc c269 (cc c272 (cc c621 (cc c112 (cc c285 cn))))))))))))))))))))))))))))) (by decide)
  have c632 : certSat p [208,104,150,96,230,186,252] :=
    rup _ (cc c497 (cc c625 (cc c631 (cc c219 (cc c225 (cc c237 (cc c312 (cc c324 (cc c90 (cc c32 (cc c314 (cc c235 (cc c66 (cc c256 (cc c40 (cc c245 (cc c36 (cc c148 (cc c503 (cc c565 (cc c69 cn))))))))))))))))))))) (by decide)
  have c633 : certSat p [117,104,96,252,230,186,150] :=
    rup _ (cc c269 (cc c272 (cc c597 (cc c625 (cc c632 (cc c112 (cc c144 (cc c219 (cc c316 (cc c331 (cc c369 (cc c285 (cc c82 (cc c30 (cc c621 (cc c321 (cc c40 (cc c628 (cc c247 (cc c21 (cc c200 (cc c36 (cc c546 (cc c146 (cc c151 (cc c7 cn)))))))))))))))))))))))))) (by decide)
  have c634 : certSat p [108,104,96,150,252,186,230] :=
    rup _ (cc c497 (cc c625 (cc c632 (cc c633 (cc c144 (cc c219 (cc c92 (cc c316 (cc c331 (cc c40 (cc c82 (cc c186 (cc c247 (cc c321 (cc c36 (cc c146 (cc c7 (cc c151 (cc c154 (cc c545 (cc c114 (cc c402 (cc c341 (cc c628 (cc c546 (cc c164 (cc c227 (cc c193 (cc c539 cn))))))))))))))))))))))))))))) (by decide)
  have c635 : certSat p [61,94,246,116,102,244,153,230,140,258] :=
    rup _ (cc c181 (cc c193 (cc c199 (cc c104 (cc c341 (cc c114 (cc c294 (cc c300 (cc c55 (cc c589 (cc c59 (cc c290 (cc c569 (cc c227 (cc c108 (cc c170 (cc c29 (cc c175 (cc c165 (cc c12 cn)))))))))))))))))))) (by decide)
  have c636 : certSat p [104,186,150,96,252,230] :=
    rup _ (cc c497 (cc c625 (cc c632 (cc c633 (cc c634 (cc c144 (cc c222 (cc c232 (cc c316 (cc c184 (cc c245 (cc c254 (cc c36 (cc c66 (cc c148 (cc c253 (cc c197 (cc c7 (cc c503 (cc c64 (cc c149 (cc c69 (cc c319 (cc c629 (cc c635 (cc c20 (cc c195 (cc c589 (cc c569 (cc c87 (cc c170 (cc c605 (cc c108 (cc c175 (cc c297 (cc c12 (cc c59 (cc c165 (cc c227 (cc c29 cn)))))))))))))))))))))))))))))))))))))))) (by decide)
  have c637 : certSat p [163,156,150,130,116,230,252,96,54,60] :=
    rup _ (cc c149 (cc c317 (cc c497 (cc c593 (cc c144 (cc c219 (cc c225 (cc c7 (cc c148 (cc c154 (cc c114 (cc c293 (cc c341 (cc c104 (cc c201 (cc c20 (cc c182 (cc c197 (cc c406 (cc c17 (cc c66 (cc c520 (cc c192 (cc c316 (cc c130 (cc c270 (cc c98 (cc c90 (cc c44 (cc c286 (cc c178 (cc c55 (cc c494 (cc c458 (cc c291 (cc c295 (cc c141 (cc c108 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c638 : certSat p [63,246,16,230,54] :=
    rup _ (cc c182 (cc c194 (cc c17 (cc c192 (cc c98 (cc c137 (cc c286 (cc c3 (cc c55 (cc c141 (cc c291 (cc c108 cn)))))))))))) (by decide)
  have c639 : certSat p [160,242,166,96,60,156] :=
    rup _ (cc c546 (cc c66 (cc c312 cn))) (by decide)
  have c640 : certSat p [109,60,150,252,186,116,230,96] :=
    rup _ (cc c41 (cc c184 (cc c254 (cc c593 (cc c636 (cc c225 (cc c39 (cc c249 (cc c252 (cc c64 (cc c279 (cc c307 (cc c637 (cc c69 (cc c318 (cc c639 (cc c198 (cc c316 (cc c20 (cc c90 (cc c182 (cc c194 (cc c406 (cc c230 (cc c17 (cc c520 (cc c192 (cc c130 (cc c270 (cc c98 (cc c44 (cc c137 (cc c286 (cc c178 (cc c265 (cc c55 (cc c458 (cc c291 (cc c6 (cc c626 (cc c638 (cc c477 (cc c295 cn))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c641 : certSat p [247,58,230,60,258,140] :=
    rup _ (cc c289 (cc c295 (cc c59 (cc c300 (cc c114 (cc c293 (cc c55 (cc c195 (cc c20 (cc c452 (cc c182 (cc c17 cn)))))))))))) (by decide)
  have c642 : certSat p [242,60,206,186,166,96,160] :=
    rup _ (cc c546 (cc c639 (cc c321 (cc c314 (cc c82 (cc c90 (cc c331 cn))))))) (by decide)
  have c643 : certSat p [243,166,258,20] :=
    rup _ (cc c318 (cc c341 (cc c69 (cc c114 (cc c149 (cc c154 (cc c7 cn))))))) (by decide)
  have c644 : certSat p [60,186,150,252,230,96] :=
    rup _ (cc c497 (cc c625 (cc c636 (cc c144 (cc c219 (cc c225 (cc c39 (cc c249 (cc c252 (cc c64 (cc c307 (cc c643 (cc c642 (cc c198 (cc c256 (cc c316 (cc c20 (cc c40 (cc c90 (cc c182 (cc c194 (cc c184 (cc c640 (cc c230 (cc c17 (cc c192 (cc c98 (cc c137 (cc c286 (cc c55 (cc c291 (cc c626 (cc c627 cn))))))))))))))))))))))))))))))))) (by decide)
  have c645 : certSat p [239,93,250,229,116] :=
    rup _ (cc c130 (cc c270 (cc c44 (cc c178 (cc c265 (cc c458 (cc c141 (cc c477 (cc c108 (cc c295 cn)))))))))) (by decide)
  have c646 : certSat p [93,122,130,106,150,252,250,229,186] :=
    rup _ (cc c125 (cc c137 (cc c627 (cc c645 (cc c520 (cc c52 (cc c433 (cc c280 (cc c48 (cc c101 (cc c124 (cc c129 (cc c0 cn))))))))))))) (by decide)
  have c647 : certSat p [128,116,230,36,132,184,6,122,130,106,150] :=
    rup _ (cc c52 (cc c433 (cc c280 (cc c48 (cc c124 (cc c0 (cc c537 (cc c129 (cc c44 (cc c101 (cc c270 cn))))))))))) (by decide)
  have c648 : certSat p [186,230,252,150,96] :=
    rup _ (cc c497 (cc c625 (cc c636 (cc c644 (cc c144 (cc c39 (cc c249 (cc c252 (cc c181 (cc c193 (cc c64 (cc c279 (cc c307 (cc c643 (cc c566 (cc c288 (cc c291 (cc c98 (cc c125 (cc c137 (cc c646 (cc c626 (cc c164 (cc c227 (cc c368 (cc c214 (cc c597 (cc c647 (cc c520 (cc c130 (cc c270 (cc c471 (cc c44 cn))))))))))))))))))))))))))))))))) (by decide)
  have c649 : certSat p [137,36,230,258,140,110,160,10,92,204,96,116,115] :=
    rup _ (cc c57 (cc c288 (cc c291 (cc c178 (cc c537 (cc c98 (cc c533 (cc c458 (cc c312 (cc c141 (cc c66 (cc c108 (cc c196 (cc c254 (cc c641 (cc c40 (cc c186 cn))))))))))))))))) (by decide)
  have c650 : certSat p [92,242,96,230,116,166,160,258,140,110,10,204,115,94] :=
    rup _ (cc c29 (cc c164 (cc c227 (cc c649 (cc c59 (cc c566 (cc c297 (cc c300 (cc c546 (cc c639 (cc c114 (cc c254 (cc c293 (cc c397 (cc c55 (cc c89 (cc c136 (cc c289 (cc c605 (cc c108 cn)))))))))))))))))))) (by decide)
  have c651 : certSat p [166,10,187,230,116,160,258,140,110,96,115,94,20] :=
    rup _ (cc c320 (cc c329 (cc c259 (cc c643 (cc c650 (cc c207 (cc c388 (cc c241 (cc c32 (cc c237 (cc c73 (cc c545 (cc c325 (cc c104 cn)))))))))))))) (by decide)
  have c652 : certSat p [239,116,230,150,20,187,110,160,258,140,96,94] :=
    rup _ (cc c103 (cc c130 (cc c270 (cc c282 (cc c44 (cc c651 (cc c151 (cc c307 (cc c7 (cc c64 (cc c146 (cc c252 (cc c36 (cc c621 (cc c247 (cc c40 cn)))))))))))))))) (by decide)
  have c653 : certSat p [10,115,116,230,150,20,187,160,258,140,96,110,94] :=
    rup _ (cc c268 (cc c271 (cc c651 (cc c652 (cc c151 (cc c307 (cc c520 (cc c7 (cc c64 (cc c366 (cc c146 (cc c252 (cc c36 (cc c247 (cc c250 (cc c40 (cc c48 (cc c184 (cc c367 cn))))))))))))))))))) (by decide)
  have c654 : certSat p [113,124,128,150,54] :=
    rup _ (cc c186 (cc c247 (cc c17 (cc c433 (cc c188 (cc c48 cn)))))) (by decide)
  have c655 : certSat p [115,230,96,150] :=
    rup _ (cc c45 (cc c265 (cc c271 (cc c497 (cc c593 (cc c648 (cc c144 (cc c219 (cc c222 (cc c225 (cc c320 (cc c329 (cc c90 (cc c232 (cc c316 (cc c652 (cc c653 (cc c520 (cc c124 (cc c127 (cc c423 (cc c98 (cc c190 (cc c654 (cc c40 (cc c245 (cc c254 (cc c66 (cc c197 (cc c312 (cc c73 (cc c325 (cc c629 (cc c587 (cc c589 (cc c36 (cc c195 (cc c253 (cc c20 (cc c64 (cc c635 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c656 : certSat p [153,54,140,116,94,102,230,132,62,244,258] :=
    rup _ (cc c629 (cc c635 (cc c20 (cc c195 (cc c55 (cc c589 (cc c290 (cc c569 (cc c108 (cc c170 (cc c175 (cc c297 (cc c12 (cc c59 (cc c165 (cc c227 (cc c29 cn))))))))))))))))) (by decide)
  have c657 : certSat p [11,128,150,140,116,94,230,244,258,160,110] :=
    rup _ (cc c124 (cc c127 (cc c98 (cc c190 (cc c286 (cc c654 (cc c40 (cc c245 (cc c254 (cc c66 (cc c197 (cc c656 (cc c64 (cc c253 (cc c36 (cc c433 (cc c249 (cc c48 cn)))))))))))))))))) (by decide)
  have c658 : certSat p [166,244,96,170,258,20] :=
    rup _ (cc c545 (cc c643 (cc c104 cn))) (by decide)
  have c659 : certSat p [116,230,150,96,252] :=
    rup _ (cc c346 (cc c655 (cc c497 (cc c593 (cc c648 (cc c118 (cc c44 (cc c144 (cc c219 (cc c222 (cc c225 (cc c320 (cc c329 (cc c332 (cc c258 (cc c270 (cc c90 (cc c63 (cc c520 (cc c232 (cc c316 (cc c303 (cc c95 (cc c241 (cc c32 (cc c237 (cc c73 (cc c325 (cc c657 (cc c658 (cc c151 (cc c307 (cc c7 (cc c64 (cc c146 (cc c252 (cc c36 (cc c247 (cc c250 (cc c40 (cc c184 (cc c254 (cc c367 (cc c66 (cc c48 (cc c197 (cc c122 (cc c629 (cc c656 (cc c57 (cc c589 (cc c421 (cc c87 (cc c170 (cc c605 (cc c108 (cc c175 (cc c297 (cc c12 (cc c59 (cc c165 (cc c227 (cc c29 cn))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c660 : certSat p [36,16,140,246,200,94] :=
    rup _ (cc c605 (cc c108 (cc c175 (cc c297 (cc c12 (cc c59 (cc c165 (cc c227 (cc c29 cn))))))))) (by decide)
  have c661 : certSat p [37,72,182,94] :=
    rup _ (cc c164 (cc c167 (cc c29 (cc c78 (cc c207 (cc c214 (cc c25 cn))))))) (by decide)
  have c662 : certSat p [230,96,150,252] :=
    rup _ (cc c346 (cc c497 (cc c625 (cc c648 (cc c659 (cc c118 (cc c219 (cc c222 (cc c225 (cc c215 (cc c329 (cc c257 (cc c263 (cc c266 (cc c90 (cc c63 (cc c232 (cc c316 (cc c304 (cc c661 (cc c439 (cc c312 (cc c66 (cc c196 (cc c254 (cc c40 (cc c186 (cc c641 (cc c660 (cc c139 (cc c589 (cc c98 (cc c195 (cc c190 (cc c20 (cc c17 (cc c182 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c663 : certSat p [93,156,96,117,12,250] :=
    rup _ (cc c346 (cc c231 (cc c257 (cc c627 (cc c118 (cc c329 (cc c63 (cc c90 (cc c304 (cc c316 (cc c439 (cc c66 (cc c312 cn))))))))))))) (by decide)
  have c664 : certSat p [117,140,96,94,12,250,150,252,52] :=
    rup _ (cc c346 (cc c179 (cc c257 (cc c260 (cc c269 (cc c272 (cc c662 (cc c118 (cc c16 (cc c112 (cc c126 (cc c191 (cc c63 (cc c119 (cc c285 (cc c304 (cc c0 (cc c124 (cc c130 (cc c101 (cc c280 (cc c52 (cc c275 (cc c48 (cc c187 (cc c463 (cc c17 (cc c246 (cc c186 (cc c40 (cc c218 (cc c254 (cc c663 (cc c29 (cc c227 (cc c230 (cc c59 (cc c223 (cc c26 (cc c225 (cc c90 (cc c316 (cc c450 (cc c66 (cc c439 (cc c312 cn)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c665 : certSat p [75,174,184,116] :=
    rup _ (cc c210 (cc c213 (cc c76 (cc c78 (cc c261 (cc c262 (cc c44 cn))))))) (by decide)
  have c666 : certSat p [105,112,116,8,150,56,252] :=
    rup _ (cc c39 (cc c246 (cc c249 (cc c40 (cc c184 (cc c17 (cc c189 (cc c48 (cc c122 (cc c433 (cc c0 (cc c520 (cc c130 cn))))))))))))) (by decide)
  have c667 : certSat p [108,166,150,242,258,78,112] :=
    rup _ (cc c40 (cc c219 (cc c26 (cc c606 (cc c145 cn))))) (by decide)
  have c668 : certSat p [171,116,150,252,94,184,96] :=
    rup _ (cc c237 (cc c312 (cc c321 (cc c324 (cc c497 (cc c659 (cc c32 (cc c126 (cc c191 (cc c235 (cc c241 (cc c548 (cc c665 (cc c388 (cc c82 (cc c217 (cc c331 (cc c25 (cc c206 (cc c29 (cc c231 (cc c90 (cc c224 (cc c314 (cc c66 (cc c256 (cc c666 (cc c667 (cc c245 (cc c36 (cc c148 (cc c503 (cc c565 (cc c69 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c669 : certSat p [243,64,258,134] :=
    rup _ (cc c200 (cc c341 (cc c20 (cc c114 (cc c193 (cc c294 (cc c55 cn))))))) (by decide)
  have c670 : certSat p [109,170,258,134,150,56,116,8,252] :=
    rup _ (cc c42 (cc c184 (cc c245 (cc c254 (cc c666 (cc c17 (cc c36 (cc c183 (cc c148 (cc c669 (cc c503 (cc c565 (cc c69 (cc c319 (cc c104 (cc c199 (cc c323 (cc c20 (cc c73 (cc c197 (cc c313 (cc c66 cn)))))))))))))))))))))) (by decide)
  have c671 : certSat p [160,186,140,170,96,258,108,158,80] :=
    rup _ (cc c465 (cc c66 (cc c371 (cc c196 (cc c90 (cc c556 (cc c226 (cc c59 (cc c26 (cc c221 cn)))))))))) (by decide)
  have c672 : certSat p [186,112,116,96,140,162,150,108,258,242,184,170] :=
    rup _ (cc c40 (cc c219 (cc c255 (cc c671 (cc c313 (cc c316 (cc c73 (cc c323 (cc c104 (cc c319 (cc c69 (cc c667 (cc c234 (cc c221 (cc c224 (cc c32 (cc c59 (cc c90 (cc c241 (cc c425 (cc c330 (cc c548 (cc c206 (cc c82 (cc c665 (cc c217 (cc c25 cn))))))))))))))))))))))))))) (by decide)
  have c673 : certSat p [112,162,140,170,96,258,116,94,150,108,242,184] :=
    rup _ (cc c40 (cc c672 (cc c219 (cc c255 (cc c320 (cc c329 (cc c73 (cc c313 (cc c66 (cc c196 (cc c556 (cc c59 (cc c221 (cc c227 (cc c26 (cc c29 (cc c226 (cc c231 (cc c90 cn))))))))))))))))))) (by decide)
  have c674 : certSat p [113,242,170,96,258,150,140,56] :=
    rup _ (cc c186 (cc c220 (cc c247 (cc c256 (cc c17 (cc c181 (cc c546 (cc c151 (cc c307 (cc c64 (cc c252 (cc c36 (cc c146 (cc c7 (cc c144 (cc c26 (cc c556 (cc c221 (cc c59 cn))))))))))))))))))) (by decide)
  have c675 : certSat p [242,184,116,170,140,150,108,258,96,94,56] :=
    rup _ (cc c674 (cc c40 (cc c673 (cc c219 (cc c255 (cc c71 (cc c317 (cc c667 (cc c104 (cc c221 (cc c224 (cc c325 (cc c59 (cc c73 (cc c311 (cc c320 (cc c66 (cc c316 (cc c90 (cc c425 (cc c330 (cc c206 (cc c82 (cc c217 (cc c334 (cc c25 (cc c548 (cc c665 cn)))))))))))))))))))))))))))) (by decide)
  have c676 : certSat p [80,206,78,160,108] :=
    rup _ (cc c26 (cc c371 (cc c226 (cc c90 cn)))) (by decide)
  have c677 : certSat p [140,36,94,96,252,150,202,12,250,52] :=
    rup _ (cc c497 (cc c662 (cc c664 (cc c126 (cc c191 (cc c287 (cc c398 (cc c668 (cc c670 (cc c675 (cc c341 (cc c669 (cc c114 (cc c198 (cc c154 (cc c300 (cc c59 (cc c221 (cc c227 (cc c29 (cc c231 (cc c676 (cc c144 (cc c219 (cc c7 (cc c643 (cc c40 (cc c146 (cc c307 (cc c247 (cc c64 (cc c36 (cc c252 cn))))))))))))))))))))))))))))))))) (by decide)
  have c678 : certSat p [141,250,258,134] :=
    rup _ (cc c296 (cc c299 (cc c108 (cc c114 (cc c289 (cc c294 (cc c55 cn))))))) (by decide)
  have c679 : certSat p [171,22,150,108,258,80,96] :=
    rup _ (cc c237 (cc c324 (cc c32 (cc c606 (cc c235 cn))))) (by decide)
  have c680 : certSat p [242,38,96,140,258,108,80,78,150] :=
    rup _ (cc c26 (cc c145 (cc c220 (cc c223 (cc c606 (cc c679 (cc c40 (cc c59 (cc c235 (cc c319 (cc c255 (cc c227 (cc c32 (cc c104 (cc c240 (cc c323 (cc c73 (cc c313 (cc c371 (cc c671 (cc c676 (cc c439 (cc c231 (cc c328 (cc c29 (cc c473 (cc c166 (cc c560 (cc c12 cn))))))))))))))))))))))))))))) (by decide)
  have c681 : certSat p [80,78,258,108,96,134,150,250] :=
    rup _ (cc c26 (cc c678 (cc c145 (cc c220 (cc c223 (cc c679 (cc c40 (cc c59 (cc c255 (cc c227 (cc c295 (cc c108 (cc c174 (cc c680 (cc c669 (cc c198 (cc c371 (cc c671 (cc c676 (cc c439 (cc c231 (cc c96 (cc c328 (cc c29 (cc c473 (cc c166 (cc c560 (cc c12 cn)))))))))))))))))))))))))))) (by decide)
  have c682 : certSat p [167,106,150,20] :=
    rup _ (cc c151 (cc c307 (cc c7 (cc c64 (cc c146 (cc c252 (cc c36 cn))))))) (by decide)
  have c683 : certSat p [81,108,252,96,202,12,250,52,150] :=
    rup _ (cc c144 (cc c219 (cc c222 (cc c225 (cc c497 (cc c662 (cc c40 (cc c191 (cc c186 (cc c247 (cc c256 (cc c17 (cc c682 (cc c181 (cc c643 (cc c546 (cc c639 (cc c642 (cc c314 (cc c215 (cc c90 (cc c232 (cc c664 (cc c677 (cc c668 (cc c661 (cc c81 cn))))))))))))))))))))))))))) (by decide)
  have c684 : certSat p [108,202,252,150,96,12,250,52] :=
    rup _ (cc c497 (cc c662 (cc c683 (cc c191 (cc c287 (cc c678 (cc c681 (cc c221 (cc c59 (cc c229 (cc c664 (cc c677 (cc c164 (cc c29 (cc c425 (cc c547 (cc c316 (cc c21 (cc c181 (cc c375 (cc c17 cn))))))))))))))))))))) (by decide)
  have c685 : certSat p [116,109,96,252,150] :=
    rup _ (cc c42 (cc c245 (cc c497 (cc c659 (cc c126 (cc c191 (cc c287 (cc c666 (cc c670 (cc c36 (cc c237 (cc c324 (cc c148 (cc c32 (cc c503 (cc c565 (cc c235 (cc c69 cn)))))))))))))))))) (by decide)
  have c686 : certSat p [17,96,150,252] :=
    rup _ (cc c5 (cc c133 (cc c136 (cc c142 (cc c497 (cc c662 (cc c684 (cc c287 (cc c685 (cc c678 (cc c266 (cc c664 (cc c599 (cc c166 (cc c229 (cc c12 (cc c59 (cc c174 (cc c295 (cc c108 cn)))))))))))))))))))) (by decide)
  have c687 : certSat p [109,120,150,258,96,134,56] :=
    rup _ (cc c184 (cc c245 (cc c254 (cc c17 (cc c183 (cc c189 (cc c669 (cc c48 (cc c249 (cc c36 (cc c148 (cc c503 (cc c565 (cc c69 (cc c235 (cc c319 (cc c32 (cc c104 (cc c237 (cc c199 (cc c323 (cc c20 (cc c73 (cc c197 (cc c313 (cc c66 cn)))))))))))))))))))))))))) (by decide)
  have c688 : certSat p [81,242,96,258,150,170,56,108] :=
    rup _ (cc c219 (cc c222 (cc c40 (cc c674 cn)))) (by decide)
  have c689 : certSat p [242,170,258,96,117,108,150,56,244] :=
    rup _ (cc c346 (cc c257 (cc c688 (cc c104 (cc c118 (cc c199 (cc c323 (cc c63 (cc c73 (cc c304 (cc c313 (cc c439 (cc c371 (cc c556 (cc c465 (cc c597 (cc c90 (cc c676 (cc c369 (cc c221 (cc c228 (cc c59 cn)))))))))))))))))))))) (by decide)
  have c690 : certSat p [80,142,170,174,76,160,96,108,206] :=
    rup _ (cc c371 (cc c676 (cc c502 (cc c221 (cc c228 (cc c59 cn)))))) (by decide)
  have c691 : certSat p [167,108,150,96,258,134,117,56] :=
    rup _ (cc c346 (cc c235 (cc c319 (cc c257 (cc c118 (cc c32 (cc c63 (cc c237 (cc c240 (cc c304 (cc c689 (cc c473 (cc c439 (cc c341 (cc c669 (cc c77 (cc c211 (cc c114 (cc c198 (cc c300 (cc c465 (cc c690 (cc c144 (cc c219 (cc c682 (cc c40 (cc c247 cn))))))))))))))))))))))))))) (by decide)
  have c692 : certSat p [81,170,166,96,150,258,56,108] :=
    rup _ (cc c144 (cc c688 (cc c643 cn))) (by decide)
  have c693 : certSat p [243,186,117,206,80,108,258,134] :=
    rup _ (cc c341 (cc c597 (cc c669 (cc c114 (cc c198 (cc c300 (cc c371 (cc c676 (cc c90 (cc c221 (cc c369 (cc c59 (cc c228 cn))))))))))))) (by decide)
  have c694 : certSat p [170,206,258,96,150,130,108,117,134,56] :=
    rup _ (cc c346 (cc c47 (cc c257 (cc c691 (cc c118 (cc c545 (cc c692 (cc c63 (cc c304 (cc c439 (cc c693 (cc c606 (cc c9 (cc c145 (cc c26 (cc c221 (cc c224 (cc c486 (cc c90 (cc c193 (cc c316 (cc c546 cn)))))))))))))))))))))) (by decide)
  have c695 : certSat p [80,206,16,246,200,182,258,150,108,171,96] :=
    rup _ (cc c321 (cc c679 (cc c145 (cc c154 (cc c26 (cc c114 (cc c224 (cc c299 (cc c90 (cc c232 (cc c331 (cc c660 (cc c82 (cc c661 (cc c215 cn))))))))))))))) (by decide)
  have c696 : certSat p [206,108,246,96,56,150,16,258,130,117,134] :=
    rup _ (cc c263 (cc c266 (cc c691 (cc c694 (cc c312 (cc c324 (cc c695 (cc c27 (cc c222 (cc c667 (cc c186 (cc c256 (cc c17 (cc c66 (cc c181 (cc c314 (cc c642 (cc c90 (cc c215 (cc c232 (cc c660 (cc c661 cn)))))))))))))))))))))) (by decide)
  have c697 : certSat p [187,182,16,246,200,258,80,150,108,96,220] :=
    rup _ (cc c215 (cc c439 (cc c679 (cc c145 (cc c154 (cc c26 (cc c114 (cc c221 (cc c299 (cc c59 (cc c229 (cc c660 (cc c661 cn))))))))))))) (by decide)
  have c698 : certSat p [23,200,246,16,80,208,258] :=
    rup _ (cc c145 (cc c154 (cc c26 (cc c114 (cc c221 (cc c299 (cc c59 (cc c229 (cc c425 (cc c660 (cc c164 cn))))))))))) (by decide)
  have c699 : certSat p [117,150,96,252] :=
    rup _ (cc c346 (cc c179 (cc c257 (cc c263 (cc c266 (cc c272 (cc c497 (cc c662 (cc c686 (cc c118 (cc c112 (cc c126 (cc c138 (cc c191 (cc c287 (cc c63 (cc c285 (cc c3 (cc c304 (cc c131 (cc c140 (cc c16 (cc c121 (cc c0 (cc c122 (cc c687 (cc c691 (cc c696 (cc c93 (cc c225 (cc c697 (cc c698 (cc c606 (cc c679 (cc c669 (cc c465 (cc c198 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c700 : certSat p [161,138,258,90,80,170,134] :=
    rup _ (cc c198 (cc c313 (cc c316 (cc c669 (cc c73 (cc c425 (cc c323 (cc c59 (cc c104 (cc c299 (cc c342 (cc c114 cn)))))))))))) (by decide)
  have c701 : certSat p [79,170,134,56,96,116,258,37] :=
    rup _ (cc c27 (cc c218 (cc c221 (cc c224 (cc c164 (cc c167 (cc c700 (cc c543 (cc c547 (cc c21 (cc c181 (cc c375 (cc c17 cn))))))))))))) (by decide)
  have c702 : certSat p [160,78,80,108,170,186] :=
    rup _ (cc c676 (cc c465 cn)) (by decide)
  have c703 : certSat p [170,186,108,258,80,150,134,96,56,116,37] :=
    rup _ (cc c13 (cc c164 (cc c701 (cc c702 (cc c198 (cc c700 (cc c669 (cc c60 (cc c680 cn))))))))) (by decide)
  have c704 : certSat p [186,80,258,150,108,96,134,56,116,37] :=
    rup _ (cc c164 (cc c703 (cc c321 (cc c679 (cc c82 (cc c145 (cc c154 (cc c331 (cc c26 (cc c114 (cc c425 (cc c221 (cc c299 (cc c59 cn)))))))))))))) (by decide)
  have c705 : certSat p [79,37,116,96,246,258,150,56,134] :=
    rup _ (cc c27 (cc c218 (cc c221 (cc c701 (cc c704 (cc c237 (cc c679 (cc c32 (cc c154 (cc c241 (cc c114 (cc c548 (cc c299 (cc c388 (cc c59 (cc c207 (cc c550 cn))))))))))))))))) (by decide)
  have c706 : certSat p [80,78,96,150,108,258,116,134,56,37] :=
    rup _ (cc c26 (cc c164 (cc c167 (cc c704 (cc c145 (cc c226 (cc c320 (cc c329 (cc c679 (cc c90 (cc c73 (cc c231 (cc c313 (cc c543 cn)))))))))))))) (by decide)
  have c707 : certSat p [37,116,96,258,150,56,108,134] :=
    rup _ (cc c164 (cc c173 (cc c705 (cc c706 (cc c144 (cc c219 (cc c225 (cc c40 (cc c186 (cc c247 (cc c256 (cc c17 (cc c682 (cc c181 (cc c643 (cc c692 (cc c639 (cc c642 (cc c237 (cc c314 (cc c32 (cc c90 (cc c241 (cc c232 (cc c548 (cc c29 (cc c388 (cc c207 cn)))))))))))))))))))))))))))) (by decide)
  have c708 : certSat p [78,220,36,16,246,116,166,96,242,158,56,150,108,258] :=
    rup _ (cc c548 (cc c667 (cc c186 (cc c220 (cc c256 (cc c17 (cc c26 (cc c66 (cc c181 (cc c222 (cc c225 (cc c314 (cc c642 (cc c90 (cc c388 (cc c232 (cc c665 (cc c660 (cc c398 (cc c89 cn)))))))))))))))))))) (by decide)
  have c709 : certSat p [171,16,246,36,258,116,96,150,108,56] :=
    rup _ (cc c237 (cc c312 (cc c324 (cc c32 (cc c235 (cc c241 (cc c708 (cc c27 (cc c221 (cc c606 (cc c396 (cc c154 (cc c89 (cc c114 (cc c698 (cc c299 (cc c232 (cc c660 cn)))))))))))))))))) (by decide)
  have c710 : certSat p [60,160,36,198,258,134,170,204,96,116,138,80] :=
    rup _ (cc c547 (cc c556 (cc c533 (cc c59 (cc c678 (cc c175 (cc c12 (cc c171 (cc c86 (cc c357 (cc c267 (cc c44 cn)))))))))))) (by decide)
  have c711 : certSat p [160,204,108,36,198,258,134,170,56,96,116,138,80] :=
    rup _ (cc c710 (cc c21 (cc c181 (cc c375 (cc c17 cn))))) (by decide)
  have c712 : certSat p [79,231,96,116,150,170,246,258,198] :=
    rup _ (cc c27 (cc c143 (cc c218 (cc c221 (cc c224 (cc c191 (cc c287 (cc c701 (cc c711 (cc c313 (cc c316 (cc c700 (cc c73 (cc c90 (cc c30 (cc c320 (cc c323 (cc c330 (cc c555 (cc c82 (cc c181 (cc c193 (cc c217 (cc c437 (cc c476 (cc c54 cn)))))))))))))))))))))))))) (by decide)
  have c713 : certSat p [80,150,108,258,78,170,134,96,36,116,198] :=
    rup _ (cc c26 (cc c681 (cc c145 (cc c175 (cc c12 (cc c171 (cc c86 (cc c267 (cc c44 (cc c259 (cc c357 (cc c214 (cc c440 (cc c702 (cc c198 (cc c313 (cc c669 (cc c73 (cc c606 (cc c323 (cc c319 (cc c104 cn)))))))))))))))))))))) (by decide)
  have c714 : certSat p [265] :=
    rup _ (cc c242 (cc c308 (cc c343 (cc c497 (cc c662 (cc c686 (cc c699 (cc c138 (cc c191 (cc c287 (cc c685 (cc c3 (cc c707 (cc c134 (cc c140 (cc c709 (cc c712 (cc c713 (cc c144 (cc c219 (cc c692 (cc c40 (cc c682 (cc c247 cn)))))))))))))))))))))))) (by decide)
  have c715 : certSat p [223,194,32] :=
    rup _ (cc c161 (cc c335 (cc c11 (cc c85 (cc c160 cn))))) (by decide)
  have c716 : certSat p [194,32,224] :=
    rup _ (cc c715 (cc c97 (cc c163 (cc c337 (cc c11 (cc c85 (cc c158 cn))))))) (by decide)
  have c717 : certSat p [150,108,36,96,258,170,81,116] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c144 (cc c219 (cc c117 (cc c118 (cc c155 (cc c176 (cc c40 (cc c15 (cc c247 (cc c177 (cc c682 (cc c692 (cc c18 (cc c191 (cc c655 (cc c659 (cc c44 (cc c283 (cc c258 (cc c63 (cc c156 (cc c301 (cc c94 (cc c203 (cc c24 (cc c204 (cc c716 (cc c338 (cc c116 (cc c310 (cc c64 (cc c278 (cc c52 (cc c654 (cc c276 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c718 : certSat p [61,256,116,230,126,122,206,36,140,246,258,244] :=
    rup _ (cc c22 (cc c199 (cc c104 (cc c341 (cc c669 (cc c114 (cc c58 (cc c290 (cc c300 (cc c589 (cc c108 (cc c59 (cc c175 (cc c227 (cc c12 (cc c165 (cc c171 (cc c29 (cc c232 (cc c90 (cc c329 (cc c571 (cc c86 (cc c423 (cc c267 (cc c44 (cc c268 (cc c271 (cc c112 (cc c284 (cc c52 (cc c366 (cc c276 (cc c48 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c719 : certSat p [251,16,116,230,122,126,256,206,140,36] :=
    rup _ (cc c110 (cc c175 (cc c12 (cc c165 (cc c171 (cc c660 (cc c232 (cc c90 (cc c329 (cc c571 (cc c86 (cc c423 (cc c267 (cc c44 (cc c268 (cc c271 (cc c112 (cc c284 (cc c52 (cc c366 (cc c276 (cc c48 cn)))))))))))))))))))))) (by decide)
  have c720 : certSat p [129,16,230,198,116,256] :=
    rup _ (cc c281 (cc c284 (cc c112 (cc c271 (cc c44 (cc c270 (cc c421 (cc c101 (cc c128 cn))))))))) (by decide)
  have c721 : certSat p [269,230,116,122,126,36,206,140,62,258,162,96] :=
    rup _ (cc c244 (cc c345 (cc c32 (cc c234 (cc c69 (cc c319 (cc c629 (cc c718 (cc c20 (cc c195 (cc c589 (cc c719 (cc c108 (cc c605 (cc c87 (cc c720 (cc c52 (cc c422 (cc c276 (cc c48 cn)))))))))))))))))))) (by decide)
  have c722 : certSat p [198,16,230,116,166,258,140,110,242,186,108,170,96] :=
    rup _ (cc c423 (cc c40 (cc c256 (cc c546 (cc c566 (cc c288 (cc c291 (cc c98 (cc c125 (cc c137 (cc c0 (cc c421 (cc c3 (cc c129 (cc c44 (cc c135 (cc c141 (cc c268 (cc c599 (cc c108 (cc c101 (cc c357 (cc c295 (cc c645 (cc c469 (cc c533 (cc c230 cn))))))))))))))))))))))))))) (by decide)
  have c723 : certSat p [147,194] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c156 (cc c301 (cc c117 (cc c155 (cc c176 (cc c716 (cc c15 (cc c204 (cc c177 (cc c24 (cc c94 (cc c203 cn))))))))))))))) (by decide)
  have c724 : certSat p [57,126,116,258,140,110,108,170,96,20,122,36,206,162] :=
    rup _ (cc c346 (cc c714 (cc c182 (cc c191 (cc c40 (cc c118 (cc c721 (cc c256 (cc c116 (cc c243 (cc c338 (cc c344 (cc c32 (cc c723 (cc c235 (cc c241 (cc c63 (cc c615 (cc c643 (cc c439 (cc c258 (cc c566 (cc c44 (cc c288 (cc c178 (cc c265 (cc c271 (cc c98 (cc c722 (cc c112 (cc c6 (cc c285 (cc c458 (cc c52 (cc c130 (cc c520 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c725 : certSat p [108,116,36,258,96,170,81] :=
    rup _ (cc c714 (cc c144 (cc c219 (cc c222 (cc c225 (cc c717 (cc c40 (cc c251 (cc c277 (cc c305 (cc c186 (cc c247 (cc c256 (cc c36 (cc c249 (cc c724 (cc c17 (cc c181 (cc c187 (cc c190 (cc c615 (cc c48 (cc c235 (cc c124 (cc c276 (cc c32 (cc c52 (cc c243 (cc c281 (cc c284 (cc c116 (cc c345 (cc c112 (cc c271 (cc c44 (cc c180 (cc c270 (cc c101 (cc c128 (cc c0 (cc c120 (cc c126 (cc c16 (cc c98 (cc c641 (cc c131 (cc c139 (cc c3 (cc c719 (cc c141 (cc c108 cn))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c726 : certSat p [63,244,170,156] :=
    rup _ (cc c197 (cc c200 (cc c66 (cc c104 (cc c313 (cc c323 (cc c73 cn))))))) (by decide)
  have c727 : certSat p [57,62,96,116,36,206,140,269,258,162] :=
    rup _ (cc c188 (cc c191 (cc c721 (cc c277 (cc c283 (cc c659 cn)))))) (by decide)
  have c728 : certSat p [167,16,116,206,36,140,258,54,102,96,170,156] :=
    rup _ (cc c714 (cc c71 (cc c235 (cc c319 (cc c32 (cc c726 (cc c243 (cc c629 (cc c116 (cc c345 (cc c727 (cc c17 (cc c183 (cc c192 (cc c20 (cc c199 (cc c104 (cc c669 (cc c287 (cc c290 (cc c98 (cc c108 (cc c137 (cc c175 (cc c3 (cc c12 (cc c135 (cc c165 (cc c660 (cc c232 (cc c90 (cc c329 (cc c570 (cc c571 (cc c277 (cc c423 (cc c718 (cc c367 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c729 : certSat p [123,166,96,116,109,258,134] :=
    rup _ (cc c346 (cc c714 (cc c49 (cc c188 (cc c275 (cc c118 (cc c687 (cc c277 (cc c305 (cc c52 (cc c69 (cc c285 (cc c234 (cc c32 (cc c244 (cc c116 (cc c338 (cc c344 (cc c723 (cc c112 (cc c63 (cc c271 (cc c258 (cc c44 cn)))))))))))))))))))))))) (by decide)
  have c730 : certSat p [59,115,186,36,134,81,10,116,122] :=
    rup _ (cc c189 (cc c192 (cc c178 (cc c48 (cc c122 (cc c0 (cc c126 (cc c98 (cc c137 (cc c286 (cc c458 (cc c471 (cc c55 (cc c141 (cc c81 (cc c214 (cc c291 (cc c479 (cc c108 (cc c368 (cc c295 cn))))))))))))))))))))) (by decide)
  have c731 : certSat p [151,186,81,36,116,258,64,54,134,122,96,166] :=
    rup _ (cc c346 (cc c714 (cc c277 (cc c305 (cc c669 (cc c118 (cc c69 (cc c234 (cc c32 (cc c244 (cc c116 (cc c338 (cc c344 (cc c723 (cc c63 (cc c258 (cc c44 (cc c271 (cc c112 (cc c285 (cc c52 (cc c520 (cc c130 (cc c730 (cc c17 (cc c182 (cc c191 (cc c20 (cc c193 (cc c566 (cc c537 (cc c291 (cc c81 (cc c169 (cc c214 (cc c12 (cc c479 (cc c174 (cc c368 (cc c108 (cc c295 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c732 : certSat p [166,116,96,258,81,36,170] :=
    rup _ (cc c346 (cc c714 (cc c144 (cc c725 (cc c118 (cc c643 (cc c658 (cc c184 (cc c245 (cc c201 (cc c325 (cc c342 (cc c73 (cc c114 (cc c320 (cc c293 (cc c729 (cc c731 (cc c685 (cc c271 (cc c44 (cc c258 (cc c63 (cc c723 (cc c338 (cc c116 (cc c244 (cc c310 (cc c32 (cc c64 (cc c234 (cc c252 (cc c69 (cc c36 (cc c565 (cc c148 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c733 : certSat p [116,96,258,36,170,81] :=
    rup _ (cc c714 (cc c222 (cc c225 (cc c725 (cc c732 (cc c184 (cc c245 (cc c254 (cc c71 (cc c235 (cc c319 (cc c728 (cc c32 (cc c726 (cc c142 (cc c243 (cc c629 (cc c116 (cc c108 (cc c727 (cc c290 (cc c17 (cc c183 (cc c20 (cc c669 (cc c199 (cc c104 cn))))))))))))))))))))))))))) (by decide)
  have c734 : certSat p [195,226,34] :=
    rup _ (cc c159 (cc c336 (cc c11 (cc c97 (cc c161 cn))))) (by decide)
  have c735 : certSat p [193,226,34] :=
    rup _ (cc c158 (cc c335 (cc c11 (cc c97 (cc c162 cn))))) (by decide)
  have c736 : certSat p [96,36,170,258,81] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c144 (cc c219 (cc c733 (cc c117 (cc c118 (cc c155 (cc c176 (cc c179 (cc c257 (cc c263 (cc c269 (cc c15 (cc c63 (cc c177 (cc c157 (cc c302 (cc c304 (cc c94 (cc c439 (cc c202 (cc c597 (cc c24 (cc c479 (cc c205 (cc c368 (cc c734 (cc c735 (cc c227 (cc c295 (cc c85 (cc c29 (cc c339 (cc c166 (cc c116 (cc c12 (cc c243 (cc c174 (cc c32 (cc c108 (cc c235 (cc c142 (cc c291 (cc c643 (cc c658 (cc c566 (cc c201 (cc c546 (cc c20 (cc c256 (cc c182 (cc c194 (cc c40 (cc c184 (cc c17 (cc c638 (cc c189 (cc c126 (cc c138 (cc c3 (cc c131 (cc c16 (cc c121 (cc c0 (cc c122 (cc c128 (cc c48 (cc c687 (cc c101 (cc c275 (cc c277 (cc c282 (cc c52 cn)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c737 : certSat p [123,102,170,244,110,60] :=
    rup _ (cc c188 (cc c249 (cc c36 (cc c247 (cc c40 (cc c184 (cc c254 (cc c17 (cc c726 (cc c183 (cc c20 cn))))))))))) (by decide)
  have c738 : certSat p [117,10,136,246,94,36,140] :=
    rup _ (cc c179 (cc c266 (cc c660 (cc c133 (cc c589 (cc c16 (cc c126 (cc c119 (cc c0 cn))))))))) (by decide)
  have c739 : certSat p [203,246,94,36,140] :=
    rup _ (cc c89 (cc c136 (cc c660 cn))) (by decide)
  have c740 : certSat p [116,202,220,187,36] :=
    rup _ (cc c548 (cc c398 (cc c388 (cc c665 cn)))) (by decide)
  have c741 : certSat p [62,122,94,36,140,220,187,244,258,60] :=
    rup _ (cc c629 (cc c20 (cc c739 (cc c183 (cc c195 (cc c740 (cc c266 (cc c738 (cc c660 (cc c124 (cc c589 (cc c48 (cc c191 (cc c187 (cc c17 cn))))))))))))))) (by decide)
  have c742 : certSat p [17,50,228,10] :=
    rup _ (cc c133 (cc c139 (cc c16 (cc c98 (cc c119 (cc c126 (cc c0 cn))))))) (by decide)
  have c743 : certSat p [117,10,36,60,58,258,140,94,228] :=
    rup _ (cc c179 (cc c266 (cc c742 (cc c660 (cc c289 (cc c641 (cc c447 cn))))))) (by decide)
  have c744 : certSat p [122,94,258,140,60,36,220,187,110,170,244] :=
    rup _ (cc c741 (cc c182 (cc c726 (cc c254 (cc c40 (cc c186 (cc c17 (cc c187 (cc c190 (cc c48 (cc c124 (cc c743 (cc c740 (cc c136 (cc c739 (cc c140 (cc c641 (cc c3 (cc c138 cn))))))))))))))))))) (by decide)
  have c745 : certSat p [117,234,36,60,58,258,140,94,228] :=
    rup _ (cc c269 (cc c743 (cc c101 (cc c130 cn)))) (by decide)
  have c746 : certSat p [194,60,258,36,81,170] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c723 (cc c219 (cc c222 (cc c225 (cc c736 (cc c117 (cc c118 (cc c155 (cc c176 (cc c236 (cc c239 (cc c63 (cc c15 (cc c73 (cc c157 (cc c302 (cc c304 (cc c177 (cc c322 (cc c325 (cc c95 (cc c94 (cc c333 (cc c202 (cc c82 (cc c24 (cc c329 (cc c205 (cc c90 (cc c735 (cc c232 (cc c85 (cc c744 (cc c339 (cc c51 (cc c249 (cc c275 (cc c737 (cc c116 (cc c146 (cc c251 (cc c309 (cc c349 (cc c64 (cc c19 (cc c190 (cc c279 (cc c52 (cc c280 (cc c745 (cc c740 (cc c136 (cc c739 (cc c140 (cc c641 (cc c3 (cc c138 cn))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c747 : certSat p [150,106,154,20,162] :=
    rup _ (cc c64 (cc c682 (cc c306 (cc c69 cn)))) (by decide)
  have c748 : certSat p [247,8,256,36,60,258,140,228,170,244,110,154,20,162,56] :=
    rup _ (cc c289 (cc c629 (cc c194 (cc c726 (cc c55 (cc c254 (cc c288 (cc c40 (cc c98 (cc c186 (cc c247 (cc c17 (cc c747 (cc c187 (cc c251 (cc c277 (cc c737 (cc c48 (cc c124 (cc c276 (cc c0 (cc c454 (cc c52 (cc c128 (cc c281 (cc c284 (cc c101 (cc c112 (cc c270 (cc c271 (cc c44 cn))))))))))))))))))))))))))))))) (by decide)
  have c749 : certSat p [125,126,256,116,8] :=
    rup _ (cc c124 (cc c276 (cc c0 (cc c52 (cc c128 (cc c281 (cc c284 (cc c101 (cc c112 (cc c270 (cc c271 (cc c44 cn)))))))))))) (by decide)
  have c750 : certSat p [59,60,244,110,170] :=
    rup _ (cc c183 (cc c186 (cc c20 (cc c40 (cc c726 (cc c254 cn)))))) (by decide)
  have c751 : certSat p [55,246,116,256,94,36,140,126,122] :=
    rup _ (cc c187 (cc c190 (cc c48 (cc c124 (cc c276 (cc c749 (cc c52 (cc c120 (cc c126 (cc c742 (cc c660 (cc c720 (cc c87 cn))))))))))))) (by decide)
  have c752 : certSat p [246,116,122,126,256,94,36,140,60,58] :=
    rup _ (cc c751 (cc c17 (cc c182 (cc c191 (cc c20 (cc c195 (cc c589 (cc c660 (cc c87 (cc c720 (cc c52 (cc c422 (cc c276 (cc c48 cn)))))))))))))) (by decide)
  have c753 : certSat p [247,256,162,60,258,140,170,244,110,154,20] :=
    rup _ (cc c173 (cc c629 (cc c750 (cc c182 (cc c641 (cc c99 (cc c126 (cc c748 cn)))))))) (by decide)
  have c754 : certSat p [231,60,216,206,36,190,258,140,256,170,244,110,154,20,162] :=
    rup _ (cc c346 (cc c99 (cc c126 (cc c191 (cc c750 (cc c118 (cc c17 (cc c184 (cc c187 (cc c40 (cc c247 (cc c747 (cc c251 (cc c277 (cc c737 (cc c48 (cc c124 (cc c749 (cc c257 (cc c743 (cc c63 (cc c232 (cc c304 (cc c90 (cc c95 (cc c329 (cc c333 (cc c82 cn)))))))))))))))))))))))))))) (by decide)
  have c755 : certSat p [149,195] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c157 (cc c302 (cc c117 (cc c155 (cc c176 (cc c734 (cc c15 (cc c205 (cc c177 (cc c24 (cc c94 (cc c202 cn))))))))))))))) (by decide)
  have c756 : certSat p [103,154,20,162] :=
    rup _ (cc c38 (cc c251 (cc c747 cn))) (by decide)
  have c757 : certSat p [150,230,258,116,206,256,36,140,60,170,244,110,162,154,20] :=
    rup _ (cc c750 (cc c64 (cc c747 (cc c753 (cc c756 (cc c306 (cc c247 (cc c250 (cc c737 (cc c69 (cc c40 (cc c48 (cc c184 (cc c254 (cc c274 (cc c726 (cc c752 (cc c232 (cc c90 (cc c591 (cc c329 cn))))))))))))))))))))) (by decide)
  have c758 : certSat p [60,36,258,170,81] :=
    rup _ (cc c346 (cc c714 (cc c144 (cc c219 (cc c222 (cc c225 (cc c736 (cc c746 (cc c118 (cc c233 (cc c236 (cc c239 (cc c338 (cc c755 (cc c73 (cc c116 (cc c63 (cc c322 (cc c325 (cc c310 (cc c345 (cc c257 (cc c750 (cc c756 (cc c753 (cc c754 (cc c737 (cc c757 (cc c277 (cc c752 (cc c166 (cc c12 (cc c174 (cc c108 (cc c142 (cc c719 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c759 : certSat p [36,170,258,81] :=
    rup _ (cc c346 (cc c714 (cc c144 (cc c222 (cc c225 (cc c736 (cc c758 (cc c118 (cc c233 (cc c236 (cc c239 (cc c21 (cc c22 (cc c181 (cc c199 (cc c73 (cc c322 (cc c325 (cc c104 (cc c629 (cc c341 (cc c643 (cc c669 (cc c114 (cc c307 (cc c58 (cc c287 (cc c290 (cc c300 (cc c756 (cc c589 (cc c108 (cc c59 (cc c175 (cc c227 (cc c12 (cc c165 (cc c29 (cc c232 (cc c90 (cc c329 (cc c82 (cc c333 (cc c95 (cc c304 (cc c328 (cc c63 (cc c473 (cc c723 (cc c571 (cc c591 (cc c338 (cc c423 (cc c277 (cc c116 (cc c367 (cc c345 (cc c718 cn)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c760 : certSat p [128,16,122,230,116,198,126] :=
    rup _ (cc c422 (cc c52 (cc c48 (cc c276 cn)))) (by decide)
  have c761 : certSat p [97,220,186,170] :=
    rup _ (cc c236 (cc c239 (cc c73 (cc c95 (cc c322 (cc c333 (cc c82 cn))))))) (by decide)
  have c762 : certSat p [16,230,246,258,186,116,140,110,198,170,20,122,126] :=
    rup _ (cc c346 (cc c714 (cc c423 (cc c760 (cc c118 (cc c720 (cc c273 (cc c345 (cc c44 (cc c116 (cc c178 (cc c243 (cc c338 (cc c723 (cc c63 (cc c304 (cc c761 (cc c32 (cc c235 (cc c643 (cc c658 (cc c722 (cc c201 (cc c184 (cc c638 (cc c20 (cc c566 (cc c288 (cc c291 (cc c98 (cc c108 (cc c458 (cc c141 cn))))))))))))))))))))))))))))))))) (by decide)
  have c763 : certSat p [257,14,229,116,126] :=
    rup _ (cc c113 (cc c273 (cc c285 (cc c44 (cc c52 (cc c178 (cc c520 (cc c458 (cc c130 cn))))))))) (by decide)
  have c764 : certSat p [245,100,170,162] :=
    rup _ (cc c319 (cc c325 (cc c69 (cc c73 (cc c234 (cc c236 (cc c32 cn))))))) (by decide)
  have c765 : certSat p [244,64,242,170,156] :=
    rup _ (cc c104 (cc c726 (cc c199 (cc c20 cn)))) (by decide)
  have c766 : certSat p [230,156,170,162,116,126,258,246,186,140,110,198,20,122] :=
    rup _ (cc c346 (cc c714 (cc c762 (cc c118 (cc c6 (cc c139 (cc c589 (cc c98 (cc c58 (cc c195 (cc c763 (cc c669 (cc c765 (cc c764 (cc c244 (cc c116 (cc c338 (cc c344 (cc c723 (cc c112 (cc c63 (cc c271 (cc c258 (cc c44 cn)))))))))))))))))))))))) (by decide)
  have c767 : certSat p [245,156,110,56,122,8,116,126,170,162] :=
    rup _ (cc c346 (cc c714 (cc c107 (cc c319 (cc c764 (cc c118 (cc c34 (cc c244 (cc c116 (cc c338 (cc c344 (cc c723 (cc c63 (cc c258 (cc c44 (cc c271 (cc c112 (cc c285 (cc c52 (cc c520 (cc c130 (cc c0 (cc c122 (cc c48 (cc c189 (cc c17 (cc c181 (cc c184 (cc c546 (cc c40 (cc c256 cn))))))))))))))))))))))))))))))) (by decide)
  have c768 : certSat p [149,244,170,258,20,186] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c157 (cc c302 (cc c304 (cc c755 (cc c117 (cc c155 (cc c176 (cc c761 (cc c15 (cc c658 (cc c177 (cc c235 (cc c94 (cc c32 (cc c202 (cc c243 (cc c24 (cc c116 (cc c205 (cc c339 (cc c735 (cc c85 cn)))))))))))))))))))))))))) (by decide)
  have c769 : certSat p [205,116,170,122,258,126,20,110,162,246,140,198] :=
    rup _ (cc c346 (cc c714 (cc c314 (cc c329 (cc c118 (cc c766 (cc c126 (cc c191 (cc c287 (cc c767 (cc c768 (cc c63 (cc c723 (cc c338 (cc c116 (cc c345 (cc c749 (cc c48 (cc c187 (cc c17 (cc c183 (cc c669 (cc c765 cn))))))))))))))))))))))) (by decide)
  have c770 : certSat p [231,54,243,258] :=
    rup _ (cc c191 (cc c287 (cc c17 (cc c669 (cc c183 cn))))) (by decide)
  have c771 : certSat p [231,243,256,116,126,122,258] :=
    rup _ (cc c126 (cc c770 (cc c749 (cc c187 (cc c48 cn))))) (by decide)
  have c772 : certSat p [243,256,116,198,122,126,246,258] :=
    rup _ (cc c341 (cc c771 (cc c114 (cc c294 (cc c589 (cc c720 (cc c760 cn))))))) (by decide)
  have c773 : certSat p [16,230,198,116,256,122,126] :=
    rup _ (cc c720 (cc c760 cn)) (by decide)
  have c774 : certSat p [230,58,60,246,198,116,256,122,126] :=
    rup _ (cc c773 (cc c139 (cc c589 (cc c98 (cc c195 (cc c190 (cc c20 (cc c17 (cc c182 cn))))))))) (by decide)
  have c775 : certSat p [269,116,122,126,246,198,110,170,258,162] :=
    rup _ (cc c244 (cc c345 (cc c764 (cc c772 (cc c104 (cc c199 (cc c750 (cc c774 (cc c126 (cc c191 (cc c749 (cc c17 (cc c48 (cc c187 cn)))))))))))))) (by decide)
  have c776 : certSat p [116,162,170,122,126,258,246,140,110,198,20,90,206] :=
    rup _ (cc c346 (cc c714 (cc c775 (cc c769 (cc c118 (cc c116 (cc c90 (cc c338 (cc c344 (cc c232 (cc c316 (cc c723 (cc c29 (cc c63 (cc c207 (cc c258 (cc c304 (cc c44 (cc c548 (cc c271 (cc c388 (cc c112 (cc c761 (cc c768 (cc c285 (cc c106 (cc c107 (cc c319 (cc c52 (cc c402 (cc c546 (cc c520 (cc c193 (cc c196 (cc c130 (cc c766 (cc c457 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c777 : certSat p [245,60,160,170] :=
    rup _ (cc c106 (cc c201 (cc c402 (cc c20 cn)))) (by decide)
  have c778 : certSat p [187,182,37,206] :=
    rup _ (cc c215 (cc c329 (cc c661 (cc c90 (cc c232 cn))))) (by decide)
  have c779 : certSat p [55,245,110,170] :=
    rup _ (cc c181 (cc c184 (cc c777 (cc c40 (cc c256 cn))))) (by decide)
  have c780 : certSat p [63,50,122,16,54,246] :=
    rup _ (cc c182 (cc c638 (cc c17 (cc c126 (cc c138 (cc c189 (cc c3 (cc c48 (cc c131 (cc c122 (cc c16 (cc c0 (cc c121 cn))))))))))))) (by decide)
  have c781 : certSat p [117,122,37,258,110,170,20,206] :=
    rup _ (cc c346 (cc c179 (cc c257 (cc c263 (cc c266 (cc c170 (cc c173 (cc c118 (cc c778 (cc c86 (cc c63 (cc c136 (cc c768 (cc c107 (cc c201 (cc c779 (cc c780 (cc c20 (cc c193 (cc c566 (cc c288 (cc c291 (cc c599 (cc c131 (cc c137 (cc c16 (cc c98 (cc c121 (cc c457 cn))))))))))))))))))))))))))))) (by decide)
  have c782 : certSat p [54,56,170,122,258,81] :=
    rup _ (cc c346 (cc c714 (cc c17 (cc c144 (cc c219 (cc c222 (cc c225 (cc c759 (cc c118 (cc c186 (cc c189 (cc c164 (cc c170 (cc c173 (cc c781 (cc c40 (cc c48 (cc c274 (cc c776 (cc c149 (cc c233 (cc c305 (cc c349 (cc c685 (cc c252 (cc c271 (cc c64 (cc c44 (cc c310 (cc c258 (cc c116 (cc c63 (cc c338 (cc c723 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c783 : certSat p [269,106,20,37,258,116,56,108,134,8,125] :=
    rup _ (cc c310 (cc c345 (cc c749 (cc c277 (cc c707 (cc c747 (cc c233 cn))))))) (by decide)
  have c784 : certSat p [231,122,258,170,81] :=
    rup _ (cc c346 (cc c714 (cc c126 (cc c191 (cc c287 (cc c144 (cc c219 (cc c225 (cc c759 (cc c118 (cc c782 (cc c781 (cc c184 (cc c187 (cc c779 (cc c40 (cc c48 (cc c247 (cc c783 (cc c116 (cc c338 (cc c723 (cc c63 (cc c304 (cc c768 (cc c548 (cc c778 (cc c388 (cc c213 cn))))))))))))))))))))))))))))) (by decide)
  have c785 : certSat p [149,244,206,116,170,258,20,37] :=
    rup _ (cc c304 (cc c768 (cc c548 (cc c778 (cc c388 (cc c213 cn)))))) (by decide)
  have c786 : certSat p [55,230,20,122,206,170,258,37,110] :=
    rup _ (cc c346 (cc c714 (cc c184 (cc c190 (cc c170 (cc c779 (cc c781 (cc c118 (cc c40 (cc c98 (cc c785 (cc c247 (cc c139 (cc c63 (cc c723 (cc c338 (cc c116 (cc c310 (cc c345 (cc c773 (cc c277 (cc c283 (cc c747 (cc c659 (cc c233 cn))))))))))))))))))))))))) (by decide)
  have c787 : certSat p [127,154,20,230,116,122] :=
    rup _ (cc c274 (cc c277 (cc c283 (cc c48 (cc c659 (cc c250 (cc c233 (cc c747 cn)))))))) (by decide)
  have c788 : certSat p [244,122,258,170,140,110,20,206,230,37] :=
    rup _ (cc c346 (cc c714 (cc c170 (cc c173 (cc c781 (cc c118 (cc c785 (cc c63 (cc c723 (cc c338 (cc c116 (cc c310 (cc c345 (cc c787 (cc c772 (cc c775 (cc c104 (cc c317 cn)))))))))))))))))) (by decide)
  have c789 : certSat p [163,116,54,81,14,232,230,242,258] :=
    rup _ (cc c346 (cc c714 (cc c149 (cc c233 (cc c305 (cc c565 (cc c118 (cc c655 (cc c148 (cc c44 (cc c258 (cc c63 (cc c723 (cc c338 (cc c116 (cc c310 (cc c64 (cc c278 (cc c430 (cc c433 cn)))))))))))))))))))) (by decide)
  have c790 : certSat p [122,170,258,81] :=
    rup _ (cc c144 (cc c219 (cc c222 (cc c225 (cc c759 (cc c784 (cc c170 (cc c173 (cc c781 (cc c786 (cc c788 (cc c782 (cc c107 (cc c201 (cc c325 (cc c182 (cc c73 (cc c20 (cc c236 (cc c311 (cc c320 (cc c566 (cc c288 (cc c291 (cc c108 (cc c141 (cc c789 (cc c766 (cc c277 (cc c283 (cc c648 cn))))))))))))))))))))))))))))))) (by decide)
  have c791 : certSat p [96,150,258,56,116,37,252] :=
    rup _ (cc c659 (cc c685 (cc c287 (cc c707 cn)))) (by decide)
  have c792 : certSat p [127,162,258,170,110,123,20,116,206,37] :=
    rup _ (cc c346 (cc c714 (cc c277 (cc c283 (cc c123 (cc c188 (cc c170 (cc c173 (cc c118 (cc c791 (cc c34 (cc c764 (cc c785 (cc c63 (cc c723 (cc c338 (cc c116 (cc c310 (cc c64 (cc c747 (cc c756 (cc c247 (cc c737 (cc c40 (cc c181 (cc c670 (cc c58 (cc c287 (cc c569 (cc c589 cn)))))))))))))))))))))))))))))) (by decide)
  have c793 : certSat p [243,54,116,123,37,258] :=
    rup _ (cc c341 (cc c170 (cc c173 (cc c770 (cc c114 (cc c367 (cc c294 (cc c423 (cc c589 cn))))))))) (by decide)
  have c794 : certSat p [162,116,123,258,170,37,110,20,206] :=
    rup _ (cc c188 (cc c249 (cc c275 (cc c792 (cc c52 (cc c279 (cc c756 (cc c36 (cc c247 (cc c40 (cc c184 (cc c254 (cc c17 (cc c793 (cc c183 (cc c765 (cc c319 (cc c342 (cc c764 (cc c114 (cc c34 (cc c293 (cc c729 cn))))))))))))))))))))))) (by decide)
  have c795 : certSat p [163,170,81,258] :=
    rup _ (cc c71 (cc c149 (cc c233 (cc c144 (cc c219 (cc c790 (cc c658 (cc c49 (cc c51 (cc c779 (cc c429 cn))))))))))) (by decide)
  have c796 : certSat p [170,258,81] :=
    rup _ (cc c346 (cc c144 (cc c219 (cc c225 (cc c759 (cc c790 (cc c795 (cc c118 (cc c170 (cc c49 (cc c51 (cc c188 (cc c249 (cc c275 (cc c794 (cc c179 (cc c257 (cc c263 (cc c266 (cc c269 (cc c63 (cc c778 (cc c86 (cc c768 (cc c136 (cc c319 (cc c342 (cc c779 (cc c69 (cc c114 (cc c17 (cc c349 (cc c293 (cc c192 (cc c9 (cc c503 (cc c277 (cc c52 (cc c282 (cc c101 (cc c558 (cc c121 (cc c16 (cc c131 (cc c3 (cc c599 (cc c138 (cc c291 (cc c98 (cc c55 (cc c286 cn))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c797 : certSat p [37,200,230,258,242,64,54] :=
    rup _ (cc c170 (cc c173 (cc c86 (cc c136 (cc c638 (cc c20 (cc c566 (cc c288 (cc c291 (cc c98 (cc c599 (cc c137 cn)))))))))))) (by decide)
  have c798 : certSat p [117,230,258,64,54,81,186,90] :=
    rup _ (cc c263 (cc c266 (cc c796 (cc c597 (cc c324 (cc c797 (cc c479 (cc c29 (cc c368 (cc c166 (cc c295 (cc c12 (cc c174 (cc c108 (cc c142 (cc c291 (cc c638 (cc c566 (cc c20 cn))))))))))))))))))) (by decide)
  have c799 : certSat p [147,220,98] :=
    rup _ (cc c714 (cc c303 (cc c723 (cc c95 (cc c338 (cc c239 (cc c116 (cc c32 (cc c244 cn))))))))) (by decide)
  have c800 : certSat p [126,229,186,76,250,81,116,252,257] :=
    rup _ (cc c285 (cc c763 (cc c52 (cc c141 (cc c520 (cc c108 (cc c645 (cc c295 (cc c368 cn))))))))) (by decide)
  have c801 : certSat p [230,250,186,54,90,81,102,232,258,64] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c98 (cc c796 (cc c798 (cc c117 (cc c118 (cc c155 (cc c176 (cc c137 (cc c237 (cc c321 (cc c15 (cc c82 (cc c177 (cc c217 (cc c334 (cc c799 (cc c63 (cc c157 (cc c258 (cc c302 (cc c755 (cc c44 (cc c94 (cc c271 (cc c202 (cc c24 (cc c205 (cc c735 (cc c85 (cc c339 (cc c116 (cc c309 (cc c344 (cc c112 (cc c285 (cc c800 (cc c277 (cc c64 (cc c253 (cc c36 (cc c249 (cc c626 (cc c646 cn))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c802 : certSat p [150,116,112,8,56,102,252,152] :=
    rup _ (cc c666 (cc c64 (cc c36 (cc c253 cn)))) (by decide)
  have c803 : certSat p [116,132,62,231,112,102,152,254,118] :=
    rup _ (cc c126 (cc c191 (cc c44 (cc c271 (cc c112 (cc c802 (cc c285 (cc c277 (cc c52 (cc c275 (cc c520 (cc c457 (cc c130 cn))))))))))))) (by decide)
  have c804 : certSat p [239,126,132,62,231] :=
    rup _ (cc c130 (cc c282 (cc c457 (cc c52 (cc c275 cn))))) (by decide)
  have c805 : certSat p [12,250,81,186,76,90,117] :=
    rup _ (cc c266 (cc c627 (cc c599 (cc c29 (cc c368 (cc c166 (cc c295 (cc c12 (cc c108 (cc c174 cn)))))))))) (by decide)
  have c806 : certSat p [62,112,81,54,258,64] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c219 (cc c225 (cc c796 (cc c20 (cc c117 (cc c118 (cc c155 (cc c176 (cc c40 (cc c237 (cc c312 (cc c321 (cc c324 (cc c193 (cc c196 (cc c15 (cc c245 (cc c566 (cc c66 (cc c177 (cc c288 (cc c291 (cc c316 (cc c90 (cc c230 (cc c329 (cc c82 (cc c801 (cc c217 (cc c334 (cc c126 (cc c799 (cc c63 (cc c157 (cc c258 (cc c302 (cc c755 (cc c94 (cc c202 (cc c24 (cc c205 (cc c735 (cc c85 (cc c339 (cc c116 (cc c309 (cc c344 (cc c803 (cc c179 (cc c269 (cc c805 (cc c131 (cc c16 (cc c121 (cc c0 (cc c457 (cc c128 (cc c249 (cc c101 (cc c36 (cc c804 (cc c253 (cc c277 (cc c64 cn)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c807 : certSat p [127,156,110,63,152] :=
    rup _ (cc c53 (cc c277 (cc c64 (cc c406 (cc c253 cn))))) (by decide)
  have c808 : certSat p [12,117,186,76,90,81,14] :=
    rup _ (cc c805 (cc c3 (cc c142 cn))) (by decide)
  have c809 : certSat p [117,126,63,54,186,90,81,258,64] :=
    rup _ (cc c179 (cc c269 (cc c597 (cc c798 (cc c138 (cc c808 (cc c5 (cc c131 (cc c140 (cc c16 (cc c780 (cc c121 (cc c49 (cc c275 (cc c52 (cc c558 (cc c282 (cc c101 cn)))))))))))))))))) (by decide)
  have c810 : certSat p [245,54,81,258] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c106 (cc c201 (cc c342 (cc c219 (cc c225 (cc c796 (cc c117 (cc c118 (cc c155 (cc c176 (cc c114 (cc c237 (cc c312 (cc c321 (cc c487 (cc c15 (cc c293 (cc c40 (cc c806 (cc c177 (cc c254 (cc c182 (cc c66 (cc c17 (cc c316 (cc c189 (cc c90 (cc c230 (cc c329 (cc c82 (cc c334 (cc c799 (cc c63 (cc c157 (cc c258 (cc c302 (cc c755 (cc c94 (cc c202 (cc c24 (cc c205 (cc c735 (cc c85 (cc c339 (cc c116 (cc c309 (cc c344 (cc c807 (cc c809 (cc c44 (cc c178 (cc c271 (cc c112 (cc c285 (cc c52 (cc c275 (cc c520 (cc c48 (cc c130 (cc c122 (cc c730 (cc c0 (cc c173 (cc c120 (cc c16 (cc c780 (cc c133 cn))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c811 : certSat p [63,16,10,54,122,246] :=
    rup _ (cc c182 (cc c638 (cc c17 (cc c126 (cc c189 (cc c0 (cc c48 (cc c122 cn)))))))) (by decide)
  have c812 : certSat p [62,174,220,206,122,140,244,258,60,188,158] :=
    rup _ (cc c20 (cc c198 (cc c66 (cc c314 (cc c90 (cc c232 (cc c331 (cc c82 (cc c215 (cc c388 (cc c741 (cc c213 (cc c661 cn))))))))))))) (by decide)
  have c813 : certSat p [239,122,54,81,258,126,116] :=
    rup _ (cc c346 (cc c714 (cc c130 (cc c270 (cc c282 (cc c219 (cc c222 (cc c225 (cc c790 (cc c810 (cc c118 (cc c44 (cc c52 (cc c312 (cc c321 (cc c324 (cc c178 (cc c259 (cc c271 (cc c284 (cc c104 (cc c112 (cc c199 (cc c345 (cc c116 (cc c338 (cc c723 (cc c63 (cc c304 (cc c812 (cc c182 (cc c194 (cc c17 (cc c186 (cc c189 (cc c40 (cc c48 (cc c254 (cc c122 (cc c66 (cc c0 (cc c316 (cc c120 (cc c126 (cc c90 (cc c16 (cc c329 (cc c133 (cc c730 (cc c638 (cc c173 cn))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c814 : certSat p [149,238,116,126] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c157 (cc c258 (cc c302 (cc c755 (cc c117 (cc c155 (cc c176 (cc c44 (cc c15 (cc c271 (cc c177 (cc c520 (cc c94 (cc c52 (cc c202 (cc c285 (cc c24 (cc c112 (cc c205 (cc c344 (cc c735 (cc c116 (cc c85 (cc c339 cn)))))))))))))))))))))))))))) (by decide)
  have c815 : certSat p [122,116,126,258,54,81] :=
    rup _ (cc c346 (cc c714 (cc c219 (cc c222 (cc c225 (cc c790 (cc c810 (cc c813 (cc c118 (cc c237 (cc c312 (cc c321 (cc c324 (cc c814 (cc c104 (cc c63 (cc c199 (cc c723 (cc c799 (cc c338 (cc c334 (cc c116 (cc c82 (cc c345 (cc c329 (cc c90 (cc c232 (cc c316 (cc c66 (cc c254 (cc c40 (cc c186 (cc c17 (cc c182 (cc c191 (cc c629 (cc c752 (cc c774 (cc c170 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c816 : certSat p [116,126,54,258,81] :=
    rup _ (cc c346 (cc c219 (cc c225 (cc c796 (cc c815 (cc c118 (cc c237 (cc c312 (cc c321 (cc c188 (cc c275 (cc c17 (cc c52 (cc c186 (cc c282 (cc c40 (cc c814 (cc c254 (cc c63 (cc c66 (cc c799 (cc c316 (cc c334 (cc c90 (cc c82 (cc c329 cn)))))))))))))))))))))))))) (by decide)
  have c817 : certSat p [59,126,258,81] :=
    rup _ (cc c19 (cc c183 (cc c186 (cc c219 (cc c225 (cc c796 (cc c816 (cc c806 (cc c40 (cc c312 (cc c254 (cc c66 (cc c316 (cc c90 (cc c230 (cc c329 (cc c809 cn))))))))))))))))) (by decide)
  have c818 : certSat p [126,54,258,81] :=
    rup _ (cc c346 (cc c222 (cc c225 (cc c796 (cc c810 (cc c816 (cc c817 (cc c118 (cc c312 (cc c321 (cc c324 (cc c257 (cc c263 (cc c266 (cc c17 (cc c104 (cc c63 (cc c182 (cc c188 (cc c191 (cc c199 (cc c304 (cc c629 (cc c20 (cc c812 (cc c195 (cc c198 (cc c209 (cc c589 (cc c66 (cc c314 (cc c90 (cc c232 (cc c660 (cc c661 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c819 : certSat p [62,200,140,182,206,220,244,258,60,188,158,54] :=
    rup _ (cc c629 (cc c20 (cc c183 (cc c195 (cc c198 (cc c17 (cc c66 (cc c188 (cc c191 (cc c314 (cc c812 (cc c589 (cc c90 (cc c209 (cc c232 (cc c660 (cc c661 cn))))))))))))))))) (by decide)
  have c820 : certSat p [117,54,110,127,140,206,244,258,60,188,158] :=
    rup _ (cc c346 (cc c714 (cc c257 (cc c263 (cc c266 (cc c272 (cc c283 (cc c118 (cc c112 (cc c63 (cc c345 (cc c304 (cc c116 (cc c819 (cc c309 (cc c182 (cc c807 (cc c17 (cc c254 (cc c186 (cc c40 cn))))))))))))))))))))) (by decide)
  have c821 : certSat p [113,244,140,206,258,60,188,158,116,150,20,162,54,128] :=
    rup _ (cc c346 (cc c714 (cc c186 (cc c247 (cc c654 (cc c118 (cc c17 (cc c747 (cc c51 (cc c182 (cc c310 (cc c116 (cc c338 (cc c723 (cc c63 (cc c304 (cc c548 (cc c812 cn)))))))))))))))))) (by decide)
  have c822 : certSat p [54,258,81] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c144 (cc c219 (cc c222 (cc c225 (cc c796 (cc c810 (cc c818 (cc c117 (cc c118 (cc c155 (cc c176 (cc c237 (cc c312 (cc c321 (cc c324 (cc c53 (cc c277 (cc c15 (cc c104 (cc c177 (cc c199 (cc c317 (cc c820 (cc c821 (cc c40 (cc c254 (cc c66 (cc c198 (cc c316 (cc c20 (cc c90 (cc c807 (cc c329 (cc c309 (cc c82 (cc c116 (cc c334 (cc c339 (cc c799 (cc c63 (cc c157 (cc c302 (cc c755 (cc c94 (cc c85 (cc c202 (cc c735 (cc c24 (cc c205 cn))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c823 : certSat p [116,220,58,258,140,94,187,60] :=
    rup _ (cc c548 (cc c215 (cc c388 (cc c213 (cc c665 (cc c661 (cc c398 (cc c136 (cc c739 (cc c140 (cc c641 (cc c3 (cc c138 cn))))))))))))) (by decide)
  have c824 : certSat p [220,106,120,60,94,258,140,58,228,187,98] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c215 (cc c823 (cc c799 (cc c117 (cc c118 (cc c155 (cc c176 (cc c263 (cc c63 (cc c15 (cc c661 (cc c157 (cc c302 (cc c755 (cc c177 (cc c743 (cc c745 (cc c94 (cc c124 (cc c280 (cc c202 (cc c48 (cc c24 (cc c249 (cc c275 (cc c205 (cc c36 (cc c52 (cc c735 (cc c251 (cc c279 (cc c85 (cc c64 (cc c339 (cc c309 (cc c116 cn)))))))))))))))))))))))))))))))))))))))) (by decide)
  have c825 : certSat p [258,81] :=
    rup _ (cc c346 (cc c714 (cc c144 (cc c219 (cc c222 (cc c225 (cc c796 (cc c822 (cc c118 (cc c237 (cc c312 (cc c321 (cc c19 (cc c181 (cc c184 (cc c187 (cc c190 (cc c40 (cc c247 (cc c256 (cc c66 (cc c314 (cc c90 (cc c232 (cc c331 (cc c82 (cc c824 (cc c96 (cc c241 (cc c304 (cc c328 (cc c32 (cc c63 (cc c473 (cc c233 (cc c723 (cc c338 (cc c116 (cc c310 (cc c345 (cc c747 (cc c756 (cc c277 (cc c36 (cc c249 (cc c48 (cc c124 (cc c276 (cc c749 (cc c52 (cc c120 (cc c126 (cc c742 (cc c641 (cc c720 (cc c751 (cc c170 cn))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c826 : certSat p [55,116,256,106,20,154,100,132,240,143,90,232,64] :=
    rup _ (cc c187 (cc c483 (cc c452 (cc c237 (cc c126 (cc c32 (cc c233 (cc c747 (cc c756 (cc c277 (cc c36 (cc c749 (cc c249 (cc c48 cn)))))))))))))) (by decide)
  have c827 : certSat p [171,190,110,206,240,54] :=
    rup _ (cc c312 (cc c321 (cc c487 (cc c82 (cc c40 (cc c329 (cc c254 (cc c90 (cc c66 (cc c316 cn)))))))))) (by decide)
  have c828 : certSat p [162,100,240,170,166] :=
    rup _ (cc c764 (cc c69 (cc c104 (cc c318 cn)))) (by decide)
  have c829 : certSat p [221,246,81,90] :=
    rup _ (cc c346 (cc c714 (cc c96 (cc c241 (cc c304 (cc c328 (cc c334 (cc c144 (cc c219 (cc c222 (cc c225 (cc c825 (cc c118 (cc c473 (cc c152 (cc c292 (cc c298 (cc c340 (cc c63 (cc c7 (cc c59 (cc c723 (cc c148 (cc c151 (cc c297 (cc c338 (cc c108 (cc c116 (cc c290 (cc c310 (cc c345 (cc c55 (cc c195 (cc c288 (cc c826 (cc c827 (cc c828 (cc c305 (cc c64 (cc c431 (cc c278 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c830 : certSat p [269,54,81,116,246,170] :=
    rup _ (cc c244 (cc c310 (cc c144 (cc c822 (cc c152 (cc c292 (cc c298 (cc c340 (cc c7 (cc c151 (cc c828 (cc c305 (cc c64 (cc c431 (cc c278 cn))))))))))))))) (by decide)
  have c831 : certSat p [170,116,14,81,246,90] :=
    rup _ (cc c346 (cc c714 (cc c144 (cc c219 (cc c222 (cc c796 (cc c829 (cc c118 (cc c152 (cc c292 (cc c298 (cc c340 (cc c548 (cc c7 (cc c59 (cc c148 (cc c151 (cc c229 (cc c297 (cc c29 (cc c108 (cc c207 (cc c290 (cc c388 (cc c55 (cc c761 (cc c288 (cc c483 (cc c830 (cc c116 (cc c243 (cc c344 (cc c32 (cc c799 (cc c238 (cc c63 (cc c73 (cc c258 (cc c311 (cc c44 (cc c271 (cc c112 (cc c497 (cc c251 (cc c277 (cc c305 (cc c36 (cc c763 (cc c69 (cc c249 (cc c98 (cc c318 (cc c126 (cc c191 (cc c104 (cc c767 cn)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c832 : certSat p [116,90,81,246,198] :=
    rup _ (cc c346 (cc c219 (cc c222 (cc c225 (cc c825 (cc c829 (cc c118 (cc c152 (cc c292 (cc c298 (cc c548 (cc c59 (cc c229 (cc c297 (cc c29 (cc c108 (cc c207 (cc c477 (cc c290 (cc c388 (cc c831 (cc c55 (cc c237 (cc c312 (cc c321 (cc c288 (cc c799 (cc c82 (cc c63 (cc c331 (cc c258 (cc c90 (cc c314 (cc c66 (cc c256 (cc c40 (cc c184 (cc c490 (cc c429 (cc c122 (cc c274 (cc c814 (cc c130 (cc c645 (cc c0 (cc c98 (cc c126 cn))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c833 : certSat p [112,120,81,90,246,198] :=
    rup _ (cc c219 (cc c825 (cc c832 (cc c40 (cc c152 (cc c292 (cc c298 (cc c47 (cc c184 (cc c429 (cc c490 cn))))))))))) (by decide)
  have c834 : certSat p [37,81] :=
    rup _ (cc c164 (cc c170 (cc c173 (cc c222 (cc c225 (cc c825 (cc c832 (cc c292 (cc c298 (cc c340 (cc c179 (cc c263 (cc c266 (cc c59 (cc c778 (cc c297 (cc c108 (cc c599 (cc c290 (cc c131 (cc c137 (cc c55 (cc c16 (cc c288 (cc c121 (cc c98 (cc c126 (cc c191 (cc c0 (cc c122 (cc c833 (cc c186 (cc c256 (cc c17 (cc c359 (cc c483 (cc c197 (cc c321 (cc c66 (cc c82 (cc c314 (cc c331 (cc c90 cn))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c835 : certSat p [117,231,120,36,106,132] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c257 (cc c269 (cc c454 (cc c117 (cc c118 (cc c155 (cc c176 (cc c124 (cc c130 (cc c63 (cc c15 (cc c48 (cc c101 (cc c157 (cc c302 (cc c755 (cc c177 (cc c249 (cc c275 (cc c280 (cc c94 (cc c36 (cc c52 (cc c202 (cc c251 (cc c279 (cc c24 (cc c64 (cc c205 (cc c309 (cc c735 (cc c116 (cc c85 (cc c339 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c836 : certSat p [246,160,140,106,20,166,138,132,206,36,240,55] :=
    rup _ (cc c346 (cc c714 (cc c59 (cc c181 (cc c184 (cc c187 (cc c118 (cc c229 (cc c297 (cc c739 (cc c108 (cc c290 (cc c55 (cc c195 (cc c20 (cc c452 (cc c197 (cc c402 (cc c835 (cc c66 (cc c321 (cc c397 (cc c314 (cc c233 (cc c90 (cc c69 (cc c331 (cc c306 (cc c82 (cc c740 (cc c304 (cc c63 (cc c723 (cc c338 (cc c116 (cc c310 (cc c345 (cc c64 (cc c756 (cc c277 (cc c36 (cc c751 (cc c249 cn))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c837 : certSat p [231,160,20,36,166,206,138,106,240,12,132,55] :=
    rup _ (cc c346 (cc c714 (cc c100 (cc c126 (cc c138 (cc c184 (cc c187 (cc c118 (cc c359 (cc c3 (cc c835 (cc c197 (cc c402 (cc c136 (cc c66 (cc c321 (cc c397 (cc c314 (cc c233 (cc c90 (cc c69 (cc c331 (cc c306 (cc c82 (cc c740 (cc c304 (cc c63 (cc c723 (cc c338 (cc c116 (cc c310 (cc c345 (cc c64 (cc c756 (cc c277 (cc c36 (cc c749 (cc c249 (cc c48 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c838 : certSat p [195,243,132,138,36,18,150,12,96] :=
    rup _ (cc c346 (cc c714 (cc c338 (cc c755 (cc c118 (cc c116 (cc c63 (cc c310 (cc c257 (cc c64 (cc c378 (cc c278 cn)))))))))))) (by decide)
  have c839 : certSat p [55,206,138,132,36,18,240,20,140,110] :=
    rup _ (cc c346 (cc c184 (cc c7 (cc c118 (cc c40 (cc c148 (cc c151 (cc c256 (cc c836 (cc c109 (cc c140 (cc c837 (cc c452 (cc c23 (cc c201 (cc c438 (cc c104 (cc c318 (cc c69 (cc c233 (cc c305 (cc c655 (cc c838 (cc c723 (cc c63 (cc c258 (cc c304 (cc c44 (cc c470 (cc c439 (cc c230 (cc c466 (cc c90 cn))))))))))))))))))))))))))))))))) (by decide)
  have c840 : certSat p [97,170,240,166] :=
    rup _ (cc c34 (cc c233 (cc c828 cn))) (by decide)
  have c841 : certSat p [117,186,81] :=
    rup _ (cc c263 (cc c597 (cc c825 (cc c834 (cc c298 (cc c479 (cc c368 cn))))))) (by decide)
  have c842 : certSat p [185,186,81] :=
    rup _ (cc c81 (cc c214 (cc c825 (cc c834 (cc c298 (cc c479 (cc c368 cn))))))) (by decide)
  have c843 : certSat p [194,170,81] :=
    rup _ (cc c346 (cc c723 (cc c144 (cc c219 (cc c796 (cc c834 (cc c118 (cc c152 (cc c292 (cc c340 (cc c63 (cc c7 (cc c258 (cc c304 (cc c148 (cc c151 (cc c840 (cc c439 (cc c841 (cc c842 (cc c44 (cc c271 (cc c497 (cc c251 (cc c277 (cc c305 (cc c36 (cc c814 (cc c69 (cc c828 (cc c249 (cc c130 (cc c318 (cc c238 (cc c537 (cc c104 (cc c73 (cc c126 (cc c191 (cc c311 (cc c767 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c844 : certSat p [170,81] :=
    rup _ (cc c346 (cc c714 (cc c144 (cc c219 (cc c222 (cc c225 (cc c796 (cc c834 (cc c843 (cc c118 (cc c152 (cc c292 (cc c298 (cc c340 (cc c338 (cc c755 (cc c7 (cc c839 (cc c116 (cc c63 (cc c151 (cc c244 (cc c310 (cc c257 (cc c840 (cc c828 (cc c830 (cc c305 (cc c64 (cc c399 (cc c278 cn))))))))))))))))))))))))))))))) (by decide)
  have c845 : certSat p [150,232,252,116,112,8,105,250,93,130,106,186] :=
    rup _ (cc c249 (cc c666 (cc c646 (cc c191 (cc c98 cn))))) (by decide)
  have c846 : certSat p [81] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c714 (cc c144 (cc c219 (cc c222 (cc c225 (cc c825 (cc c834 (cc c844 (cc c117 (cc c118 (cc c155 (cc c176 (cc c152 (cc c292 (cc c298 (cc c340 (cc c237 (cc c15 (cc c7 (cc c59 (cc c839 (cc c177 (cc c148 (cc c297 (cc c487 (cc c827 (cc c40 (cc c84 (cc c217 (cc c334 (cc c245 (cc c841 (cc c842 (cc c368 (cc c799 (cc c36 (cc c30 (cc c63 (cc c249 (cc c157 (cc c258 (cc c302 (cc c755 (cc c44 (cc c94 (cc c178 (cc c265 (cc c268 (cc c271 (cc c202 (cc c477 (cc c832 (cc c24 (cc c140 (cc c205 (cc c3 (cc c358 (cc c735 (cc c133 (cc c85 (cc c16 (cc c339 (cc c120 (cc c116 (cc c344 (cc c112 (cc c285 (cc c845 (cc c277 (cc c763 (cc c814 (cc c98 (cc c130 (cc c191 (cc c287 (cc c17 (cc c730 cn)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c847 : certSat p [231,112,102,122,10] :=
    rup _ (cc c126 (cc c191 (cc c0 (cc c122 (cc c48 (cc c189 (cc c250 (cc c17 (cc c36 (cc c184 (cc c246 (cc c40 cn)))))))))))) (by decide)
  have c848 : certSat p [233,54,258,242,246,64] :=
    rup _ (cc c100 (cc c139 (cc c288 (cc c638 (cc c566 (cc c20 cn)))))) (by decide)
  have c849 : certSat p [258,246,116,186,138,208,23,16,180,136] :=
    rup _ (cc c846 (cc c145 (cc c608 (cc c698 (cc c26 (cc c296 (cc c89 (cc c224 (cc c59 (cc c90 (cc c425 (cc c231 (cc c164 (cc c351 (cc c398 (cc c78 cn)))))))))))))))) (by decide)
  have c850 : certSat p [259,160,171,230,55] :=
    rup _ (cc c292 (cc c340 (cc c452 (cc c438 (cc c23 cn))))) (by decide)
  have c851 : certSat p [55,230,186,171,116,102,122] :=
    rup _ (cc c346 (cc c846 (cc c184 (cc c187 (cc c190 (cc c237 (cc c321 (cc c118 (cc c48 (cc c98 (cc c82 (cc c250 (cc c139 (cc c288 (cc c331 (cc c334 (cc c36 (cc c799 (cc c147 (cc c246 (cc c63 (cc c40 (cc c258 (cc c220 (cc c256 (cc c44 (cc c26 (cc c850 (cc c262 (cc c143 (cc c221 (cc c7 (cc c608 (cc c849 (cc c109 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c852 : certSat p [65,248,158,258,102,54] :=
    rup _ (cc c846 (cc c183 (cc c195 (cc c198 (cc c17 (cc c608 (cc c66 (cc c185 (cc c254 (cc c40 (cc c220 (cc c247 (cc c26 (cc c36 (cc c143 (cc c147 (cc c7 cn))))))))))))))))) (by decide)
  have c853 : certSat p [134,22,258,138,250,132] :=
    rup _ (cc c846 (cc c678 (cc c55 (cc c59 (cc c294 (cc c223 (cc c114 (cc c26 (cc c153 (cc c143 (cc c7 cn))))))))))) (by decide)
  have c854 : certSat p [135,64,258,242] :=
    rup _ (cc c58 (cc c194 (cc c566 (cc c20 cn)))) (by decide)
  have c855 : certSat p [247,258,230,171,54,102] :=
    rup _ (cc c846 (cc c109 (cc c110 (cc c289 (cc c295 (cc c312 (cc c324 (cc c852 (cc c854 (cc c678 (cc c853 (cc c145 (cc c148 (cc c26 (cc c36 (cc c218 (cc c246 (cc c40 (cc c186 (cc c487 (cc c641 (cc c199 cn)))))))))))))))))))))) (by decide)
  have c856 : certSat p [23,246,180,116,186,208,258] :=
    rup _ (cc c846 (cc c145 (cc c154 (cc c26 (cc c114 (cc c221 (cc c224 (cc c299 (cc c90 (cc c59 (cc c231 (cc c229 (cc c425 (cc c164 (cc c351 (cc c739 (cc c78 (cc c398 cn)))))))))))))))))) (by decide)
  have c857 : certSat p [79,140,258,22] :=
    rup _ (cc c143 (cc c221 (cc c7 (cc c59 (cc c153 (cc c300 (cc c114 cn))))))) (by decide)
  have c858 : certSat p [65,112,158,54,174,140,122,220,258,188] :=
    rup _ (cc c846 (cc c22 (cc c183 (cc c198 (cc c17 (cc c66 (cc c505 (cc c314 cn)))))))) (by decide)
  have c859 : certSat p [64,246,10,48,230,54,242,258] :=
    rup _ (cc c848 (cc c854 (cc c98 (cc c286 (cc c458 (cc c55 (cc c141 (cc c291 (cc c108 cn))))))))) (by decide)
  have c860 : certSat p [258,230,102,10,122,116,186,171] :=
    rup _ (cc c346 (cc c846 (cc c237 (cc c312 (cc c321 (cc c324 (cc c851 (cc c118 (cc c82 (cc c855 (cc c331 (cc c334 (cc c548 (cc c799 (cc c63 (cc c258 (cc c44 (cc c178 (cc c262 (cc c859 (cc c856 (cc c852 (cc c296 (cc c857 (cc c858 (cc c26 (cc c220 cn))))))))))))))))))))))))))) (by decide)
  have c861 : certSat p [230,171,162,102,10,122,116,186] :=
    rup _ (cc c846 (cc c324 (cc c851 (cc c860 (cc c152 (cc c340 (cc c104 (cc c487 (cc c319 (cc c69 (cc c150 (cc c7 (cc c145 (cc c148 (cc c26 (cc c36 (cc c218 (cc c246 (cc c40 cn))))))))))))))))))) (by decide)
  have c862 : certSat p [246,250,180,186,138,208,116] :=
    rup _ (cc c846 (cc c108 (cc c174 (cc c296 (cc c59 (cc c425 (cc c30 (cc c164 (cc c12 (cc c351 (cc c169 (cc c78 cn)))))))))))) (by decide)
  have c863 : certSat p [247,180,116,186,14,208] :=
    rup _ (cc c846 (cc c140 (cc c173 (cc c295 (cc c3 (cc c374 (cc c136 (cc c78 (cc c398 cn))))))))) (by decide)
  have c864 : certSat p [171,186,116,102,162,126] :=
    rup _ (cc c346 (cc c846 (cc c237 (cc c321 (cc c118 (cc c82 (cc c331 (cc c334 (cc c799 (cc c63 (cc c258 (cc c814 (cc c44 (cc c130 (cc c282 (cc c262 (cc c52 (cc c275 (cc c861 (cc c138 (cc c287 (cc c847 (cc c863 (cc c220 (cc c247 (cc c26 (cc c36 (cc c143 (cc c221 (cc c147 (cc c862 (cc c7 (cc c291 (cc c856 (cc c55 (cc c292 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c865 : certSat p [185,230,132,126,116,257,138,198,170,160,204,96] :=
    rup _ (cc c169 (cc c533 (cc c468 (cc c477 (cc c290 (cc c763 (cc c55 (cc c98 (cc c288 cn))))))))) (by decide)
  have c866 : certSat p [113,132,126,116,138,170,162,240,18,102] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c42 (cc c186 (cc c247 (cc c256 (cc c118 (cc c36 (cc c371 (cc c147 (cc c7 (cc c151 (cc c69 (cc c828 (cc c840 (cc c234 (cc c241 (cc c244 (cc c615 (cc c799 (cc c116 (cc c181 (cc c63 (cc c344 (cc c17 (cc c258 (cc c814 (cc c191 (cc c44 (cc c130 (cc c178 (cc c265 (cc c271 (cc c112 (cc c865 (cc c537 (cc c14 (cc c560 (cc c468 (cc c477 (cc c290 (cc c458 (cc c55 (cc c98 (cc c288 cn)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c867 : certSat p [249,138,186,116,170,240,132,162,18,102,112] :=
    rup _ (cc c846 (cc c109 (cc c111 (cc c290 (cc c296 (cc c55 (cc c59 (cc c195 (cc c288 (cc c223 (cc c26 (cc c218 (cc c40 (cc c185 (cc c246 (cc c255 (cc c36 (cc c148 (cc c7 (cc c150 (cc c69 (cc c235 (cc c319 (cc c104 (cc c200 (cc c20 (cc c359 (cc c196 (cc c17 (cc c66 (cc c484 (cc c313 (cc c316 (cc c164 (cc c73 (cc c862 (cc c236 (cc c80 (cc c262 (cc c32 (cc c44 (cc c240 (cc c261 (cc c350 cn)))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c868 : certSat p [181,124,170,138,18,54,240,162,186,116] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c80 (cc c167 (cc c212 (cc c262 (cc c118 (cc c44 (cc c258 (cc c261 (cc c63 (cc c303 (cc c723 (cc c352 (cc c508 (cc c338 (cc c82 (cc c116 (cc c330 (cc c244 (cc c90 (cc c828 (cc c316 (cc c151 (cc c402 (cc c7 (cc c355 (cc c147 cn))))))))))))))))))))))))))))) (by decide)
  have c869 : certSat p [105,112,170,186,18] :=
    rup _ (cc c846 (cc c246 (cc c453 (cc c40 (cc c226 (cc c218 (cc c26 cn))))))) (by decide)
  have c870 : certSat p [40,233,234,116,248,186,209,138] :=
    rup _ (cc c232 (cc c468 (cc c29 (cc c369 (cc c164 (cc c214 (cc c559 cn))))))) (by decide)
  have c871 : certSat p [209,132,116,248,186,138,124,62,112] :=
    rup _ (cc c846 (cc c226 (cc c316 (cc c26 (cc c218 (cc c40 (cc c375 (cc c185 (cc c17 (cc c187 (cc c359 (cc c48 (cc c100 (cc c127 (cc c275 (cc c558 (cc c870 (cc c14 (cc c169 (cc c500 (cc c537 (cc c44 cn)))))))))))))))))))))) (by decide)
  have c872 : certSat p [36,218,208,138,178,184,186] :=
    rup _ (cc c846 (cc c353 (cc c400 (cc c231 cn)))) (by decide)
  have c873 : certSat p [55,230,186,170,208,132] :=
    rup _ (cc c846 (cc c184 (cc c452 (cc c198 (cc c371 (cc c465 (cc c90 cn))))))) (by decide)
  have c874 : certSat p [267,100,170,186] :=
    rup _ (cc c346 (cc c243 (cc c338 (cc c118 (cc c32 (cc c723 (cc c761 (cc c63 (cc c304 cn))))))))) (by decide)
  have c875 : certSat p [149,196] :=
    rup _ (cc c346 (cc c347 (cc c348 (cc c157 (cc c302 (cc c755 (cc c117 (cc c155 (cc c176 (cc c85 (cc c15 (cc c735 (cc c177 (cc c205 (cc c94 (cc c24 (cc c202 cn))))))))))))))))) (by decide)
  have c876 : certSat p [37,54,256,248,116,18,138,208,132,112] :=
    rup _ (cc c846 (cc c164 (cc c170 (cc c173 (cc c108 (cc c426 (cc c142 (cc c291 (cc c720 (cc c55 (cc c287 cn))))))))))) (by decide)
  have c877 : certSat p [207,248,132,18,170,186,116,256,138,112,124,240,162,62] :=
    rup _ (cc c846 (cc c93 (cc c231 (cc c465 (cc c571 (cc c198 (cc c20 (cc c181 (cc c868 (cc c876 (cc c351 (cc c78 (cc c264 (cc c398 (cc c44 (cc c136 (cc c268 (cc c271 (cc c112 (cc c284 (cc c372 (cc c420 (cc c140 (cc c287 (cc c108 (cc c55 (cc c291 cn))))))))))))))))))))))))))) (by decide)
  have c878 : certSat p [55,208,170,186,132,62] :=
    rup _ (cc c873 (cc c359 (cc c100 cn))) (by decide)
  have c879 : certSat p [259,186,116,162,102,126] :=
    rup _ (cc c714 (cc c846 (cc c152 (cc c292 (cc c298 (cc c340 (cc c864 (cc c866 (cc c867 (cc c869 (cc c36 (cc c148 (cc c250 (cc c7 (cc c150 (cc c69 (cc c235 (cc c319 (cc c874 (cc c104 (cc c116 (cc c200 (cc c345 (cc c871 (cc c877 (cc c878 (cc c90 (cc c868 (cc c876 (cc c230 (cc c552 (cc c374 (cc c78 (cc c264 (cc c44 (cc c268 (cc c271 (cc c112 (cc c284 (cc c372 (cc c426 (cc c140 cn)))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c880 : certSat p [181,138,208,116,186] :=
    rup _ (cc c346 (cc c80 (cc c167 (cc c262 (cc c118 (cc c44 (cc c258 (cc c261 (cc c63 (cc c872 (cc c303 cn))))))))))) (by decide)
  have c881 : certSat p [23,208,170,186,102] :=
    rup _ (cc c846 (cc c9 (cc c148 (cc c453 (cc c36 cn))))) (by decide)
  have c882 : certSat p [157,208,186,170] :=
    rup _ (cc c67 (cc c314 (cc c465 (cc c90 cn)))) (by decide)
  have c883 : certSat p [231,244,156,170,54,258] :=
    rup _ (cc c191 (cc c770 (cc c17 (cc c765 (cc c183 cn))))) (by decide)
  have c884 : certSat p [138,180,258,162,186,126,116,54,36,170,205,208] :=
    rup _ (cc c714 (cc c846 (cc c230 (cc c314 (cc c374 (cc c552 (cc c425 (cc c78 (cc c59 (cc c398 (cc c299 (cc c136 (cc c114 (cc c342 (cc c883 (cc c423 (cc c367 (cc c773 (cc c345 (cc c116 (cc c874 (cc c34 (cc c235 (cc c69 (cc c658 (cc c150 cn)))))))))))))))))))))))))) (by decide)
  have c885 : certSat p [185,198,246,230,54,170,162,186,258,126,116,36] :=
    rup _ (cc c714 (cc c264 (cc c398 (cc c44 (cc c136 (cc c178 (cc c423 (cc c367 (cc c773 (cc c345 (cc c116 (cc c874 (cc c34 (cc c235 (cc c69 (cc c150 (cc c318 (cc c658 (cc c859 (cc c201 cn)))))))))))))))))))) (by decide)
  have c886 : certSat p [245,93,116,126,250,230,258,54,246,162,170] :=
    rup _ (cc c346 (cc c107 (cc c201 (cc c764 (cc c118 (cc c848 (cc c35 (cc c241 (cc c98 (cc c799 (cc c645 (cc c63 (cc c814 cn))))))))))))) (by decide)
  have c887 : certSat p [101,244,258,170,162] :=
    rup _ (cc c34 (cc c235 (cc c69 (cc c658 (cc c150 cn))))) (by decide)
  have c888 : certSat p [21,198,170,230,116,208,54,186,256,246,258] :=
    rup _ (cc c846 (cc c8 (cc c153 (cc c114 (cc c294 (cc c589 (cc c420 (cc c720 cn)))))))) (by decide)
  have c889 : certSat p [16,198,230,54,126,256,116] :=
    rup _ (cc c423 (cc c773 (cc c367 cn))) (by decide)
  have c890 : certSat p [198,230,170,258,246,54,126,116,186,162,36,208,180] :=
    rup _ (cc c714 (cc c885 (cc c882 (cc c78 (cc c168 (cc c351 (cc c12 (cc c175 (cc c108 (cc c886 (cc c290 (cc c887 (cc c874 (cc c116 (cc c345 (cc c889 (cc c589 (cc c195 (cc c669 (cc c765 cn)))))))))))))))))))) (by decide)
  have c891 : certSat p [230,246,170,258,116,126,54,162,140,36,186,208,180] :=
    rup _ (cc c882 (cc c890 (cc c87 (cc c571 (cc c585 (cc c31 (cc c175 (cc c660 (cc c108 (cc c886 (cc c589 (cc c290 (cc c195 (cc c669 (cc c765 cn))))))))))))))) (by decide)
  have c892 : certSat p [231,112,102,126,116,162,170,156,54,258] :=
    rup _ (cc c346 (cc c883 (cc c118 (cc c764 (cc c35 (cc c241 (cc c799 (cc c63 (cc c814 (cc c130 (cc c282 (cc c847 (cc c52 (cc c275 cn)))))))))))))) (by decide)
  have c893 : certSat p [245,230,170,258,126,54,162,116,36,186,208,142] :=
    rup _ (cc c346 (cc c342 (cc c764 (cc c118 (cc c114 (cc c35 (cc c241 (cc c299 (cc c799 (cc c59 (cc c63 (cc c295 (cc c258 (cc c891 (cc c44 (cc c262 cn)))))))))))))))) (by decide)
  have c894 : certSat p [247,14,116,186,208] :=
    rup _ (cc c295 (cc c863 (cc c880 cn))) (by decide)
  have c895 : certSat p [137,244,156,170,258] :=
    rup _ (cc c58 (cc c195 (cc c669 (cc c765 cn)))) (by decide)
  have c896 : certSat p [138,205,162,186,126,116,54,36,170,258,208] :=
    rup _ (cc c880 (cc c884 cn)) (by decide)
  have c897 : certSat p [205,208,116,186,36,54,126,162,102] :=
    rup _ (cc c846 (cc c224 (cc c230 (cc c314 (cc c864 (cc c879 (cc c26 (cc c425 (cc c896 (cc c220 (cc c60 (cc c295 (cc c892 (cc c891 (cc c893 (cc c262 (cc c895 (cc c44 (cc c589 (cc c273 (cc c889 (cc c87 (cc c571 (cc c660 (cc c31 cn))))))))))))))))))))))))) (by decide)
  have c898 : certSat p [257,136,64,258,170,162,198,54,126,116,186,36,208,230] :=
    rup _ (cc c714 (cc c273 (cc c345 (cc c44 (cc c116 (cc c262 (cc c874 (cc c890 (cc c887 (cc c289 (cc c107 (cc c55 (cc c854 cn))))))))))))) (by decide)
  have c899 : certSat p [136,208,186,116,230,198,54,126,64,258,170,162,36] :=
    rup _ (cc c898 (cc c889 (cc c6 (cc c589 (cc c894 cn))))) (by decide)
  have c900 : certSat p [208,36,54,162,116,126,186,102] :=
    rup _ (cc c864 (cc c879 (cc c897 (cc c881 (cc c882 (cc c90 (cc c231 (cc c465 (cc c571 (cc c198 (cc c256 (cc c892 (cc c899 (cc c57 (cc c58 (cc c291 (cc c895 (cc c853 (cc c893 (cc c61 cn)))))))))))))))))))) (by decide)
  have c901 : certSat p [245,198,36,108,170,116,126,206,162,204,160,258,138] :=
    rup _ (cc c846 (cc c106 (cc c107 (cc c201 (cc c319 (cc c342 (cc c854 (cc c69 (cc c840 (cc c114 (cc c150 (cc c711 (cc c299 (cc c185 (cc c188 (cc c724 cn)))))))))))))))) (by decide)
  have c902 : certSat p [137,250,244,54,102,258,138,170,132] :=
    rup _ (cc c58 (cc c195 (cc c895 (cc c853 (cc c196 (cc c148 (cc c20 (cc c36 (cc c182 (cc c246 (cc c17 (cc c750 cn)))))))))))) (by decide)
  have c903 : certSat p [230,244,18,108,258,160,102,54,138,170,198,126,256,116] :=
    rup _ (cc c846 (cc c889 (cc c139 (cc c142 (cc c98 (cc c286 (cc c902 (cc c55 (cc c562 (cc c290 (cc c185 (cc c608 (cc c40 (cc c7 (cc c247 (cc c147 (cc c36 cn))))))))))))))))) (by decide)
  have c904 : certSat p [198,36,116,186,102,54,126,162] :=
    rup _ (cc c714 (cc c846 (cc c864 (cc c879 (cc c900 (cc c92 (cc c93 (cc c226 (cc c316 (cc c26 (cc c143 (cc c218 (cc c221 (cc c901 (cc c887 (cc c874 (cc c116 (cc c345 (cc c903 (cc c191 (cc c287 (cc c17 (cc c186 (cc c869 (cc c36 (cc c148 (cc c857 (cc c228 (cc c678 (cc c369 (cc c175 (cc c214 (cc c12 (cc c171 (cc c86 (cc c357 (cc c267 (cc c44 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c905 : certSat p [22,12,258,160,54,170,184,178,218,36,102,79] :=
    rup _ (cc c143 (cc c218 (cc c221 (cc c857 (cc c7 (cc c299 (cc c147 (cc c114 (cc c36 (cc c294 (cc c247 (cc c250 (cc c40 (cc c355 (cc c185 (cc c194 (cc c17 (cc c562 (cc c678 (cc c192 (cc c142 (cc c98 (cc c3 (cc c138 cn)))))))))))))))))))))))) (by decide)
  have c906 : certSat p [36,54,116,162,154,102,126,186] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c864 (cc c879 (cc c900 (cc c904 (cc c118 (cc c226 (cc c232 (cc c316 (cc c331 (cc c88 (cc c134 (cc c265 (cc c26 (cc c82 (cc c398 (cc c44 (cc c143 (cc c333 (cc c258 (cc c261 (cc c273 (cc c63 (cc c905 (cc c723 (cc c10 (cc c148 (cc c151 (cc c154 (cc c338 (cc c36 (cc c114 (cc c116 (cc c246 (cc c249 (cc c869 (cc c299 (cc c244 (cc c186 (cc c764 (cc c828 (cc c199 (cc c752 (cc c753 cn)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c907 : certSat p [105,269,116,126,258,198,246,162,170] :=
    rup _ (cc c246 (cc c249 (cc c775 cn))) (by decide)
  have c908 : certSat p [156,256,198,54,126,246,116,244,170,258] :=
    rup _ (cc c883 (cc c895 (cc c889 (cc c589 cn)))) (by decide)
  have c909 : certSat p [244,90,186,198,54,126,246,116,102,162] :=
    rup _ (cc c714 (cc c846 (cc c864 (cc c879 (cc c887 (cc c874 (cc c116 (cc c345 (cc c907 (cc c908 (cc c36 (cc c67 (cc c254 (cc c882 (cc c148 (cc c702 (cc c232 (cc c857 (cc c29 (cc c228 cn)))))))))))))))))))) (by decide)
  have c910 : certSat p [54,186,126,162,102,116,154] :=
    rup _ (cc c346 (cc c864 (cc c879 (cc c906 (cc c118 (cc c164 (cc c170 (cc c173 (cc c909 (cc c107 (cc c201 (cc c325 (cc c764 (cc c73 (cc c35 (cc c241 (cc c311 (cc c799 (cc c63 (cc c258 (cc c814 (cc c44 (cc c130 (cc c282 (cc c178 (cc c52 (cc c859 (cc c275 (cc c126 (cc c191 (cc c892 (cc c767 (cc c43 cn))))))))))))))))))))))))))))))))) (by decide)
  have c911 : certSat p [101,170,102,116,126,55,258,162] :=
    rup _ (cc c346 (cc c35 (cc c241 (cc c187 (cc c887 (cc c118 (cc c799 (cc c779 (cc c63 (cc c246 (cc c814 (cc c36 (cc c282 (cc c250 (cc c52 (cc c48 (cc c275 cn))))))))))))))))) (by decide)
  have c912 : certSat p [156,158,60,170,244] :=
    rup _ (cc c66 (cc c726 (cc c198 (cc c20 cn)))) (by decide)
  have c913 : certSat p [231,36,116,184,258,141] :=
    rup _ (cc c138 (cc c287 (cc c678 (cc c142 (cc c175 (cc c3 (cc c12 (cc c134 (cc c171 (cc c86 (cc c357 (cc c267 (cc c44 cn))))))))))))) (by decide)
  have c914 : certSat p [111,186,116,120,228,258,170,102,60,244] :=
    rup _ (cc c846 (cc c41 (cc c246 (cc c255 (cc c36 (cc c912 (cc c148 (cc c250 (cc c67 (cc c882 (cc c48 (cc c702 (cc c232 (cc c275 (cc c857 (cc c228 (cc c296 (cc c29 (cc c369 (cc c164 (cc c214 (cc c913 (cc c98 (cc c127 (cc c558 (cc c358 (cc c559 (cc c140 (cc c175 (cc c108 cn)))))))))))))))))))))))))))))) (by decide)
  have c915 : certSat p [186,116,126,102,162,154] :=
    rup _ (cc c714 (cc c846 (cc c864 (cc c879 (cc c910 (cc c181 (cc c184 (cc c187 (cc c190 (cc c911 (cc c764 (cc c874 (cc c914 (cc c116 (cc c40 (cc c737 (cc c345 (cc c220 (cc c247 (cc c256 (cc c48 (cc c26 (cc c36 (cc c465 (cc c124 (cc c276 (cc c749 (cc c143 (cc c147 (cc c52 (cc c120 (cc c126 (cc c7 (cc c742 (cc c98 (cc c786 (cc c720 (cc c288 (cc c87 (cc c608 (cc c605 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c916 : certSat p [79,110,36,116,122,256,162,170,258,244,126,154,102] :=
    rup _ (cc c143 (cc c218 (cc c221 (cc c887 (cc c40 (cc c186 (cc c247 (cc c36 (cc c147 (cc c7 (cc c151 (cc c154 (cc c828 (cc c114 (cc c199 (cc c299 (cc c59 (cc c753 (cc c229 (cc c752 cn)))))))))))))))))))) (by decide)
  have c917 : certSat p [110,122,116,36,256,162,170,258,244,126,154,102] :=
    rup _ (cc c846 (cc c915 (cc c916 (cc c320 (cc c329 (cc c26 (cc c73 (cc c220 (cc c226 (cc c313 (cc c40 (cc c90 (cc c254 (cc c315 (cc c66 cn))))))))))))))) (by decide)
  have c918 : certSat p [122,230,244,102,258,170,36,12,184,178,218,116,256,162,126,154] :=
    rup _ (cc c846 (cc c915 (cc c917 (cc c320 (cc c41 (cc c185 (cc c246 (cc c73 (cc c36 (cc c313 (cc c148 (cc c250 (cc c48 (cc c187 (cc c17 (cc c905 (cc c192 (cc c375 (cc c676 (cc c98 (cc c194 (cc c231 (cc c286 (cc c562 (cc c291 (cc c853 (cc c227 (cc c295 (cc c29 (cc c108 (cc c166 (cc c174 (cc c12 cn))))))))))))))))))))))))))))))))) (by decide)
  have c919 : certSat p [251,108,52,230,160,8,56,12] :=
    rup _ (cc c142 (cc c291 (cc c3 (cc c562 (cc c132 (cc c98 (cc c16 (cc c127 (cc c119 (cc c0 cn)))))))))) (by decide)
  have c920 : certSat p [233,120,128,36,184,116,12] :=
    rup _ (cc c127 (cc c358 (cc c558 cn))) (by decide)
  have c921 : certSat p [230,52,244,102,258,170,36,12,184,178,218,116,256,162,126,154] :=
    rup _ (cc c846 (cc c915 (cc c918 (cc c320 (cc c329 (cc c49 (cc c123 (cc c188 (cc c249 (cc c275 (cc c73 (cc c36 (cc c920 (cc c313 (cc c148 (cc c98 (cc c190 (cc c286 (cc c905 (cc c26 (cc c226 (cc c90 (cc c231 (cc c315 (cc c66 (cc c254 (cc c562 (cc c919 (cc c902 (cc c227 (cc c295 (cc c29 (cc c108 (cc c166 (cc c174 (cc c12 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c922 : certSat p [83,250,36,204,140] :=
    rup _ (cc c223 (cc c226 (cc c59 (cc c90 (cc c227 (cc c295 (cc c231 (cc c108 (cc c29 (cc c174 (cc c166 (cc c12 cn)))))))))))) (by decide)
  have c923 : certSat p [199,36,116,162,170,258,244,126,154,102] :=
    rup _ (cc c846 (cc c88 (cc c134 (cc c265 (cc c915 (cc c398 (cc c44 (cc c329 (cc c740 (cc c180 (cc c261 (cc c273 (cc c96 (cc c921 (cc c138 (cc c913 (cc c3 (cc c142 (cc c922 (cc c26 (cc c857 (cc c148 (cc c36 (cc c246 (cc c249 (cc c916 cn)))))))))))))))))))))))))) (by decide)
  have c924 : certSat p [23,138,258,36,244,170,116,162,126,154,102] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c145 (cc c148 (cc c151 (cc c154 (cc c887 (cc c915 (cc c118 (cc c26 (cc c36 (cc c114 (cc c828 (cc c246 (cc c249 (cc c299 (cc c199 (cc c916 (cc c59 (cc c345 (cc c229 (cc c116 (cc c744 (cc c338 (cc c304 (cc c723 (cc c63 cn)))))))))))))))))))))))))))) (by decide)
  have c925 : certSat p [79,250,116,170,36,102,126,258,244,162,154] :=
    rup _ (cc c346 (cc c143 (cc c218 (cc c221 (cc c224 (cc c915 (cc c118 (cc c924 (cc c215 (cc c320 (cc c7 (cc c857 (cc c73 (cc c147 (cc c228 (cc c296 (cc c678 (cc c313 (cc c36 (cc c108 (cc c56 (cc c194 (cc c287 (cc c247 (cc c250 (cc c140 (cc c375 (cc c40 (cc c185 (cc c17 (cc c187 (cc c359 (cc c452 (cc c48 (cc c127 (cc c275 (cc c52 (cc c509 (cc c920 (cc c282 (cc c44 (cc c214 (cc c533 (cc c814 (cc c259 (cc c25 (cc c33 (cc c63 (cc c210 (cc c799 (cc c76 (cc c328 cn)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c926 : certSat p [250,36,126,170,116,102,258,244,162,154] :=
    rup _ (cc c346 (cc c846 (cc c915 (cc c925 (cc c118 (cc c215 (cc c320 (cc c329 (cc c26 (cc c73 (cc c220 (cc c226 (cc c922 (cc c313 (cc c90 (cc c228 (cc c296 (cc c678 (cc c315 (cc c108 (cc c56 (cc c194 (cc c66 (cc c140 (cc c196 (cc c254 (cc c20 (cc c505 (cc c40 (cc c852 (cc c246 (cc c187 (cc c359 (cc c36 (cc c127 (cc c250 (cc c48 (cc c275 (cc c52 (cc c509 (cc c920 (cc c282 (cc c44 (cc c214 (cc c533 (cc c814 (cc c259 (cc c25 (cc c33 (cc c63 (cc c210 (cc c799 (cc c76 (cc c328 cn)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c927 : certSat p [83,58,102,122,204,160] :=
    rup _ (cc c846 (cc c220 (cc c226 (cc c90 (cc c315 (cc c66 (cc c196 (cc c254 (cc c505 (cc c40 (cc c17 (cc c246 (cc c187 (cc c36 (cc c48 (cc c250 cn)))))))))))))))) (by decide)
  have c928 : certSat p [58,122,102,22,204,160] :=
    rup _ (cc c846 (cc c927 (cc c26 (cc c143 (cc c218 (cc c7 (cc c147 (cc c36 (cc c247 (cc c250 (cc c40 (cc c48 (cc c185 (cc c187 (cc c17 cn))))))))))))))) (by decide)
  have c929 : certSat p [36,170,126,116,102,258,244,162,154] :=
    rup _ (cc c346 (cc c846 (cc c915 (cc c923 (cc c926 (cc c118 (cc c215 (cc c320 (cc c329 (cc c110 (cc c111 (cc c142 (cc c175 (cc c291 (cc c73 (cc c12 (cc c608 (cc c313 (cc c165 (cc c171 (cc c86 (cc c267 (cc c44 (cc c259 (cc c357 (cc c214 (cc c533 (cc c25 (cc c33 (cc c210 (cc c76 (cc c328 (cc c799 (cc c63 (cc c814 (cc c130 (cc c282 (cc c52 (cc c275 (cc c928 (cc c19 (cc c183 (cc c811 (cc c20 (cc c375 (cc c196 (cc c218 (cc c66 (cc c26 (cc c315 (cc c226 (cc c90 cn)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c930 : certSat p [109,160,204] :=
    rup _ (cc c846 (cc c218 (cc c254 (cc c26 (cc c66 (cc c226 (cc c315 (cc c90 cn)))))))) (by decide)
  have c931 : certSat p [83,160,258,102,204,126,116,72,170,37] :=
    rup _ (cc c346 (cc c220 (cc c226 (cc c930 (cc c164 (cc c167 (cc c173 (cc c118 (cc c90 (cc c40 (cc c231 (cc c246 (cc c29 (cc c543 (cc c36 (cc c208 (cc c33 (cc c250 (cc c25 (cc c514 (cc c210 (cc c665 (cc c76 (cc c264 (cc c328 (cc c44 (cc c799 (cc c178 (cc c63 (cc c814 (cc c130 (cc c282 (cc c52 (cc c275 (cc c48 (cc c847 (cc c927 (cc c187 (cc c183 (cc c375 (cc c859 (cc c200 cn)))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c932 : certSat p [185,170,126,116,258,187,102,37] :=
    rup _ (cc c346 (cc c846 (cc c80 (cc c81 (cc c214 (cc c215 (cc c320 (cc c329 (cc c173 (cc c118 (cc c514 (cc c25 (cc c661 (cc c73 (cc c440 (cc c210 (cc c229 (cc c313 (cc c33 (cc c76 (cc c930 (cc c931 (cc c328 (cc c26 (cc c799 (cc c221 (cc c63 (cc c59 (cc c814 (cc c296 (cc c299 (cc c130 (cc c282 (cc c108 (cc c114 (cc c52 (cc c142 (cc c154 (cc c275 (cc c928 (cc c19 (cc c375 (cc c811 cn))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c933 : certSat p [170,258,116,162,126,102,244,154] :=
    rup _ (cc c846 (cc c915 (cc c929 (cc c215 (cc c320 (cc c329 (cc c164 (cc c167 (cc c170 (cc c173 (cc c932 (cc c73 (cc c78 (cc c313 (cc c213 (cc c931 (cc c25 (cc c26 (cc c208 (cc c29 (cc c228 (cc c231 (cc c857 (cc c10 (cc c148 (cc c36 (cc c246 (cc c249 (cc c776 cn))))))))))))))))))))))))))))) (by decide)
  have c934 : certSat p [239,256,126,116] :=
    rup _ (cc c270 (cc c282 (cc c44 (cc c52 (cc c271 (cc c284 (cc c112 cn))))))) (by decide)
  have c935 : certSat p [231,122,58,126,116,256] :=
    rup _ (cc c126 (cc c191 (cc c749 (cc c17 (cc c48 (cc c187 cn)))))) (by decide)
  have c936 : certSat p [23,94,60,126,116,258,187,108,102] :=
    rup _ (cc c346 (cc c714 (cc c148 (cc c154 (cc c118 (cc c36 (cc c114 (cc c246 (cc c249 (cc c299 (cc c40 (cc c186 (cc c823 (cc c304 (cc c63 (cc c723 (cc c338 (cc c116 (cc c345 (cc c935 (cc c641 (cc c752 (cc c774 (cc c170 cn)))))))))))))))))))))))) (by decide)
  have c937 : certSat p [230,248,36,116,72,98,126,102,22,204,160,228] :=
    rup _ (cc c346 (cc c98 (cc c118 (cc c127 (cc c192 (cc c928 (cc c49 (cc c275 (cc c52 (cc c558 (cc c282 (cc c500 (cc c814 (cc c44 (cc c63 (cc c259 (cc c799 (cc c328 (cc c76 (cc c210 (cc c25 (cc c214 (cc c358 (cc c559 (cc c140 (cc c175 (cc c108 cn))))))))))))))))))))))))))) (by decide)
  have c938 : certSat p [209,98,102,116,126,258,60,187] :=
    rup _ (cc c346 (cc c846 (cc c92 (cc c226 (cc c232 (cc c316 (cc c215 (cc c118 (cc c26 (cc c930 (cc c143 (cc c936 (cc c7 (cc c857 (cc c147 (cc c153 (cc c228 (cc c296 (cc c36 (cc c114 (cc c29 (cc c247 (cc c294 (cc c164 (cc c505 (cc c562 (cc c937 (cc c913 (cc c80 (cc c214 (cc c25 (cc c514 (cc c210 (cc c76 (cc c328 (cc c799 (cc c63 (cc c814 (cc c130 (cc c282 (cc c847 (cc c52 (cc c275 cn))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c939 : certSat p [77,36,22,116,231,258,92] :=
    rup _ (cc c846 (cc c208 (cc c214 (cc c29 (cc c913 (cc c227 (cc c857 (cc c59 (cc c26 (cc c223 cn)))))))))) (by decide)
  have c940 : certSat p [36,231,258,22,116,204,178,72,92] :=
    rup _ (cc c846 (cc c138 (cc c939 (cc c25 (cc c210 (cc c76 (cc c259 (cc c514 (cc c44 (cc c80 (cc c267 (cc c913 (cc c857 (cc c26 (cc c922 (cc c142 (cc c175 (cc c3 (cc c12 (cc c134 (cc c171 (cc c86 cn)))))))))))))))))))))) (by decide)
  have c941 : certSat p [37,178,116,72,92] :=
    rup _ (cc c164 (cc c167 (cc c29 (cc c208 (cc c25 (cc c514 (cc c210 (cc c76 cn)))))))) (by decide)
  have c942 : certSat p [140,138,258,22] :=
    rup _ (cc c846 (cc c59 (cc c857 (cc c223 (cc c26 cn))))) (by decide)
  have c943 : certSat p [250,184,36,120,116,128,258,171,230,102,141] :=
    rup _ (cc c296 (cc c678 (cc c108 (cc c56 (cc c194 (cc c140 (cc c855 (cc c920 (cc c359 cn))))))))) (by decide)
  have c944 : certSat p [77,230,60,258,102,120,36,116,128,171,22,92] :=
    rup _ (cc c208 (cc c214 (cc c312 (cc c29 (cc c227 (cc c942 (cc c296 (cc c943 (cc c110 (cc c142 (cc c175 (cc c12 (cc c171 (cc c357 (cc c44 (cc c267 (cc c86 (cc c134 (cc c920 (cc c98 (cc c190 (cc c638 (cc c852 (cc c20 cn)))))))))))))))))))))))) (by decide)
  have c945 : certSat p [141,230,60,258,102,120,36,184,116,128,202,171] :=
    rup _ (cc c296 (cc c312 (cc c943 (cc c110 (cc c142 (cc c175 (cc c12 (cc c171 (cc c86 (cc c134 (cc c920 (cc c98 (cc c190 (cc c638 (cc c852 (cc c20 cn)))))))))))))))) (by decide)
  have c946 : certSat p [123,60,258,102,116,204,171,72,92,126] :=
    rup _ (cc c346 (cc c846 (cc c49 (cc c249 (cc c275 (cc c237 (cc c312 (cc c118 (cc c36 (cc c52 (cc c148 (cc c282 (cc c814 (cc c63 (cc c799 (cc c328 (cc c941 (cc c940 (cc c944 (cc c25 (cc c210 (cc c76 (cc c259 (cc c514 (cc c44 (cc c80 (cc c267 (cc c945 (cc c857 (cc c942 (cc c26 (cc c295 (cc c922 (cc c111 (cc c142 (cc c175 (cc c12 (cc c171 (cc c86 (cc c134 (cc c920 (cc c98 (cc c190 (cc c638 (cc c852 (cc c20 cn)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c947 : certSat p [65,140,122,126,116,258,187,102] :=
    rup _ (cc c846 (cc c22 (cc c183 (cc c198 (cc c329 (cc c927 (cc c928 (cc c930 (cc c26 (cc c936 (cc c221 (cc c229 (cc c59 cn))))))))))))) (by decide)
  have c948 : certSat p [79,140,126,116,258,187,102,60] :=
    rup _ (cc c218 (cc c221 (cc c857 (cc c59 (cc c936 (cc c229 cn)))))) (by decide)
  have c949 : certSat p [230,83,126,116,72,92,98,204,140,63,246,232] :=
    rup _ (cc c346 (cc c98 (cc c118 (cc c190 (cc c638 (cc c6 (cc c142 (cc c763 (cc c922 (cc c934 (cc c941 (cc c814 (cc c328 (cc c63 (cc c799 cn))))))))))))))) (by decide)
  have c950 : certSat p [140,232,116,98,126,102,122,258,187,60] :=
    rup _ (cc c346 (cc c846 (cc c215 (cc c329 (cc c947 (cc c938 (cc c948 (cc c118 (cc c20 (cc c90 (cc c26 (cc c231 (cc c145 (cc c220 (cc c942 (cc c295 (cc c949 (cc c847 (cc c130 (cc c814 (cc c63 (cc c799 (cc c328 (cc c940 (cc c941 cn))))))))))))))))))))))))) (by decide)
  have c951 : certSat p [229,136,242,258,158,102,248] :=
    rup _ (cc c190 (cc c286 (cc c852 (cc c55 (cc c854 cn))))) (by decide)
  have c952 : certSat p [113,22,122,204,102] :=
    rup _ (cc c186 (cc c256 (cc c928 cn))) (by decide)
  have c953 : certSat p [232,258,116,98,126,102,122,242,158,187,60] :=
    rup _ (cc c346 (cc c215 (cc c329 (cc c950 (cc c118 (cc c228 (cc c296 (cc c299 (cc c114 (cc c154 (cc c294 (cc c952 (cc c951 (cc c98 (cc c847 (cc c130 (cc c814 (cc c63 (cc c799 (cc c328 (cc c940 (cc c941 cn)))))))))))))))))))))) (by decide)
  have c954 : certSat p [112,122,102,58,204,60] :=
    rup _ (cc c846 (cc c505 (cc c17 (cc c184 (cc c187 (cc c40 (cc c48 (cc c246 (cc c250 (cc c36 cn)))))))))) (by decide)
  have c955 : certSat p [258,244,116,102,126,162,154] :=
    rup _ (cc c846 (cc c915 (cc c933 (cc c215 (cc c329 (cc c237 (cc c312 (cc c324 (cc c104 (cc c199 (cc c938 (cc c90 (cc c231 (cc c946 (cc c953 (cc c192 (cc c288 (cc c954 (cc c220 (cc c952 (cc c26 (cc c608 (cc c948 (cc c296 cn)))))))))))))))))))))))) (by decide)
  have c956 : certSat p [92,170,116,204,160,10,230,132,22,72,126,102,228,248,128,65,56,178] :=
    rup _ (cc c941 (cc c509 (cc c937 (cc c44 (cc c33 (cc c537 (cc c533 cn))))))) (by decide)
  have c957 : certSat p [244,116,126,102,162,154] :=
    rup _ (cc c346 (cc c915 (cc c955 (cc c118 (cc c215 (cc c320 (cc c329 (cc c332 (cc c152 (cc c292 (cc c298 (cc c340 (cc c104 (cc c200 (cc c318 (cc c324 (cc c69 (cc c73 (cc c866 (cc c151 (cc c313 (cc c930 (cc c40 (cc c375 (cc c185 (cc c928 (cc c17 (cc c49 (cc c275 (cc c181 (cc c190 (cc c359 (cc c52 (cc c20 (cc c100 (cc c127 (cc c288 (cc c282 (cc c558 (cc c55 (cc c814 (cc c290 (cc c63 (cc c303 (cc c95 (cc c328 (cc c956 (cc c468 (cc c14 (cc c169 (cc c500 (cc c537 (cc c44 cn))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c958 : certSat p [60,258,98,126,102,116,242,187,112,171,92] :=
    rup _ (cc c215 (cc c329 (cc c312 (cc c946 (cc c953 (cc c954 (cc c192 cn))))))) (by decide)
  have c959 : certSat p [22,242,64,126,116,98,102,187,171,262,20] :=
    rup _ (cc c346 (cc c846 (cc c215 (cc c329 (cc c7 (cc c118 (cc c143 (cc c152 (cc c26 (cc c114 (cc c220 (cc c223 (cc c226 (cc c299 (cc c90 (cc c59 (cc c231 (cc c295 (cc c958 (cc c21 (cc c181 (cc c193 (cc c566 (cc c291 (cc c922 (cc c941 (cc c261 (cc c328 (cc c44 (cc c799 (cc c178 (cc c63 (cc c814 (cc c130 (cc c804 (cc c859 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c960 : certSat p [141,246,262,134] :=
    rup _ (cc c296 (cc c299 (cc c108 (cc c114 (cc c291 (cc c292 (cc c55 cn))))))) (by decide)
  have c961 : certSat p [37,187,116,122,126,58,171,160,55,79,102,262,134] :=
    rup _ (cc c346 (cc c714 (cc c164 (cc c173 (cc c181 (cc c221 (cc c118 (cc c960 (cc c59 (cc c948 (cc c229 (cc c850 (cc c29 (cc c935 (cc c207 (cc c273 (cc c345 (cc c44 (cc c116 (cc c259 (cc c338 (cc c388 (cc c723 (cc c304 (cc c63 cn))))))))))))))))))))))))) (by decide)
  have c962 : certSat p [231,36,187,116,58,98,126,102,122,242,158,60] :=
    rup _ (cc c346 (cc c714 (cc c100 (cc c138 (cc c287 (cc c935 (cc c118 (cc c953 (cc c345 (cc c292 (cc c116 (cc c55 (cc c338 (cc c291 (cc c723 (cc c63 (cc c304 (cc c740 (cc c89 (cc c136 (cc c3 (cc c605 (cc c140 (cc c108 cn)))))))))))))))))))))))) (by decide)
  have c963 : certSat p [116,126,102,162,154] :=
    rup _ (cc c846 (cc c915 (cc c957 (cc c320 (cc c106 (cc c107 (cc c201 (cc c319 (cc c325 (cc c342 (cc c69 (cc c73 (cc c150 (cc c234 (cc c312 (cc c959 (cc c145 (cc c148 (cc c26 (cc c36 (cc c218 (cc c246 (cc c249 (cc c40 (cc c186 (cc c256 (cc c487 (cc c438 (cc c181 (cc c194 (cc c961 (cc c962 (cc c452 (cc c850 (cc c289 (cc c948 (cc c960 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c964 : certSat p [55,122,200,36,102,230,258] :=
    rup _ (cc c846 (cc c184 (cc c187 (cc c190 (cc c48 (cc c98 (cc c250 (cc c139 (cc c288 (cc c36 (cc c605 (cc c147 (cc c246 (cc c608 (cc c40 (cc c7 (cc c220 (cc c143 (cc c26 cn))))))))))))))))))) (by decide)
  have c965 : certSat p [248,122,258,162,102,58,267,54,65] :=
    rup _ (cc c846 (cc c195 (cc c198 (cc c201 (cc c852 (cc c608 (cc c312 (cc c928 (cc c887 (cc c329 (cc c874 cn))))))))))) (by decide)
  have c966 : certSat p [122,58,200,36,258,162,102,230,267,60] :=
    rup _ (cc c964 (cc c17 (cc c182 (cc c20 (cc c195 (cc c965 (cc c109 (cc c605 (cc c589 cn))))))))) (by decide)
  have c967 : certSat p [58,36,230,126,200,236,258,162,102,267,60] :=
    rup _ (cc c966 (cc c49 (cc c188 (cc c275 (cc c17 (cc c52 (cc c190 (cc c282 (cc c98 (cc c101 (cc c127 (cc c558 cn)))))))))))) (by decide)
  have c968 : certSat p [22,94,12,36,117,258,134,132] :=
    rup _ (cc c846 (cc c55 (cc c291 (cc c678 (cc c853 (cc c857 (cc c227 (cc c26 (cc c29 (cc c922 (cc c627 (cc c329 cn)))))))))))) (by decide)
  have c969 : certSat p [23,112,102] :=
    rup _ (cc c846 (cc c145 (cc c148 (cc c26 (cc c36 (cc c218 (cc c246 (cc c40 cn)))))))) (by decide)
  have c970 : certSat p [36,60,258,102,230,117,126,162] :=
    rup _ (cc c346 (cc c714 (cc c257 (cc c266 (cc c269 (cc c118 (cc c63 (cc c875 (cc c339 (cc c116 (cc c967 (cc c183 (cc c186 (cc c192 (cc c20 (cc c969 (cc c98 (cc c194 (cc c137 (cc c286 (cc c55 (cc c968 (cc c291 (cc c166 (cc c853 (cc c12 (cc c295 (cc c174 (cc c108 cn))))))))))))))))))))))))))))) (by decide)
  have c971 : certSat p [54,58,258,162,102,267,112,60,10,230,246,16] :=
    rup _ (cc c846 (cc c17 (cc c638 (cc c505 (cc c20 (cc c314 (cc c329 (cc c198 (cc c201 (cc c66 (cc c312 (cc c874 (cc c887 cn))))))))))))) (by decide)
  have c972 : certSat p [123,60,230,246,16,236,126] :=
    rup _ (cc c49 (cc c188 (cc c275 (cc c52 (cc c282 (cc c101 (cc c558 (cc c127 (cc c98 (cc c190 (cc c17 (cc c638 (cc c183 (cc c20 cn)))))))))))))) (by decide)
  have c973 : certSat p [11,65,162,102,122,267,258,200,37,50] :=
    rup _ (cc c121 (cc c124 (cc c183 (cc c16 (cc c48 (cc c131 (cc c187 (cc c599 (cc c965 (cc c111 cn)))))))))) (by decide)
  have c974 : certSat p [54,160,258,37,122,102,117,162,58,60,10,230] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c170 (cc c173 (cc c257 (cc c263 (cc c266 (cc c17 (cc c118 (cc c86 (cc c185 (cc c63 (cc c136 (cc c875 (cc c339 (cc c116 (cc c971 (cc c42 (cc c247 (cc c371 (cc c36 (cc c928 (cc c147 (cc c698 (cc c93 (cc c331 (cc c778 (cc c781 (cc c82 (cc c321 cn))))))))))))))))))))))))))))))) (by decide)
  have c975 : certSat p [65,37,258,117,122,102,230,162] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c22 (cc c183 (cc c195 (cc c198 (cc c173 (cc c179 (cc c257 (cc c263 (cc c266 (cc c118 (cc c589 (cc c63 (cc c875 (cc c339 (cc c116 (cc c973 (cc c974 (cc c184 (cc c371 (cc c928 (cc c954 (cc c10 (cc c698 (cc c43 (cc c93 (cc c331 (cc c778 (cc c781 (cc c82 (cc c321 cn))))))))))))))))))))))))))))))))) (by decide)
  have c976 : certSat p [60,258,117,102,230,162,126] :=
    rup _ (cc c846 (cc c263 (cc c266 (cc c269 (cc c970 (cc c170 (cc c173 (cc c86 (cc c136 (cc c972 (cc c975 (cc c20 (cc c638 (cc c19 (cc c184 (cc c187 (cc c48 (cc c250 (cc c36 (cc c147 (cc c246 (cc c40 (cc c256 (cc c371 (cc c928 (cc c698 (cc c93 (cc c331 (cc c778 (cc c781 (cc c82 (cc c321 cn)))))))))))))))))))))))))))))))) (by decide)
  have c977 : certSat p [23,258,117,61,230,102] :=
    rup _ (cc c346 (cc c846 (cc c10 (cc c151 (cc c154 (cc c257 (cc c266 (cc c22 (cc c181 (cc c199 (cc c969 (cc c118 (cc c643 (cc c114 (cc c43 (cc c487 (cc c63 (cc c566 (cc c797 (cc c299 (cc c840 (cc c304 (cc c291 (cc c439 (cc c598 cn))))))))))))))))))))))))) (by decide)
  have c978 : certSat p [242,22,117,258,230,61] :=
    rup _ (cc c266 (cc c22 (cc c181 (cc c193 (cc c566 (cc c854 (cc c797 (cc c288 (cc c291 (cc c98 (cc c853 (cc c137 (cc c295 (cc c968 (cc c108 (cc c166 (cc c174 (cc c12 cn)))))))))))))))))) (by decide)
  have c979 : certSat p [258,230,162,117,102,126] :=
    rup _ (cc c346 (cc c714 (cc c257 (cc c976 (cc c118 (cc c21 (cc c181 (cc c977 (cc c63 (cc c978 (cc c875 (cc c107 (cc c324 (cc c339 (cc c887 (cc c116 (cc c874 (cc c320 (cc c329 (cc c73 (cc c313 (cc c930 (cc c375 (cc c17 (cc c928 (cc c188 cn)))))))))))))))))))))))))) (by decide)
  have c980 : certSat p [22,204,132,126,102,236,168,240,162,18] :=
    rup _ (cc c7 (cc c147 (cc c150 (cc c36 (cc c69 (cc c247 (cc c319 (cc c104 (cc c200 (cc c324 (cc c73 (cc c313 (cc c930 (cc c40 (cc c375 (cc c185 (cc c928 (cc c17 (cc c49 (cc c275 (cc c359 (cc c52 (cc c127 (cc c282 (cc c558 (cc c101 cn)))))))))))))))))))))))))) (by decide)
  have c981 : certSat p [187,240,230,132,162,102,126,236,18] :=
    rup _ (cc c320 (cc c329 (cc c980 (cc c151 (cc c969 (cc c69 (cc c318 (cc c104 (cc c201 (cc c325 (cc c452 (cc c73 (cc c487 cn))))))))))))) (by decide)
  have c982 : certSat p [209,230,132,117,186,138] :=
    rup _ (cc c263 (cc c266 (cc c456 (cc c597 (cc c466 (cc c479 (cc c111 (cc c290 (cc c599 (cc c55 (cc c137 (cc c288 (cc c98 cn))))))))))))) (by decide)
  have c983 : certSat p [23,54,240,186,208,102] :=
    rup _ (cc c881 (cc c969 (cc c487 cn))) (by decide)
  have c984 : certSat p [167,240,267,186] :=
    rup _ (cc c235 (cc c319 (cc c874 (cc c104 (cc c324 cn))))) (by decide)
  have c985 : certSat p [230,102,162,117,126] :=
    rup _ (cc c346 (cc c714 (cc c257 (cc c269 (cc c979 (cc c118 (cc c152 (cc c292 (cc c298 (cc c340 (cc c63 (cc c981 (cc c875 (cc c982 (cc c339 (cc c116 (cc c984 (cc c69 (cc c150 (cc c318 (cc c7 (cc c104 (cc c983 (cc c201 (cc c452 cn))))))))))))))))))))))))) (by decide)
  have c986 : certSat p [113,120,200,231,208,50,102] :=
    rup _ (cc c846 (cc c220 (cc c247 (cc c99 (cc c138 (cc c287 (cc c26 (cc c36 (cc c143 (cc c221 (cc c147 (cc c249 (cc c7 (cc c48 (cc c154 (cc c124 (cc c742 (cc c3 (cc c140 (cc c698 (cc c960 (cc c292 (cc c59 (cc c447 (cc c425 (cc c164 cn)))))))))))))))))))))))))) (by decide)
  have c987 : certSat p [259,22,267,186,162] :=
    rup _ (cc c152 (cc c340 (cc c7 (cc c984 (cc c150 (cc c69 cn)))))) (by decide)
  have c988 : certSat p [55,186,162,117,126,102,208] :=
    rup _ (cc c346 (cc c714 (cc c184 (cc c187 (cc c179 (cc c257 (cc c266 (cc c269 (cc c985 (cc c118 (cc c138 (cc c287 (cc c986 (cc c63 (cc c40 (cc c969 (cc c875 (cc c246 (cc c339 (cc c36 (cc c116 (cc c250 (cc c987 (cc c48 (cc c275 (cc c52 (cc c282 (cc c101 (cc c558 (cc c121 (cc c16 (cc c131 (cc c3 (cc c142 (cc c599 (cc c627 (cc c678 (cc c942 (cc c227 (cc c295 (cc c29 (cc c108 (cc c166 (cc c174 (cc c12 cn))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c989 : certSat p [139,92,126,50,54,64,242,236,14,36] :=
    rup _ (cc c227 (cc c295 (cc c298 (cc c29 (cc c166 (cc c12 (cc c174 (cc c108 (cc c142 (cc c291 (cc c3 (cc c566 (cc c131 (cc c20 (cc c16 (cc c780 (cc c121 (cc c49 (cc c275 (cc c52 (cc c558 (cc c282 (cc c101 cn))))))))))))))))))))))) (by decide)
  have c990 : certSat p [251,54,126,50,236,64,242,258,14] :=
    rup _ (cc c110 (cc c142 (cc c291 (cc c3 (cc c566 (cc c131 (cc c20 (cc c16 (cc c780 (cc c121 (cc c49 (cc c275 (cc c52 (cc c558 (cc c282 (cc c101 cn)))))))))))))))) (by decide)
  have c991 : certSat p [12,54,126,64,242,14,139,117,186,250] :=
    rup _ (cc c179 (cc c266 (cc c269 (cc c627 (cc c599 (cc c989 cn)))))) (by decide)
  have c992 : certSat p [186,242,102,126,117,162,188] :=
    rup _ (cc c346 (cc c714 (cc c179 (cc c257 (cc c269 (cc c985 (cc c82 (cc c118 (cc c126 (cc c138 (cc c191 (cc c287 (cc c331 (cc c63 (cc c988 (cc c875 (cc c17 (cc c339 (cc c183 (cc c186 (cc c116 (cc c969 (cc c987 (cc c990 (cc c678 (cc c942 (cc c991 (cc c131 (cc c16 (cc c121 (cc c0 (cc c847 (cc c128 (cc c275 (cc c101 (cc c52 (cc c282 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c993 : certSat p [258,250,204,36,22,134] :=
    rup _ (cc c846 (cc c678 (cc c857 (cc c922 (cc c26 cn))))) (by decide)
  have c994 : certSat p [123,168,126,102,236,204,162,134,200,14,50] :=
    rup _ (cc c49 (cc c249 (cc c275 (cc c36 (cc c52 (cc c148 (cc c282 (cc c101 (cc c558 (cc c121 (cc c16 (cc c131 (cc c3 (cc c142 (cc c599 (cc c993 (cc c152 (cc c292 (cc c340 (cc c980 cn)))))))))))))))))))) (by decide)
  have c995 : certSat p [259,36,102,126,236,204,162,50,200,231,171] :=
    rup _ (cc c152 (cc c292 (cc c340 (cc c138 (cc c287 (cc c74 (cc c447 (cc c980 (cc c994 (cc c124 (cc c969 (cc c48 (cc c487 (cc c187 cn)))))))))))))) (by decide)
  have c996 : certSat p [11,36,204,102,258,134,56,14,122,50] :=
    rup _ (cc c121 (cc c124 (cc c16 (cc c48 (cc c131 (cc c187 (cc c3 (cc c17 (cc c142 (cc c186 (cc c993 (cc c969 cn)))))))))))) (by decide)
  have c997 : certSat p [36,171,117,126,162,102] :=
    rup _ (cc c846 (cc c74 (cc c321 (cc c324 (cc c179 (cc c266 (cc c269 (cc c985 (cc c992 (cc c99 (cc c138 (cc c191 (cc c287 (cc c329 (cc c994 (cc c995 (cc c996 (cc c447 (cc c742 (cc c847 (cc c57 (cc c605 (cc c952 (cc c608 cn)))))))))))))))))))))))) (by decide)
  have c998 : certSat p [171,102,117,126,162] :=
    rup _ (cc c74 (cc c321 (cc c324 (cc c179 (cc c263 (cc c266 (cc c269 (cc c985 (cc c997 (cc c992 (cc c126 (cc c138 (cc c287 (cc c170 (cc c329 (cc c778 (cc c86 (cc c994 (cc c93 (cc c136 (cc c3 (cc c131 (cc c16 (cc c121 (cc c0 (cc c847 (cc c122 (cc c986 cn)))))))))))))))))))))))))))) (by decide)
  have c999 : certSat p [10,182,200,220,170,162,102,231,50,126,236] :=
    rup _ (cc c846 (cc c99 (cc c126 (cc c138 (cc c191 (cc c287 (cc c742 (cc c0 (cc c3 (cc c122 (cc c128 (cc c140 (cc c101 (cc c282 (cc c52 (cc c275 (cc c48 (cc c847 (cc c189 (cc c42 (cc c256 (cc c986 (cc c17 (cc c371 (cc c93 (cc c232 (cc c181 (cc c928 (cc c151 (cc c154 (cc c615 (cc c960 (cc c761 (cc c660 (cc c778 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c1000 : certSat p [113,124,102,56] :=
    rup _ (cc c186 (cc c247 (cc c17 (cc c36 (cc c187 (cc c249 (cc c48 cn))))))) (by decide)
  have c1001 : certSat p [204,122,102,236,162,267,11,36,134,56,14,126,50] :=
    rup _ (cc c124 (cc c996 (cc c1000 (cc c152 (cc c292 (cc c340 (cc c969 (cc c980 (cc c987 (cc c320 cn)))))))))) (by decide)
  have c1002 : certSat p [122,126,117,162,102] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c179 (cc c257 (cc c263 (cc c266 (cc c269 (cc c985 (cc c998 (cc c118 (cc c138 (cc c191 (cc c287 (cc c63 (cc c304 (cc c875 (cc c999 (cc c339 (cc c121 (cc c124 (cc c116 (cc c16 (cc c48 (cc c1000 (cc c131 (cc c187 (cc c969 (cc c3 (cc c17 (cc c142 (cc c183 (cc c599 (cc c1001 (cc c92 (cc c230 (cc c329 (cc c425 (cc c627 (cc c987 (cc c669 (cc c678 (cc c989 (cc c59 cn)))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1003 : certSat p [186,126,117,162,102] :=
    rup _ (cc c346 (cc c714 (cc c179 (cc c257 (cc c263 (cc c266 (cc c269 (cc c597 (cc c985 (cc c998 (cc c1002 (cc c118 (cc c138 (cc c191 (cc c287 (cc c51 (cc c63 (cc c1000 (cc c304 (cc c875 (cc c969 (cc c999 (cc c339 (cc c121 (cc c116 (cc c16 (cc c874 (cc c987 (cc c131 (cc c887 (cc c3 (cc c107 (cc c201 (cc c142 (cc c599 (cc c627 (cc c678 (cc c369 (cc c942 (cc c988 (cc c989 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1004 : certSat p [151] :=
    rup _ (cc c65 (cc c251 (cc c277 (cc c305 (cc c963 (cc c179 (cc c266 (cc c269 (cc c985 (cc c1002 (cc c1003 (cc c138 (cc c287 (cc c320 (cc c329 (cc c994 cn)))))))))))))))) (by decide)
  have c1005 : certSat p [123,162,102,204,126,168,134,14] :=
    rup _ (cc c249 (cc c36 (cc c253 (cc c963 (cc c179 (cc c266 (cc c269 (cc c994 cn)))))))) (by decide)
  have c1006 : certSat p [22,246,48,10,204,102,122,20,165] :=
    rup _ (cc c846 (cc c1004 (cc c952 (cc c7 (cc c318 (cc c549 (cc c847 (cc c152 (cc c184 (cc c930 (cc c859 (cc c198 cn)))))))))))) (by decide)
  have c1007 : certSat p [246,116,187,220,134,48,10,102,122,20,165] :=
    rup _ (cc c846 (cc c215 (cc c329 (cc c548 (cc c1006 (cc c388 (cc c145 (cc c154 (cc c213 (cc c665 (cc c26 (cc c960 (cc c221 (cc c59 (cc c229 (cc c661 (cc c398 (cc c739 cn)))))))))))))))))) (by decide)
  have c1008 : certSat p [162,134,14,187,102,126] :=
    rup _ (cc c346 (cc c714 (cc c320 (cc c329 (cc c118 (cc c1005 (cc c1002 (cc c963 (cc c253 (cc c307 (cc c310 (cc c36 (cc c69 (cc c116 (cc c147 (cc c338 (cc c723 (cc c63 (cc c258 (cc c304 (cc c814 (cc c44 (cc c548 (cc c130 (cc c178 (cc c388 (cc c1007 (cc c665 (cc c140 (cc c173 (cc c3 (cc c398 (cc c136 cn))))))))))))))))))))))))))))))))) (by decide)
  have c1009 : certSat p [203,36,96,116,187,14] :=
    rup _ (cc c1004 (cc c89 (cc c136 (cc c267 (cc c3 (cc c44 (cc c140 (cc c259 (cc c271 (cc c357 (cc c655 (cc c497 (cc c685 (cc c214 (cc c191 (cc c440 (cc c709 cn))))))))))))))))) (by decide)
  have c1010 : certSat p [99,122,204,102,240,168] :=
    rup _ (cc c714 (cc c1004 (cc c237 (cc c243 (cc c73 (cc c116 (cc c313 (cc c310 (cc c402 (cc c930 (cc c64 (cc c375 (cc c252 (cc c928 (cc c36 (cc c148 cn)))))))))))))))) (by decide)
  have c1011 : certSat p [122,116,126,102,187,240,96] :=
    rup _ (cc c346 (cc c1004 (cc c320 (cc c329 (cc c118 (cc c1010 (cc c32 (cc c238 (cc c241 (cc c73 (cc c799 (cc c312 (cc c324 (cc c63 (cc c258 (cc c814 (cc c44 (cc c130 (cc c271 (cc c655 (cc c497 (cc c100 (cc c847 (cc c953 (cc c487 (cc c181 cn)))))))))))))))))))))))))) (by decide)
  have c1012 : certSat p [116,134,14,187,102,126] :=
    rup _ (cc c714 (cc c1004 (cc c320 (cc c329 (cc c1008 (cc c233 (cc c317 (cc c1011 (cc c51 (cc c188 (cc c249 (cc c1000 (cc c36 (cc c969 (cc c253 (cc c64 (cc c309 (cc c116 (cc c244 (cc c32 (cc c237 (cc c73 (cc c313 (cc c402 (cc c930 (cc c375 (cc c17 (cc c181 (cc c20 (cc c195 (cc c55 (cc c292 (cc c707 (cc c993 (cc c1009 (cc c142 (cc c175 (cc c3 (cc c12 (cc c134 (cc c171 (cc c86 cn)))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1013 : certSat p [134,126,14,102,187] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1008 (cc c1012 (cc c118 (cc c149 (cc c233 (cc c317 (cc c47 (cc c179 (cc c257 (cc c263 (cc c266 (cc c63 (cc c304 (cc c875 (cc c439 (cc c339 (cc c116 (cc c309 (cc c64 (cc c253 (cc c279 (cc c36 (cc c147 (cc c7 (cc c145 (cc c969 (cc c26 (cc c42 (cc c256 (cc c487 (cc c221 (cc c18 (cc c190 (cc c1000 (cc c124 (cc c742 (cc c3 (cc c140 (cc c697 (cc c292 (cc c850 (cc c493 (cc c447 cn))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1014 : certSat p [113,62,204,102,168,136,248] :=
    rup _ (cc c846 (cc c1004 (cc c220 (cc c247 (cc c256 (cc c26 (cc c36 (cc c143 (cc c147 (cc c249 (cc c7 (cc c682 (cc c608 (cc c340 (cc c438 (cc c1010 (cc c73 (cc c840 (cc c238 (cc c32 cn)))))))))))))))))))) (by decide)
  have c1015 : certSat p [259,126,102,187,22] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c152 (cc c292 (cc c298 (cc c340 (cc c118 (cc c7 (cc c147 (cc c36 (cc c253 (cc c64 (cc c278 (cc c309 (cc c116 (cc c339 (cc c875 (cc c63 (cc c257 (cc c963 (cc c233 (cc c532 (cc c1011 (cc c49 cn))))))))))))))))))))))))) (by decide)
  have c1016 : certSat p [170,126,102,204,72,258,248,230,132,136,62,168] :=
    rup _ (cc c846 (cc c1004 (cc c73 (cc c1014 (cc c608 (cc c313 (cc c325 (cc c930 (cc c40 (cc c375 (cc c185 (cc c246 (cc c928 (cc c17 (cc c562 (cc c36 (cc c49 (cc c275 (cc c181 (cc c359 (cc c452 (cc c253 (cc c52 (cc c127 (cc c282 (cc c558 (cc c101 (cc c269 (cc c914 (cc c933 (cc c149 (cc c233 (cc c317 (cc c439 (cc c445 (cc c328 (cc c221 (cc c956 (cc c676 (cc c231 cn)))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1017 : certSat p [126,14,187,102] :=
    rup _ (cc c215 (cc c320 (cc c329 (cc c1013 (cc c56 (cc c58 (cc c194 (cc c287 (cc c290 (cc c1014 (cc c969 (cc c1015 (cc c1016 (cc c237 (cc c324 (cc c565 (cc c566 (cc c979 (cc c938 (cc c958 (cc c90 (cc c231 cn)))))))))))))))))))))) (by decide)
  have c1018 : certSat p [93,258,22,204] :=
    rup _ (cc c846 (cc c228 (cc c231 (cc c857 (cc c90 (cc c26 (cc c226 cn))))))) (by decide)
  have c1019 : certSat p [171,178,102,234,204,22,128,116,120,258,72,244] :=
    rup _ (cc c846 (cc c312 (cc c324 (cc c1018 (cc c104 (cc c941 (cc c199 (cc c940 (cc c944 (cc c25 (cc c210 (cc c76 (cc c259 (cc c514 (cc c44 (cc c80 (cc c267 (cc c945 (cc c857 (cc c26 (cc c922 (cc c111 (cc c291 (cc c500 (cc c951 (cc c98 cn)))))))))))))))))))))))))) (by decide)
  have c1020 : certSat p [140,233,72,116,234,178,204,83,22,258] :=
    rup _ (cc c942 (cc c1018 (cc c227 (cc c941 (cc c29 (cc c922 (cc c208 (cc c111 (cc c25 (cc c500 (cc c210 (cc c44 (cc c76 (cc c259 cn)))))))))))))) (by decide)
  have c1021 : certSat p [233,83,178,234,116,204,72,22,258,14] :=
    rup _ (cc c139 (cc c1018 (cc c1020 (cc c3 (cc c941 (cc c296 (cc c140 (cc c500 (cc c108 (cc c44 (cc c175 (cc c259 (cc c559 (cc c76 (cc c214 (cc c210 (cc c25 cn))))))))))))))))) (by decide)
  have c1022 : certSat p [137,36,22,258,204] :=
    rup _ (cc c58 (cc c291 (cc c993 cn))) (by decide)
  have c1023 : certSat p [123,116,234,72,22,258,14,204,168,102,128,120,216,162,252] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c51 (cc c123 (cc c188 (cc c249 (cc c1018 (cc c118 (cc c1000 (cc c503 (cc c802 (cc c69 (cc c309 (cc c319 (cc c116 (cc c339 (cc c875 (cc c63 (cc c303 (cc c95 (cc c328 (cc c941 (cc c1019 (cc c940 (cc c1022 (cc c73 (cc c313 (cc c930 (cc c562 (cc c98 (cc c139 (cc c1021 (cc c3 (cc c26 (cc c140 (cc c857 (cc c296 (cc c108 (cc c500 (cc c175 (cc c44 (cc c559 (cc c259 (cc c214 (cc c76 (cc c25 (cc c210 cn))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1024 : certSat p [116,162,102,128,14,120,168,204,22,234,72,216,258,252] :=
    rup _ (cc c1023 (cc c48 (cc c952 (cc c124 (cc c189 (cc c847 (cc c928 (cc c954 (cc c313 (cc c181 (cc c73 (cc c428 (cc c324 (cc c288 (cc c566 cn))))))))))))))) (by decide)
  have c1025 : certSat p [162,258,204,102,22,120,252,234,128,14,168,72,216] :=
    rup _ (cc c714 (cc c1004 (cc c1024 (cc c269 (cc c272 (cc c101 (cc c112 (cc c130 (cc c345 (cc c116 (cc c309 (cc c64 (cc c253 (cc c307 (cc c36 (cc c69 (cc c249 (cc c318 (cc c48 (cc c952 (cc c189 (cc c847 (cc c954 (cc c978 cn)))))))))))))))))))))))) (by decide)
  have c1026 : certSat p [258,22,187,102,14] :=
    rup _ (cc c846 (cc c1004 (cc c215 (cc c320 (cc c329 (cc c332 (cc c1017 (cc c1018 (cc c53 (cc c274 (cc c280 (cc c283 (cc c1025 (cc c233 (cc c565 (cc c625 (cc c699 (cc c324 (cc c191 (cc c439 (cc c791 (cc c328 (cc c940 cn))))))))))))))))))))))) (by decide)
  have c1027 : certSat p [22,14,102,187] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c215 (cc c320 (cc c329 (cc c1017 (cc c1026 (cc c118 (cc c274 (cc c280 (cc c283 (cc c152 (cc c292 (cc c298 (cc c340 (cc c497 (cc c7 (cc c33 (cc c233 (cc c147 (cc c150 (cc c36 (cc c69 (cc c250 (cc c253 (cc c319 (cc c48 (cc c64 (cc c104 (cc c188 (cc c309 (cc c200 (cc c324 (cc c116 (cc c73 (cc c339 (cc c345 (cc c313 (cc c875 (cc c112 (cc c930 (cc c63 (cc c272 (cc c375 (cc c799 (cc c17 (cc c328 (cc c359 (cc c139 (cc c288 (cc c3 (cc c55 (cc c140 (cc c290 (cc c108 (cc c175 (cc c468 (cc c941 (cc c500 (cc c559 (cc c44 (cc c214 (cc c259 (cc c25 (cc c76 (cc c210 cn))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1028 : certSat p [116,36,187,14,102] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c320 (cc c329 (cc c1017 (cc c1027 (cc c118 (cc c274 (cc c283 (cc c10 (cc c148 (cc c151 (cc c969 (cc c36 (cc c249 (cc c252 (cc c48 (cc c64 (cc c124 (cc c310 (cc c116 (cc c338 (cc c344 (cc c723 (cc c112 (cc c63 (cc c273 (cc c304 (cc c44 (cc c740 (cc c178 (cc c89 (cc c136 (cc c1009 (cc c3 (cc c605 (cc c233 (cc c140 (cc c69 (cc c108 (cc c1007 (cc c291 (cc c194 (cc c1014 cn))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1029 : certSat p [259,230,113,166,97] :=
    rup _ (cc c340 (cc c256 (cc c840 (cc c487 (cc c850 cn))))) (by decide)
  have c1030 : certSat p [230,117,23,102,36,97] :=
    rup _ (cc c714 (cc c1004 (cc c266 (cc c10 (cc c148 (cc c151 (cc c969 (cc c233 (cc c36 (cc c186 (cc c1029 (cc c747 (cc c249 (cc c977 (cc c310 (cc c966 (cc c116 cn))))))))))))))))) (by decide)
  have c1031 : certSat p [36,14,187,102] :=
    rup _ (cc c846 (cc c1004 (cc c1017 (cc c1027 (cc c1028 (cc c274 (cc c280 (cc c283 (cc c148 (cc c179 (cc c266 (cc c269 (cc c699 (cc c101 (cc c1030 (cc c130 (cc c99 (cc c835 (cc c742 (cc c57 (cc c292 (cc c605 (cc c608 cn))))))))))))))))))))))) (by decide)
  have c1032 : certSat p [94,220,187,37] :=
    rup _ (cc c215 (cc c661 (cc c213 (cc c263 (cc c388 (cc c548 cn)))))) (by decide)
  have c1033 : certSat p [14,187,102] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c320 (cc c329 (cc c1027 (cc c1031 (cc c118 (cc c145 (cc c148 (cc c154 (cc c969 (cc c173 (cc c26 (cc c36 (cc c221 (cc c252 (cc c64 (cc c310 (cc c116 (cc c338 (cc c723 (cc c63 (cc c304 (cc c1032 (cc c229 (cc c59 (cc c296 (cc c960 (cc c58 (cc c194 (cc c1014 cn))))))))))))))))))))))))))))))))) (by decide)
  have c1034 : certSat p [93,198,15,204] :=
    rup _ (cc c846 (cc c231 (cc c477 (cc c90 (cc c221 (cc c226 (cc c26 cn))))))) (by decide)
  have c1035 : certSat p [113,22,102,204] :=
    rup _ (cc c247 (cc c952 (cc c36 (cc c249 cn)))) (by decide)
  have c1036 : certSat p [147,37,72,92,98] :=
    rup _ (cc c257 (cc c799 (cc c941 (cc c328 cn)))) (by decide)
  have c1037 : certSat p [22,37,200,230,248,158,102,20,165] :=
    rup _ (cc c846 (cc c1004 (cc c7 (cc c318 (cc c549 (cc c152 (cc c184 (cc c797 (cc c852 cn))))))))) (by decide)
  have c1038 : certSat p [37,97,102,72,204,15] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c164 (cc c170 (cc c33 (cc c233 (cc c4 (cc c135 (cc c138 (cc c141 (cc c118 (cc c1034 (cc c599 (cc c29 (cc c1036 (cc c291 (cc c232 (cc c63 (cc c90 (cc c875 (cc c315 (cc c339 (cc c116 (cc c309 (cc c64 (cc c253 (cc c307 (cc c36 (cc c69 (cc c147 (cc c1037 (cc c608 (cc c969 (cc c1029 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c1039 : certSat p [113,259,204,230,102,97] :=
    rup _ (cc c1035 (cc c1029 (cc c151 cn))) (by decide)
  have c1040 : certSat p [259,97,187,102] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c152 (cc c292 (cc c298 (cc c340 (cc c33 (cc c233 (cc c215 (cc c329 (cc c1033 (cc c118 (cc c4 (cc c135 (cc c138 (cc c1038 (cc c1039 (cc c969 (cc c7 (cc c1015 (cc c147 (cc c150 (cc c53 (cc c283 (cc c36 (cc c69 (cc c253 (cc c319 (cc c64 (cc c104 (cc c309 (cc c200 (cc c324 (cc c116 (cc c373 (cc c339 (cc c345 (cc c875 (cc c112 (cc c63 (cc c272 (cc c799 (cc c44 (cc c328 (cc c259 (cc c357 (cc c76 (cc c214 (cc c210 (cc c25 cn))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1041 : certSat p [167,36,12,72,230,204,168,102,98,258] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c71 (cc c151 (cc c307 (cc c319 (cc c118 (cc c1022 (cc c64 (cc c252 (cc c278 (cc c309 (cc c36 (cc c116 (cc c250 (cc c339 (cc c875 (cc c63 (cc c257 (cc c799 (cc c955 (cc c328 (cc c274 (cc c280 (cc c48 (cc c1019 (cc c188 (cc c73 (cc c313 (cc c930 (cc c562 (cc c98 (cc c358 (cc c80 (cc c214 (cc c25 (cc c514 (cc c210 (cc c76 cn)))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1042 : certSat p [22,258,230,248,102,204,165,36] :=
    rup _ (cc c846 (cc c1004 (cc c1035 (cc c318 (cc c1022 (cc c503 (cc c549 (cc c566 (cc c249 (cc c930 (cc c954 (cc c68 (cc c192 (cc c951 (cc c98 cn))))))))))))))) (by decide)
  have c1043 : certSat p [97,187,102] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c33 (cc c34 (cc c233 (cc c236 (cc c215 (cc c329 (cc c1033 (cc c1040 (cc c4 (cc c135 (cc c138 (cc c141 (cc c1038 (cc c1041 (cc c69 (cc c306 (cc c1042 (cc c64 (cc c148 (cc c608 (cc c969 (cc c310 (cc c36 (cc c57 (cc c195 (cc c291 (cc c186 (cc c116 (cc c249 (cc c452 (cc c108 (cc c966 (cc c855 (cc c199 (cc c828 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c1044 : certSat p [23,248,230,102,168,96] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c148 (cc c969 (cc c118 (cc c625 (cc c655 (cc c36 (cc c256 (cc c283 (cc c252 (cc c64 (cc c310 (cc c116 (cc c243 (cc c338 (cc c32 (cc c723 (cc c238 (cc c63 (cc c73 (cc c258 (cc c324 (cc c44 (cc c985 (cc c317 (cc c104 (cc c487 (cc c201 (cc c850 (cc c452 (cc c608 (cc c57 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c1045 : certSat p [137,12,200,22,258,204] :=
    rup _ (cc c291 (cc c1022 (cc c599 cn))) (by decide)
  have c1046 : certSat p [37,187,96,200,136,230,258,92] :=
    rup _ (cc c346 (cc c846 (cc c1004 (cc c164 (cc c170 (cc c118 (cc c655 (cc c29 (cc c86 (cc c208 (cc c267 (cc c610 (cc c44 (cc c439 (cc c257 (cc c304 (cc c63 cn))))))))))))))))) (by decide)
  have c1047 : certSat p [170,12,36,230,136,96,92,112,187] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c320 (cc c329 (cc c439 (cc c73 (cc c96 (cc c241 (cc c328 (cc c313 (cc c32 (cc c473 (cc c930 (cc c243 (cc c533 (cc c40 (cc c116 (cc c185 (cc c255 (cc c310 (cc c562 (cc c66 (cc c64 (cc c98 (cc c196 (cc c278 (cc c192 (cc c920 (cc c557 cn)))))))))))))))))))))))))))))) (by decide)
  have c1048 : certSat p [187,102] :=
    rup _ (cc c846 (cc c1004 (cc c215 (cc c320 (cc c329 (cc c1033 (cc c1043 (cc c4 (cc c135 (cc c138 (cc c141 (cc c625 (cc c1044 (cc c283 (cc c1035 (cc c1015 (cc c1018 (cc c1045 (cc c1046 (cc c1047 (cc c75 (cc c237 (cc c312 (cc c324 (cc c1041 (cc c609 cn)))))))))))))))))))))))))) (by decide)
  have c1049 : certSat p [171,204,96,230,22,258,112,136] :=
    rup _ (cc c846 (cc c1004 (cc c567 (cc c679 (cc c198 (cc c930 cn)))))) (by decide)
  have c1050 : certSat p [161,170,36,136,258,230,22,102,96] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c198 (cc c313 (cc c316 (cc c1048 (cc c118 (cc c613 (cc c625 (cc c181 (cc c199 (cc c566 (cc c283 (cc c318 (cc c622 (cc c36 (cc c253 (cc c64 (cc c278 (cc c309 (cc c116 (cc c339 (cc c875 (cc c63 (cc c257 (cc c586 (cc c900 (cc c399 (cc c149 cn))))))))))))))))))))))))))))))) (by decide)
  have c1051 : certSat p [204,22,102,230,136,92,258,36,96] :=
    rup _ (cc c1035 (cc c1048 (cc c1049 (cc c1050 (cc c465 (cc c930 (cc c90 (cc c40 (cc c456 (cc c185 (cc c255 (cc c562 (cc c66 (cc c98 (cc c196 (cc c192 (cc c777 (cc c17 (cc c914 (cc c187 cn)))))))))))))))))))) (by decide)
  have c1052 : certSat p [22,96,102,92,258,136,36,230] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1048 (cc c1051 (cc c118 (cc c655 (cc c92 (cc c230 (cc c29 (cc c166 (cc c208 (cc c12 (cc c171 (cc c610 (cc c1050 (cc c619 (cc c36 (cc c253 (cc c64 (cc c309 (cc c116 (cc c339 (cc c875 (cc c63 (cc c257 (cc c44 (cc c571 (cc c267 (cc c86 cn))))))))))))))))))))))))))))))) (by decide)
  have c1053 : certSat p [96,92,36,136,230,258,102] :=
    rup _ (cc c846 (cc c1052 (cc c10 (cc c145 (cc c151 (cc c608 (cc c969 (cc c26 (cc c643 (cc c109 (cc c296 (cc c256 (cc c221 (cc c566 (cc c589 (cc c59 (cc c546 (cc c605 (cc c550 (cc c266 cn)))))))))))))))))))) (by decide)
  have c1054 : certSat p [23,208,258,118,36,102,230,97,136] :=
    rup _ (cc c846 (cc c1048 (cc c1030 (cc c608 (cc c44 (cc c109 (cc c262 (cc c856 cn)))))))) (by decide)
  have c1055 : certSat p [171,97,136,258,102,36,230] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c237 (cc c312 (cc c321 (cc c324 (cc c1043 (cc c118 (cc c566 (cc c82 (cc c331 (cc c334 (cc c799 (cc c63 (cc c258 (cc c875 (cc c1054 (cc c339 (cc c116 (cc c309 (cc c64 (cc c307 (cc c606 (cc c184 (cc c254 (cc c855 (cc c66 (cc c589 (cc c198 (cc c638 (cc c20 cn))))))))))))))))))))))))))))))))) (by decide)
  have c1056 : certSat p [60,160,136,120,258,170,102,116,244,123] :=
    rup _ (cc c1048 (cc c188 (cc c737 (cc c41 (cc c914 (cc c562 cn)))))) (by decide)
  have c1057 : certSat p [92,230,36,136,258,102] :=
    rup _ (cc c714 (cc c1004 (cc c1048 (cc c1053 (cc c34 (cc c233 (cc c236 (cc c1055 (cc c73 (cc c761 (cc c764 (cc c874 (cc c313 (cc c96 (cc c328 (cc c116 (cc c473 (cc c310 (cc c64 (cc c915 (cc c252 (cc c274 (cc c36 (cc c250 (cc c48 (cc c188 (cc c1056 (cc c21 (cc c181 (cc c17 (cc c367 (cc c375 (cc c930 (cc c92 (cc c353 (cc c571 (cc c398 (cc c423 (cc c136 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1058 : certSat p [61,250,140,258,136] :=
    rup _ (cc c21 (cc c193 (cc c566 (cc c55 (cc c107 (cc c290 (cc c629 (cc c108 cn)))))))) (by decide)
  have c1059 : certSat p [109,116,102,230,258,36,136] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c42 (cc c184 (cc c218 (cc c1048 (cc c1057 (cc c969 (cc c26 (cc c165 (cc c228 (cc c1018 (cc c226 (cc c12 (cc c942 (cc c175 (cc c295 (cc c1058 (cc c108 (cc c589 (cc c590 (cc c605 (cc c638 (cc c64 (cc c87 (cc c20 (cc c310 (cc c423 (cc c183 (cc c198 (cc c116 (cc c517 (cc c971 (cc c70 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c1060 : certSat p [160,116,258,102,36,230,136] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c1048 (cc c1057 (cc c1059 (cc c165 (cc c228 (cc c231 (cc c371 (cc c12 (cc c676 (cc c90 (cc c1018 (cc c175 (cc c221 (cc c331 (cc c148 (cc c1058 (cc c82 (cc c36 (cc c547 (cc c321 (cc c252 (cc c34 (cc c64 (cc c874 (cc c310 (cc c116 cn))))))))))))))))))))))))))))) (by decide)
  have c1061 : certSat p [161,230,258,102,36,136] :=
    rup _ (cc c846 (cc c1004 (cc c256 (cc c313 (cc c1057 (cc c969 (cc c165 (cc c228 (cc c12 (cc c175 (cc c1058 (cc c613 (cc c236 (cc c1055 (cc c73 cn))))))))))))))) (by decide)
  have c1062 : certSat p [230,36,258,102,136] :=
    rup _ (cc c1048 (cc c1057 (cc c1061 (cc c1060 (cc c263 (cc c597 (cc c479 cn))))))) (by decide)
  have c1063 : certSat p [117,162,231,36,102] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c179 (cc c257 (cc c263 (cc c266 (cc c269 (cc c1048 (cc c118 (cc c597 (cc c1003 (cc c63 (cc c479 (cc c274 (cc c280 (cc c875 (cc c369 (cc c101 (cc c339 (cc c986 (cc c130 (cc c116 (cc c847 (cc c309 (cc c249 (cc c64 (cc c36 (cc c253 cn))))))))))))))))))))))))))))) (by decide)
  have c1064 : certSat p [269,116,60,258,160,102,136,98,162] :=
    rup _ (cc c346 (cc c1004 (cc c310 (cc c339 (cc c1048 (cc c118 (cc c64 (cc c963 (cc c875 (cc c252 (cc c306 (cc c274 (cc c63 (cc c36 (cc c69 (cc c799 (cc c250 (cc c319 (cc c334 (cc c48 (cc c82 (cc c1056 (cc c321 cn))))))))))))))))))))))) (by decide)
  have c1065 : certSat p [113,22,102] :=
    rup _ (cc c846 (cc c42 (cc c256 (cc c1035 (cc c371 cn))))) (by decide)
  have c1066 : certSat p [171,252,102,231,36,22,258] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c237 (cc c321 (cc c324 (cc c1048 (cc c126 (cc c191 (cc c1065 (cc c118 (cc c565 (cc c82 (cc c1063 (cc c334 (cc c802 (cc c799 (cc c309 (cc c63 (cc c116 (cc c875 (cc c339 cn)))))))))))))))))))))) (by decide)
  have c1067 : certSat p [116,170,258,22,228,60,120,102,56,134,252,8] :=
    rup _ (cc c846 (cc c1004 (cc c1048 (cc c1065 (cc c670 (cc c40 (cc c914 (cc c107 (cc c319 (cc c606 cn)))))))))) (by decide)
  have c1068 : certSat p [127,22,36,102,258,231,60] :=
    rup _ (cc c1004 (cc c274 (cc c283 (cc c99 (cc c126 (cc c191 (cc c287 (cc c1066 (cc c1067 (cc c699 (cc c1063 (cc c233 cn)))))))))))) (by decide)
  have c1069 : certSat p [243,112,258,102,60,231] :=
    rup _ (cc c846 (cc c107 (cc c200 (cc c324 (cc c1048 (cc c99 (cc c287 (cc c770 (cc c20 (cc c184 (cc c187 (cc c198 (cc c40 (cc c465 (cc c914 (cc c693 cn)))))))))))))))) (by decide)
  have c1070 : certSat p [22,231,258,102,36,60] :=
    rup _ (cc c846 (cc c1004 (cc c1048 (cc c1065 (cc c1068 (cc c1069 (cc c565 (cc c1003 (cc c864 (cc c915 (cc c307 (cc c606 (cc c184 (cc c254 (cc c892 cn))))))))))))))) (by decide)
  have c1071 : certSat p [36,258,136,102] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1048 (cc c1062 (cc c118 (cc c191 (cc c287 (cc c55 (cc c193 (cc c289 (cc c1070 (cc c10 (cc c148 (cc c151 (cc c154 (cc c608 (cc c969 (cc c36 (cc c643 (cc c960 (cc c174 (cc c256 (cc c1000 (cc c252 (cc c12 (cc c124 (cc c64 (cc c166 (cc c310 (cc c738 (cc c116 (cc c338 (cc c723 (cc c63 (cc c258 (cc c304 (cc c44 (cc c262 (cc c856 (cc c93 (cc c331 (cc c642 (cc c82 (cc c761 (cc c321 cn))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1072 : certSat p [116,60,102,171,258,180,246] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1048 (cc c237 (cc c312 (cc c321 (cc c324 (cc c118 (cc c82 (cc c331 (cc c334 (cc c856 (cc c799 (cc c565 (cc c63 (cc c864 (cc c875 (cc c53 (cc c339 (cc c116 (cc c309 (cc c64 (cc c253 (cc c307 (cc c36 (cc c606 (cc c246 (cc c254 (cc c66 (cc c406 (cc c198 (cc c20 cn)))))))))))))))))))))))))))))))))) (by decide)
  have c1073 : certSat p [171,258,102,136] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c237 (cc c321 (cc c324 (cc c1048 (cc c1071 (cc c118 (cc c566 (cc c82 (cc c167 (cc c170 (cc c173 (cc c331 (cc c334 (cc c1072 (cc c799 (cc c266 (cc c269 (cc c63 (cc c86 (cc c875 (cc c136 (cc c339 (cc c698 (cc c116 (cc c565 (cc c1065 (cc c309 (cc c992 (cc c64 (cc c274 (cc c280 (cc c253 (cc c307 (cc c101 (cc c36 (cc c606 (cc c130 (cc c249 (cc c184 (cc c48 (cc c847 (cc c189 (cc c971 cn))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1074 : certSat p [117,208,170,102] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c257 (cc c1048 (cc c118 (cc c63 (cc c304 (cc c875 (cc c761 (cc c339 (cc c699 (cc c116 (cc c283 (cc c309 (cc c1003 (cc c64 (cc c70 (cc c253 (cc c622 (cc c36 cn)))))))))))))))))))))) (by decide)
  have c1075 : certSat p [163,116,246,170,198,258,109,22] :=
    rup _ (cc c846 (cc c1004 (cc c149 (cc c233 (cc c184 (cc c218 (cc c245 (cc c565 (cc c7 (cc c685 (cc c26 (cc c1048 (cc c770 (cc c113 (cc c226 (cc c888 cn)))))))))))))))) (by decide)
  have c1076 : certSat p [243,208,258,116,54,102,246,162] :=
    rup _ (cc c1004 (cc c200 (cc c318 (cc c770 (cc c1048 (cc c69 (cc c591 cn))))))) (by decide)
  have c1077 : certSat p [253,116,54,136,102,156,162,112,258] :=
    rup _ (cc c113 (cc c283 (cc c1071 (cc c1073 (cc c170 (cc c173 (cc c892 (cc c589 (cc c889 cn))))))))) (by decide)
  have c1078 : certSat p [109,22,258,136] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c42 (cc c184 (cc c218 (cc c245 (cc c254 (cc c26 (cc c1048 (cc c1071 (cc c1073 (cc c226 (cc c170 (cc c173 (cc c1074 (cc c1075 (cc c1076 (cc c1077 (cc c566 (cc c685 (cc c33 (cc c34 (cc c236 (cc c874 (cc c73 (cc c116 (cc c313 (cc c1064 cn))))))))))))))))))))))))))))) (by decide)
  have c1079 : certSat p [162,158,136,258,102,56,124,154] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1048 (cc c1071 (cc c1073 (cc c118 (cc c64 (cc c306 (cc c309 (cc c69 (cc c116 (cc c319 (cc c339 (cc c875 (cc c63 (cc c257 (cc c915 (cc c274 (cc c283 (cc c48 (cc c791 (cc c236 (cc c73 (cc c313 (cc c66 (cc c1056 (cc c196 cn)))))))))))))))))))))))))))) (by decide)
  have c1080 : certSat p [22,258,102,136] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1048 (cc c1065 (cc c1071 (cc c1073 (cc c1078 (cc c118 (cc c170 (cc c173 (cc c40 (cc c185 (cc c246 (cc c255 (cc c36 (cc c250 (cc c253 (cc c64 (cc c1079 (cc c278 (cc c309 (cc c233 (cc c565 (cc c116 (cc c107 (cc c339 (cc c875 (cc c63 (cc c257 (cc c703 (cc c287 (cc c589 (cc c422 (cc c569 (cc c181 (cc c190 (cc c914 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1081 : certSat p [258,136,102] :=
    rup _ (cc c714 (cc c1004 (cc c1048 (cc c1073 (cc c1080 (cc c10 (cc c148 (cc c151 (cc c881 (cc c36 (cc c643 (cc c316 (cc c252 (cc c566 (cc c64 (cc c546 (cc c310 (cc c34 (cc c116 (cc c874 cn)))))))))))))))))))) (by decide)
  have c1082 : certSat p [166,97,259,230,102] :=
    rup _ (cc c233 (cc c152 (cc c1029 (cc c69 (cc c969 (cc c150 (cc c7 cn))))))) (by decide)
  have c1083 : certSat p [97,62,230,102,248,259] :=
    rup _ (cc c846 (cc c1004 (cc c236 (cc c1043 (cc c152 (cc c292 (cc c298 (cc c340 (cc c1082 (cc c151 (cc c307 (cc c319 (cc c7 (cc c1065 (cc c64 (cc c104 (cc c147 (cc c278 (cc c324 (cc c36 (cc c73 (cc c761 (cc c250 (cc c313 (cc c96 (cc c328 (cc c465 (cc c473 (cc c871 (cc c90 (cc c873 (cc c880 (cc c230 (cc c552 (cc c419 (cc c426 (cc c863 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c1084 : certSat p [153,138,240,18,132,96,114] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c278 (cc c309 (cc c118 (cc c116 (cc c339 (cc c875 (cc c63 (cc c257 (cc c44 (cc c434 (cc c264 cn)))))))))))))) (by decide)
  have c1085 : certSat p [136,102] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1081 (cc c118 (cc c152 (cc c292 (cc c298 (cc c340 (cc c55 (cc c194 (cc c287 (cc c290 (cc c1083 (cc c655 (cc c1084 (cc c64 (cc c253 (cc c279 (cc c310 (cc c36 (cc c116 (cc c147 (cc c338 (cc c7 (cc c723 (cc c1044 (cc c63 (cc c74 (cc c258 (cc c481 cn))))))))))))))))))))))))))))))) (by decide)
  have c1086 : certSat p [240,113,132,64,96,138,118,130,18] :=
    rup _ (cc c846 (cc c1004 (cc c486 (cc c488 (cc c493 (cc c487 (cc c496 (cc c452 cn)))))))) (by decide)
  have c1087 : certSat p [23,130,102,96,118] :=
    rup _ (cc c846 (cc c9 (cc c145 (cc c151 (cc c969 (cc c1048 (cc c1085 (cc c26 (cc c186 (cc c256 (cc c57 (cc c58 (cc c195 (cc c291 (cc c221 (cc c1086 (cc c105 (cc c199 (cc c340 (cc c545 (cc c20 (cc c642 (cc c678 (cc c541 (cc c182 (cc c93 (cc c59 (cc c1000 (cc c425 (cc c124 (cc c164 (cc c496 cn)))))))))))))))))))))))))))))))) (by decide)
  have c1088 : certSat p [231,162,102,149,96,258,109,112,122] :=
    rup _ (cc c1004 (cc c191 (cc c287 (cc c847 (cc c687 (cc c130 (cc c274 (cc c814 (cc c1002 cn))))))))) (by decide)
  have c1089 : certSat p [267,96,102] :=
    rup _ (cc c346 (cc c846 (cc c1004 (cc c309 (cc c338 (cc c1085 (cc c118 (cc c64 (cc c723 (cc c253 (cc c279 (cc c63 (cc c36 (cc c258 (cc c147 (cc c246 (cc c249 (cc c1087 (cc c7 (cc c1065 (cc c149 (cc c152 (cc c40 (cc c1088 (cc c601 (cc c655 (cc c283 (cc c44 (cc c979 cn))))))))))))))))))))))))))))) (by decide)
  have c1090 : certSat p [230,96,102] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1048 (cc c1085 (cc c1089 (cc c118 (cc c625 (cc c655 (cc c57 (cc c195 (cc c294 (cc c116 (cc c283 (cc c452 (cc c310 (cc c339 (cc c64 (cc c875 (cc c252 (cc c278 (cc c63 (cc c36 (cc c257 (cc c148 (cc c44 (cc c910 (cc c264 (cc c149 (cc c317 (cc c7 (cc c434 (cc c153 (cc c298 (cc c114 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c1091 : certSat p [163,114,153,132,22,262] :=
    rup _ (cc c149 (cc c233 (cc c317 (cc c7 (cc c1084 (cc c153 (cc c298 (cc c114 cn)))))))) (by decide)
  have c1092 : certSat p [114,96,102] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1048 (cc c1085 (cc c1089 (cc c118 (cc c57 (cc c58 (cc c195 (cc c291 (cc c294 (cc c116 (cc c244 (cc c310 (cc c339 (cc c32 (cc c64 (cc c875 (cc c237 (cc c252 (cc c63 (cc c36 (cc c257 (cc c148 (cc c247 (cc c44 (cc c1091 (cc c264 (cc c915 (cc c283 (cc c497 (cc c685 (cc c669 (cc c678 (cc c672 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c1093 : certSat p [96,102] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c1085 (cc c1089 (cc c1090 (cc c1092 (cc c58 (cc c291 (cc c116 (cc c138 (cc c45 (cc c265 (cc c271 (cc c244 (cc c497 (cc c685 (cc c686 (cc c32 (cc c681 (cc c3 (cc c237 (cc c140 (cc c712 cn)))))))))))))))))))))))) (by decide)
  have c1094 : certSat p [22,108,116,258,180,102] :=
    rup _ (cc c846 (cc c1004 (cc c1048 (cc c1080 (cc c1093 (cc c549 (cc c57 (cc c58 (cc c195 (cc c291 (cc c233 (cc c669 (cc c678 (cc c853 (cc c69 (cc c857 (cc c295 (cc c319 (cc c26 (cc c104 (cc c226 (cc c199 (cc c20 (cc c1072 (cc c726 (cc c882 cn)))))))))))))))))))))))))) (by decide)
  have c1095 : certSat p [23,116,258,102,180] :=
    rup _ (cc c714 (cc c1004 (cc c10 (cc c148 (cc c154 (cc c969 (cc c1048 (cc c1093 (cc c114 (cc c186 (cc c256 (cc c34 (cc c233 (cc c299 (cc c747 (cc c310 (cc c116 (cc c874 (cc c312 (cc c321 (cc c66 (cc c82 (cc c196 (cc c331 (cc c1072 (cc c641 (cc c863 (cc c138 cn)))))))))))))))))))))))))))) (by decide)
  have c1096 : certSat p [171,116,258,102,118,180] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c237 (cc c321 (cc c324 (cc c1048 (cc c1073 (cc c1093 (cc c44 (cc c1095 (cc c118 (cc c82 (cc c57 (cc c58 (cc c195 (cc c291 (cc c233 (cc c265 (cc c271 (cc c1065 (cc c1094 (cc c334 (cc c853 (cc c864 (cc c41 (cc c184 (cc c254 (cc c799 (cc c295 (cc c53 (cc c63 (cc c1072 (cc c875 (cc c21 (cc c199 (cc c339 (cc c104 (cc c116 (cc c319 (cc c309 (cc c344 (cc c64 (cc c803 (cc c253 (cc c592 (cc c577 cn))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1097 : certSat p [115,258,102] :=
    rup _ (cc c45 (cc c46 (cc c262 (cc c1081 (cc c1093 (cc c1095 (cc c1096 (cc c58 (cc c195 (cc c34 (cc c233 (cc c1094 (cc c669 (cc c764 (cc c254 (cc c765 cn)))))))))))))))) (by decide)
  have c1098 : certSat p [170,258,186,162,137,168,100] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c58 (cc c291 (cc c294 (cc c73 (cc c764 (cc c874 (cc c678 (cc c114 (cc c313 (cc c895 (cc c116 (cc c153 (cc c465 (cc c254 (cc c310 (cc c676 (cc c747 (cc c857 (cc c148 cn)))))))))))))))))))))) (by decide)
  have c1099 : certSat p [22,258,102] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1048 (cc c1065 (cc c1080 (cc c1093 (cc c1097 (cc c118 (cc c58 (cc c195 (cc c33 (cc c34 (cc c233 (cc c236 (cc c669 (cc c1098 (cc c321 (cc c82 (cc c334 (cc c799 (cc c63 (cc c258 (cc c875 (cc c44 (cc c339 (cc c269 (cc c992 (cc c116 (cc c53 (cc c280 (cc c309 (cc c101 (cc c64 (cc c130 (cc c253 (cc c307 (cc c36 (cc c606 (cc c246 (cc c249 (cc c254 (cc c847 (cc c406 (cc c978 (cc c20 cn))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1100 : certSat p [258,102] :=
    rup _ (cc c346 (cc c846 (cc c1048 (cc c1081 (cc c1093 (cc c1097 (cc c1099 (cc c118 (cc c57 (cc c58 (cc c195 (cc c291 (cc c33 (cc c34 (cc c233 (cc c236 (cc c145 (cc c148 (cc c969 (cc c678 (cc c1098 (cc c26 (cc c186 (cc c256 (cc c312 (cc c321 (cc c221 (cc c66 (cc c82 (cc c59 (cc c196 (cc c331 (cc c334 (cc c20 (cc c425 (cc c799 (cc c182 (cc c164 (cc c63 (cc c17 (cc c258 (cc c187 (cc c452 (cc c44 (cc c835 cn))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1101 : certSat p [117,113,231,208,120,102] :=
    rup _ (cc c179 (cc c266 (cc c986 cn))) (by decide)
  have c1102 : certSat p [23,102] :=
    rup _ (cc c151 (cc c969 (cc c1048 (cc c1085 (cc c1093 (cc c1100 (cc c291 (cc c34 (cc c233 (cc c298 (cc c340 (cc c1029 (cc c828 (cc c138 (cc c321 (cc c487 (cc c82 (cc c187 (cc c331 (cc c1101 (cc c880 (cc c894 (cc c862 cn))))))))))))))))))))))) (by decide)
  have c1103 : certSat p [102] :=
    rup _ (cc c346 (cc c714 (cc c1048 (cc c1085 (cc c1093 (cc c1100 (cc c1102 (cc c118 (cc c57 (cc c288 (cc c291 (cc c233 (cc c152 (cc c298 (cc c340 (cc c1065 (cc c987 (cc c7 (cc c116 (cc c147 (cc c150 (cc c339 (cc c36 (cc c69 (cc c875 (cc c250 (cc c319 (cc c63 (cc c104 (cc c257 (cc c200 (cc c324 (cc c359 (cc c867 (cc c868 (cc c108 (cc c871 (cc c1083 (cc c863 (cc c138 cn)))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1104 : certSat p [167,158,64,116,132,240,138] :=
    rup _ (cc c1004 (cc c1103 (cc c307 (cc c319 (cc c146 (cc c248 (cc c64 (cc c104 (cc c278 (cc c200 (cc c324 (cc c532 (cc c20 (cc c236 (cc c196 (cc c73 (cc c66 (cc c313 cn)))))))))))))))))) (by decide)
  have c1105 : certSat p [96,259,116,8] :=
    rup _ (cc c1004 (cc c1103 (cc c152 (cc c292 (cc c298 (cc c340 (cc c497 (cc c248 (cc c113 (cc c283 (cc c532 (cc c749 (cc c275 (cc c48 cn)))))))))))))) (by decide)
  have c1106 : certSat p [170,132,56,232,240,168,100,162] :=
    rup _ (cc c1103 (cc c73 (cc c245 (cc c313 (cc c402 (cc c359 (cc c375 (cc c17 cn)))))))) (by decide)
  have c1107 : certSat p [186,208,250,138,180,116,14] :=
    rup _ (cc c862 (cc c863 cn)) (by decide)
  have c1108 : certSat p [246,40,132,138,116,208,198,112,54,250] :=
    rup _ (cc c846 (cc c108 (cc c174 (cc c296 (cc c12 (cc c59 (cc c164 (cc c425 cn)))))))) (by decide)
  have c1109 : certSat p [208,112,116,14,132,138,198,220,54,250,180] :=
    rup _ (cc c548 (cc c1107 (cc c388 (cc c665 (cc c169 (cc c1108 (cc c140 (cc c173 (cc c3 (cc c398 (cc c136 cn))))))))))) (by decide)
  have c1110 : certSat p [209,250,14,220,116,188] :=
    rup _ (cc c232 (cc c331 (cc c82 (cc c1032 (cc c740 (cc c89 (cc c136 (cc c3 (cc c605 (cc c140 (cc c108 cn))))))))))) (by decide)
  have c1111 : certSat p [247,220,116,187,14] :=
    rup _ (cc c140 (cc c173 (cc c3 (cc c740 (cc c136 cn))))) (by decide)
  have c1112 : certSat p [259,116,134,14,56,232,8] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c115 (cc c292 (cc c298 (cc c340 (cc c1105 (cc c118 (cc c38 (cc c55 (cc c34 (cc c233 (cc c236 (cc c195 (cc c291 (cc c1106 (cc c312 (cc c321 (cc c1104 (cc c69 (cc c150 (cc c747 (cc c310 (cc c116 (cc c338 (cc c723 (cc c63 (cc c258 (cc c304 (cc c44 (cc c548 (cc c1110 (cc c262 (cc c1107 (cc c388 (cc c1111 (cc c665 (cc c108 (cc c960 (cc c169 (cc c174 (cc c59 (cc c12 (cc c425 (cc c164 cn)))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1113 : certSat p [208,72,37,162,98,258,246,16,200,204] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c90 (cc c118 (cc c698 (cc c37 (cc c231 (cc c503 (cc c1036 (cc c69 (cc c63 (cc c307 (cc c875 (cc c64 (cc c339 (cc c309 (cc c116 cn)))))))))))))))))))) (by decide)
  have c1114 : certSat p [187,16,258,37,98,246,162,200] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c215 (cc c329 (cc c164 (cc c118 (cc c38 (cc c1113 (cc c232 (cc c29 (cc c1032 (cc c1018 (cc c304 (cc c10 (cc c63 (cc c747 (cc c723 (cc c310 (cc c338 (cc c116 cn)))))))))))))))))))))) (by decide)
  have c1115 : certSat p [155,186,258,246,16,200,100,162] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c307 (cc c310 (cc c37 (cc c69 (cc c116 (cc c503 (cc c874 (cc c698 (cc c321 (cc c331 (cc c82 cn))))))))))))))) (by decide)
  have c1116 : certSat p [203,168,258,98,162,246,100,37] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c89 (cc c136 (cc c164 (cc c118 (cc c38 (cc c245 (cc c1114 (cc c1115 (cc c64 (cc c747 (cc c309 (cc c10 (cc c116 (cc c339 (cc c875 (cc c63 (cc c799 (cc c334 (cc c82 (cc c321 (cc c330 (cc c73 (cc c313 (cc c371 (cc c90 (cc c1018 (cc c232 (cc c29 cn))))))))))))))))))))))))))))))))) (by decide)
  have c1117 : certSat p [209,22,258,90] :=
    rup _ (cc c92 (cc c232 (cc c1018 (cc c29 cn)))) (by decide)
  have c1118 : certSat p [189,208,168] :=
    rup _ (cc c846 (cc c1103 (cc c321 (cc c330 (cc c245 (cc c73 (cc c90 (cc c313 (cc c371 cn))))))))) (by decide)
  have c1119 : certSat p [22,37,258,98,168,162] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c164 (cc c170 (cc c173 (cc c118 (cc c37 (cc c1117 (cc c503 (cc c1118 (cc c69 (cc c235 (cc c307 (cc c1116 (cc c64 (cc c86 (cc c309 (cc c266 (cc c116 (cc c339 (cc c875 (cc c63 (cc c799 (cc c328 (cc c334 (cc c82 (cc c215 (cc c329 (cc c941 (cc c1018 cn)))))))))))))))))))))))))))))))) (by decide)
  have c1120 : certSat p [37,116,14,134,56,258] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c164 (cc c173 (cc c118 (cc c38 (cc c245 (cc c707 (cc c33 (cc c233 (cc c236 (cc c239 (cc c1119 (cc c10 (cc c145 (cc c154 (cc c747 (cc c26 (cc c960 (cc c310 (cc c221 (cc c116 (cc c59 (cc c338 (cc c297 (cc c425 (cc c723 (cc c63 (cc c304 (cc c95 (cc c1110 (cc c333 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c1121 : certSat p [189,198,36,138,134,204,56,160,116,258,220] :=
    rup _ (cc c846 (cc c83 (cc c321 (cc c930 (cc c761 (cc c711 cn)))))) (by decide)
  have c1122 : certSat p [155,209,14,116,258,134,56] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c307 (cc c310 (cc c92 (cc c226 (cc c316 (cc c331 (cc c1120 (cc c118 (cc c37 (cc c116 (cc c26 (cc c338 (cc c221 (cc c723 (cc c63 (cc c258 (cc c304 (cc c44 (cc c265 (cc c1121 (cc c82 (cc c1110 (cc c740 (cc c111 (cc c291 (cc c1009 (cc c608 (cc c233 (cc c503 (cc c69 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c1123 : certSat p [22,72,116,204,231,178] :=
    rup _ (cc c100 (cc c126 (cc c138 (cc c191 (cc c287 (cc c1112 (cc c1018 (cc c1120 (cc c940 cn))))))))) (by decide)
  have c1124 : certSat p [23,160,116,138,258,154] :=
    rup _ (cc c714 (cc c1004 (cc c1103 (cc c9 (cc c10 (cc c151 (cc c64 (cc c248 (cc c756 (cc c643 (cc c278 (cc c309 (cc c233 (cc c317 (cc c116 (cc c532 (cc c244 (cc c193 (cc c32 (cc c546 (cc c237 cn))))))))))))))))))))) (by decide)
  have c1125 : certSat p [209,116,231] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c92 (cc c226 (cc c316 (cc c100 (cc c126 (cc c138 (cc c191 (cc c287 (cc c118 (cc c26 (cc c1112 (cc c221 (cc c1120 (cc c1122 (cc c64 (cc c1124 (cc c309 (cc c1018 (cc c1117 (cc c116 (cc c939 (cc c206 (cc c339 (cc c369 (cc c940 (cc c875 (cc c332 (cc c328 (cc c63 (cc c95 (cc c303 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c1126 : certSat p [187,218,116,231,22] :=
    rup _ (cc c215 (cc c329 (cc c332 (cc c1123 (cc c95 (cc c328 cn)))))) (by decide)
  have c1127 : certSat p [99,198,231,116,246] :=
    rup _ (cc c846 (cc c1004 (cc c1103 (cc c33 (cc c237 (cc c126 (cc c191 (cc c287 (cc c245 (cc c1105 (cc c707 (cc c712 (cc c713 cn))))))))))))) (by decide)
  have c1128 : certSat p [147,92,22,231] :=
    rup _ (cc c714 (cc c257 (cc c303 (cc c723 (cc c138 (cc c1125 (cc c1126 (cc c338 (cc c571 (cc c894 (cc c116 (cc c1127 (cc c244 (cc c799 (cc c32 (cc c334 (cc c236 (cc c82 (cc c1118 cn))))))))))))))))))) (by decide)
  have c1129 : certSat p [149,22,116,231] :=
    rup _ (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c258 (cc c875 (cc c100 (cc c126 (cc c138 (cc c191 (cc c287 (cc c37 (cc c146 (cc c245 (cc c44 (cc c339 (cc c1112 (cc c503 (cc c7 (cc c265 (cc c116 (cc c1120 (cc c153 (cc c309 (cc c114 (cc c64 (cc c294 (cc c307 (cc c55 (cc c69 (cc c606 (cc c289 (cc c233 (cc c324 (cc c712 (cc c713 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c1130 : certSat p [22,116,231] :=
    rup _ (cc c346 (cc c846 (cc c1004 (cc c1103 (cc c100 (cc c126 (cc c138 (cc c191 (cc c287 (cc c1125 (cc c1129 (cc c118 (cc c245 (cc c1112 (cc c63 (cc c1120 (cc c303 (cc c1128 (cc c1126 (cc c165 (cc c228 (cc c12 (cc c857 (cc c175 (cc c681 (cc c33 (cc c236 (cc c799 (cc c1118 (cc c334 (cc c82 cn))))))))))))))))))))))))))))))) (by decide)
  have c1131 : certSat p [221,116,92,23,258,188] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c241 (cc c304 (cc c334 (cc c10 (cc c145 (cc c148 (cc c118 (cc c82 (cc c26 (cc c63 (cc c320 (cc c221 (cc c723 (cc c338 (cc c116 (cc c310 (cc c747 (cc c1124 (cc c233 (cc c313 (cc c32 (cc c73 (cc c237 cn))))))))))))))))))))))))))) (by decide)
  have c1132 : certSat p [186,208,116,258,23,14] :=
    rup _ (cc c846 (cc c145 (cc c894 (cc c26 (cc c856 (cc c221 (cc c880 cn))))))) (by decide)
  have c1133 : certSat p [116,231] :=
    rup _ (cc c846 (cc c100 (cc c126 (cc c138 (cc c191 (cc c287 (cc c1125 (cc c1130 (cc c1112 (cc c145 (cc c154 (cc c1120 (cc c1132 (cc c26 (cc c114 (cc c83 (cc c329 (cc c221 (cc c299 (cc c90 (cc c59 (cc c231 (cc c229 (cc c1131 (cc c740 (cc c1111 (cc c739 cn))))))))))))))))))))))))))) (by decide)
  have c1134 : certSat p [11,130,236] :=
    rup _ (cc c1103 (cc c124 (cc c130 (cc c248 (cc c101 (cc c48 (cc c280 (cc c275 (cc c52 cn))))))))) (by decide)
  have c1135 : certSat p [23,187,16,246,220,200,134] :=
    rup _ (cc c846 (cc c145 (cc c154 (cc c26 (cc c960 (cc c221 (cc c59 (cc c229 (cc c660 (cc c1032 cn)))))))))) (by decide)
  have c1136 : certSat p [187,231] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c99 (cc c138 (cc c287 (cc c1133 (cc c118 (cc c37 (cc c146 (cc c245 (cc c47 (cc c179 (cc c257 (cc c263 (cc c266 (cc c269 (cc c63 (cc c304 (cc c875 (cc c339 (cc c116 (cc c309 (cc c64 (cc c279 (cc c307 (cc c1134 (cc c742 (cc c3 (cc c140 (cc c1135 (cc c503 (cc c69 (cc c233 (cc c317 (cc c697 (cc c292 (cc c298 (cc c447 (cc c493 cn)))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1137 : certSat p [132,138,96,240,231] :=
    rup _ (cc c1004 (cc c1103 (cc c1133 (cc c38 (cc c146 (cc c248 (cc c45 (cc c47 (cc c835 (cc c1084 (cc c493 (cc c64 (cc c279 cn))))))))))))) (by decide)
  have c1138 : certSat p [258,22,134,117,246,56,16,186] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c257 (cc c118 (cc c245 (cc c63 (cc c875 (cc c339 (cc c116 (cc c309 (cc c64 (cc c307 (cc c606 (cc c324 (cc c669 (cc c693 (cc c198 (cc c465 cn))))))))))))))))))))) (by decide)
  have c1139 : certSat p [22,231] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c99 (cc c138 (cc c191 (cc c287 (cc c1130 (cc c1136 (cc c118 (cc c37 (cc c179 (cc c257 (cc c269 (cc c503 (cc c63 (cc c875 (cc c339 (cc c116 (cc c309 (cc c64 (cc c279 (cc c307 (cc c1134 (cc c69 (cc c742 (cc c233 (cc c317 (cc c3 (cc c140 (cc c1138 (cc c292 (cc c298 (cc c1137 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c1140 : certSat p [231] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c99 (cc c100 (cc c126 (cc c138 (cc c191 (cc c287 (cc c1133 (cc c1136 (cc c1139 (cc c118 (cc c146 (cc c245 (cc c47 (cc c179 (cc c257 (cc c266 (cc c269 (cc c145 (cc c151 (cc c154 (cc c63 (cc c26 (cc c304 (cc c875 (cc c221 (cc c339 (cc c116 (cc c309 (cc c64 (cc c279 (cc c1134 (cc c742 (cc c3 (cc c140 (cc c960 (cc c59 (cc c229 (cc c660 (cc c164 (cc c29 (cc c425 (cc c231 (cc c331 (cc c82 (cc c321 (cc c761 (cc c545 (cc c694 (cc c485 (cc c292 cn))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1141 : certSat p [97,259,10,166,220,186] :=
    rup _ (cc c846 (cc c1103 (cc c1140 (cc c152 (cc c292 (cc c340 (cc c761 (cc c248 (cc c1029 (cc c324 (cc c104 (cc c201 (cc c452 (cc c367 (cc c424 (cc c48 cn)))))))))))))))) (by decide)
  have c1142 : certSat p [259,186,118,130,10,166,220] :=
    rup _ (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c152 (cc c292 (cc c298 (cc c340 (cc c1141 (cc c248 (cc c481 (cc c497 (cc c324 (cc c283 (cc c104 (cc c52 (cc c201 (cc c275 (cc c452 (cc c1086 (cc c48 (cc c424 cn)))))))))))))))))))))) (by decide)
  have c1143 : certSat p [132,54,186,117] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c47 (cc c257 (cc c269 (cc c118 (cc c146 (cc c248 (cc c63 (cc c304 (cc c875 (cc c339 (cc c116 (cc c309 (cc c64 (cc c279 (cc c307 (cc c595 (cc c1134 (cc c48 (cc c1142 (cc c189 (cc c424 (cc c17 (cc c43 (cc c220 (cc c256 (cc c182 (cc c26 (cc c221 (cc c982 (cc c364 (cc c438 (cc c538 (cc c199 (cc c55 (cc c20 (cc c195 cn)))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1144 : certSat p [241,65,138,186,117,246,16] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1140 (cc c106 (cc c317 (cc c340 (cc c195 (cc c257 (cc c266 (cc c597 (cc c118 (cc c63 (cc c875 (cc c339 (cc c116 (cc c309 (cc c64 (cc c1115 (cc c34 (cc c887 (cc c610 cn))))))))))))))))))))))) (by decide)
  have c1145 : certSat p [54,186,117] :=
    rup _ (cc c846 (cc c1103 (cc c1140 (cc c1143 (cc c146 (cc c245 (cc c248 (cc c56 (cc c57 (cc c193 (cc c286 (cc c289 (cc c292 (cc c98 (cc c589 (cc c127 (cc c638 (cc c367 (cc c20 (cc c48 (cc c198 (cc c201 (cc c424 (cc c220 (cc c26 (cc c221 (cc c1144 (cc c104 (cc c438 (cc c693 (cc c465 cn))))))))))))))))))))))))))))))) (by decide)
  have c1146 : certSat p [170,186,117] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c47 (cc c257 (cc c266 (cc c597 (cc c1145 (cc c118 (cc c245 (cc c181 (cc c190 (cc c63 (cc c98 (cc c304 (cc c875 (cc c127 (cc c288 (cc c761 (cc c339 (cc c116 (cc c309 (cc c874 (cc c64 (cc c235 (cc c279 (cc c1142 (cc c611 (cc c624 (cc c613 (cc c369 (cc c371 (cc c465 (cc c90 cn))))))))))))))))))))))))))))))))))))) (by decide)
  have c1147 : certSat p [186,117] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c47 (cc c257 (cc c266 (cc c1145 (cc c1146 (cc c118 (cc c245 (cc c190 (cc c321 (cc c324 (cc c63 (cc c98 (cc c82 (cc c304 (cc c875 (cc c127 (cc c139 (cc c288 (cc c331 (cc c339 (cc c116 (cc c309 (cc c64 (cc c279 (cc c307 (cc c1142 (cc c606 (cc c608 (cc c698 (cc c109 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c1148 : certSat p [16,258,171,10,23,200,36,187,220] :=
    rup _ (cc c846 (cc c1103 (cc c1140 (cc c9 (cc c154 (cc c605 (cc c248 (cc c114 (cc c608 (cc c293 (cc c299 (cc c57 (cc c195 (cc c1135 (cc c452 (cc c367 (cc c48 (cc c189 (cc c424 (cc c641 (cc c487 (cc c199 cn)))))))))))))))))))))) (by decide)
  have c1149 : certSat p [258,171,10,50,200,187,220,182,166] :=
    rup _ (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c324 (cc c215 (cc c146 (cc c245 (cc c248 (cc c606 (cc c145 (cc c154 (cc c26 (cc c114 (cc c221 (cc c293 (cc c299 (cc c59 (cc c229 (cc c661 (cc c1148 (cc c742 (cc c190 (cc c286 (cc c367 (cc c55 (cc c48 (cc c195 (cc c189 (cc c424 (cc c17 (cc c487 (cc c182 (cc c199 (cc c20 cn))))))))))))))))))))))))))))))))))) (by decide)
  have c1150 : certSat p [171,10,50,200,187,220,182,166] :=
    rup _ (cc c846 (cc c1103 (cc c1140 (cc c324 (cc c1149 (cc c146 (cc c248 (cc c292 (cc c340 (cc c104 (cc c201 (cc c452 (cc c367 (cc c487 (cc c48 (cc c424 cn)))))))))))))))) (by decide)
  have c1151 : certSat p [125,112,117] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c124 (cc c179 (cc c257 (cc c263 (cc c266 (cc c1147 (cc c118 (cc c37 (cc c146 (cc c332 (cc c63 (cc c424 (cc c304 (cc c875 (cc c190 (cc c95 (cc c339 (cc c98 (cc c742 (cc c240 (cc c116 (cc c288 (cc c309 (cc c64 (cc c307 (cc c1150 (cc c439 (cc c233 (cc c840 (cc c69 (cc c340 (cc c503 (cc c608 (cc c109 (cc c605 (cc c1114 cn)))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1152 : certSat p [123,117] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1140 (cc c249 (cc c275 (cc c179 (cc c257 (cc c263 (cc c266 (cc c269 (cc c1147 (cc c118 (cc c332 (cc c63 (cc c304 (cc c875 (cc c95 (cc c339 (cc c240 (cc c116 (cc c309 (cc c64 (cc c279 (cc c307 (cc c52 (cc c595 (cc c1134 (cc c283 (cc c190 (cc c1150 (cc c625 (cc c98 (cc c742 (cc c233 (cc c840 (cc c288 (cc c69 (cc c340 (cc c503 (cc c608 (cc c109 (cc c605 (cc c1114 cn))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1153 : certSat p [117] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c179 (cc c257 (cc c263 (cc c266 (cc c1147 (cc c1152 (cc c118 (cc c37 (cc c248 (cc c215 (cc c320 (cc c63 (cc c48 (cc c304 (cc c875 (cc c124 (cc c1151 (cc c339 (cc c43 (cc c220 (cc c116 (cc c26 (cc c309 (cc c221 (cc c64 (cc c307 (cc c1150 (cc c73 (cc c439 (cc c325 (cc c233 (cc c840 (cc c1029 (cc c69 (cc c199 (cc c503 (cc c154 (cc c114 (cc c299 (cc c59 (cc c229 (cc c661 (cc c744 cn))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1154 : certSat p [234,40,248,170,160,240,92,233,138,36] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c12 (cc c500 (cc c118 (cc c245 (cc c559 (cc c171 (cc c44 (cc c214 (cc c259 (cc c655 (cc c33 (cc c840 (cc c307 (cc c64 (cc c309 (cc c116 (cc c339 (cc c875 (cc c63 (cc c799 (cc c328 (cc c76 (cc c210 (cc c25 (cc c206 (cc c215 (cc c469 cn))))))))))))))))))))))))))))))))) (by decide)
  have c1155 : certSat p [235,10] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1153 (cc c102 (cc c280 (cc c118 (cc c248 (cc c814 (cc c558 (cc c63 (cc c278 (cc c723 (cc c64 (cc c338 (cc c310 (cc c116 cn)))))))))))))))))) (by decide)
  have c1156 : certSat p [205,190,168] :=
    rup _ (cc c92 (cc c329 (cc c1118 (cc c82 cn)))) (by decide)
  have c1157 : certSat p [119,248,10,36] :=
    rup _ (cc c1140 (cc c270 (cc c1155 (cc c101 (cc c500 (cc c129 (cc c98 (cc c0 (cc c125 cn))))))))) (by decide)
  have c1158 : certSat p [186,36,10,22,258,168,190] :=
    rup _ (cc c846 (cc c1140 (cc c1153 (cc c82 (cc c1156 (cc c1118 (cc c1018 (cc c226 (cc c369 (cc c26 (cc c214 (cc c857 (cc c296 (cc c1157 (cc c44 (cc c357 (cc c471 (cc c171 (cc c140 (cc c12 (cc c108 (cc c175 cn)))))))))))))))))))))) (by decide)
  have c1159 : certSat p [115,36,258,22,10,92,72,178] :=
    rup _ (cc c1004 (cc c1140 (cc c1153 (cc c259 (cc c262 (cc c655 (cc c76 (cc c236 (cc c210 (cc c327 (cc c25 (cc c352 (cc c214 (cc c1156 (cc c78 (cc c537 (cc c168 (cc c56 (cc c12 (cc c993 (cc c175 cn))))))))))))))))))))) (by decide)
  have c1160 : certSat p [221,122,258] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c304 (cc c328 (cc c334 (cc c118 (cc c248 (cc c63 (cc c48 (cc c723 (cc c124 (cc c276 (cc c338 (cc c116 (cc c310 (cc c64 (cc c278 (cc c52 (cc c283 (cc c787 (cc c593 (cc c10 (cc c33 (cc c233 (cc c236 (cc c1119 (cc c1156 (cc c1158 (cc c1018 (cc c215 (cc c1159 (cc c44 (cc c1157 (cc c111 (cc c290 (cc c993 cn))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1161 : certSat p [249,36,258,220,92] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1140 (cc c1153 (cc c141 (cc c174 (cc c296 (cc c118 (cc c548 (cc c12 (cc c166 (cc c169 (cc c172 (cc c29 (cc c665 (cc c740 (cc c206 (cc c227 (cc c25 (cc c942 (cc c217 (cc c1132 (cc c82 (cc c316 (cc c321 (cc c1124 (cc c761 (cc c310 (cc c655 (cc c116 (cc c44 (cc c243 (cc c258 (cc c799 (cc c63 cn)))))))))))))))))))))))))))))))))))) (by decide)
  have c1162 : certSat p [36,92,258,220,125] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1161 (cc c124 (cc c189 (cc c250 (cc c118 (cc c37 (cc c146 (cc c1157 (cc c44 (cc c178 (cc c271 (cc c655 (cc c33 (cc c34 (cc c233 (cc c799 (cc c63 (cc c875 (cc c339 (cc c116 (cc c309 (cc c64 (cc c307 (cc c69 (cc c503 (cc c154 (cc c608 (cc c114 (cc c57 (cc c195 (cc c540 (cc c299 (cc c452 (cc c641 (cc c424 (cc c199 (cc c487 (cc c828 cn))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1163 : certSat p [23,142,258] :=
    rup _ (cc c846 (cc c145 (cc c154 (cc c26 (cc c114 (cc c221 (cc c299 (cc c59 cn)))))))) (by decide)
  have c1164 : certSat p [97,37,22,258] :=
    rup _ (cc c33 (cc c233 (cc c236 (cc c1119 cn)))) (by decide)
  have c1165 : certSat p [92,122,258] :=
    rup _ (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1160 (cc c146 (cc c248 (cc c48 (cc c1162 (cc c164 (cc c170 (cc c173 (cc c29 (cc c229 (cc c1163 (cc c7 (cc c1164 (cc c153 (cc c593 (cc c114 (cc c113 (cc c283 (cc c294 (cc c773 (cc c589 cn)))))))))))))))))))))))))) (by decide)
  have c1166 : certSat p [22,220,258,93] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c30 (cc c228 (cc c1018 (cc c118 (cc c37 (cc c146 (cc c245 (cc c1117 (cc c942 (cc c329 (cc c503 (cc c7 (cc c371 (cc c295 (cc c153 (cc c198 (cc c313 (cc c114 (cc c294 (cc c586 (cc c33 (cc c233 (cc c799 (cc c69 (cc c63 (cc c307 (cc c875 (cc c64 (cc c339 (cc c309 (cc c116 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c1167 : certSat p [122,258] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1140 (cc c1153 (cc c1160 (cc c1165 (cc c118 (cc c548 (cc c30 (cc c207 (cc c1166 (cc c388 (cc c1163 (cc c61 (cc c425 (cc c316 (cc c331 (cc c1124 (cc c82 (cc c310 (cc c321 (cc c116 (cc c761 (cc c243 (cc c655 (cc c799 (cc c44 (cc c63 (cc c258 cn))))))))))))))))))))))))))))))) (by decide)
  have c1168 : certSat p [93,155,134,258,143,198,204] :=
    rup _ (cc c846 (cc c1153 (cc c30 (cc c1167 (cc c1034 (cc c425 (cc c188 (cc c1122 cn)))))))) (by decide)
  have c1169 : certSat p [149,23,258] :=
    rup _ (cc c846 (cc c1004 (cc c1140 (cc c1153 (cc c258 (cc c304 (cc c10 (cc c145 (cc c148 (cc c154 (cc c1163 (cc c1167 (cc c44 (cc c548 (cc c26 (cc c114 (cc c229 (cc c297 (cc c265 (cc c655 (cc c224 (cc c293 (cc c233 (cc c239 (cc c747 (cc c95 (cc c1168 (cc c327 (cc c29 (cc c76 (cc c164 (cc c206 (cc c211 (cc c1161 (cc c25 (cc c108 (cc c608 (cc c665 (cc c289 (cc c195 (cc c398 (cc c452 (cc c136 (cc c367 (cc c423 cn))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1170 : certSat p [23,258] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c10 (cc c148 (cc c151 (cc c1163 (cc c1167 (cc c1169 (cc c118 (cc c245 (cc c643 (cc c62 (cc c229 (cc c188 (cc c63 (cc c723 (cc c338 (cc c116 (cc c244 (cc c310 (cc c747 (cc c233 (cc c32 (cc c655 (cc c237 (cc c44 (cc c675 (cc c264 cn)))))))))))))))))))))))))))))))) (by decide)
  have c1171 : certSat p [91,208,170,258,119] :=
    rup _ (cc c346 (cc c1103 (cc c1140 (cc c30 (cc c164 (cc c227 (cc c230 (cc c1167 (cc c1170 (cc c258 (cc c261 (cc c264 (cc c118 (cc c245 (cc c188 (cc c942 (cc c1022 (cc c63 (cc c296 (cc c303 (cc c1157 (cc c353 (cc c127 (cc c320 (cc c98 (cc c73 (cc c562 (cc c313 cn)))))))))))))))))))))))))))) (by decide)
  have c1172 : certSat p [11,208,92,218,184,178,170,136,56] :=
    rup _ (cc c1103 (cc c1140 (cc c1153 (cc c127 (cc c245 (cc c98 (cc c286 (cc c562 (cc c55 (cc c313 (cc c290 (cc c73 (cc c529 (cc c320 (cc c353 cn))))))))))))))) (by decide)
  have c1173 : certSat p [208,92,96,258] :=
    rup _ (cc c346 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1165 (cc c1170 (cc c118 (cc c146 (cc c245 (cc c655 (cc c123 (cc c188 (cc c7 (cc c679 (cc c44 (cc c153 (cc c180 (cc c258 (cc c261 (cc c264 (cc c267 (cc c1171 (cc c114 (cc c63 (cc c29 (cc c294 (cc c303 (cc c166 (cc c1172 (cc c0 (cc c367 (cc c119 (cc c125 (cc c181 (cc c16 (cc c98 (cc c613 (cc c132 (cc c139 (cc c371 (cc c3 (cc c560 (cc c134 (cc c12 (cc c86 (cc c171 cn)))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1174 : certSat p [92,96,258] :=
    rup _ (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1165 (cc c1170 (cc c1173 (cc c245 (cc c655 (cc c188 (cc c92 (cc c226 (cc c316 (cc c1117 (cc c44 (cc c26 (cc c164 (cc c857 (cc c1022 (cc c296 (cc c562 (cc c1157 (cc c98 (cc c127 cn))))))))))))))))))))))))) (by decide)
  have c1175 : certSat p [96,258] :=
    rup _ (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1170 (cc c1174 (cc c146 (cc c245 (cc c30 (cc c228 (cc c1018 (cc c7 (cc c1117 (cc c942 (cc c329 (cc c371 (cc c153 (cc c295 (cc c198 (cc c313 (cc c114 (cc c586 (cc c294 cn)))))))))))))))))))))))) (by decide)
  have c1176 : certSat p [161,258] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c198 (cc c313 (cc c316 (cc c1167 (cc c1170 (cc c1175 (cc c118 (cc c37 (cc c146 (cc c248 (cc c275 (cc c33 (cc c233 (cc c236 (cc c1164 (cc c503 (cc c7 (cc c73 (cc c1118 (cc c69 (cc c153 (cc c324 (cc c307 (cc c114 (cc c854 (cc c64 (cc c294 (cc c309 (cc c55 (cc c116 (cc c286 (cc c339 (cc c98 (cc c875 (cc c127 (cc c63 (cc c558 (cc c799 (cc c328 (cc c334 (cc c82 (cc c1156 (cc c215 (cc c993 (cc c1018 (cc c111 (cc c1159 (cc c500 (cc c44 cn))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1177 : certSat p [258] :=
    rup _ (cc c346 (cc c714 (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1167 (cc c1170 (cc c1175 (cc c1176 (cc c118 (cc c37 (cc c245 (cc c248 (cc c188 (cc c275 (cc c33 (cc c233 (cc c236 (cc c1164 (cc c503 (cc c371 (cc c69 (cc c1018 (cc c1022 (cc c307 (cc c562 (cc c64 (cc c98 (cc c309 (cc c127 (cc c116 (cc c558 (cc c339 (cc c875 (cc c63 (cc c799 (cc c328 (cc c334 (cc c1158 (cc c215 (cc c1159 (cc c44 (cc c500 (cc c111 (cc c290 (cc c993 cn)))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1178 : certSat p [233,248,36,170,160,92] :=
    rup _ (cc c1140 (cc c1153 (cc c1177 (cc c127 (cc c292 (cc c298 (cc c340 (cc c1155 (cc c1157 (cc c1154 (cc c44 (cc c169 (cc c537 cn))))))))))))) (by decide)
  have c1179 : certSat p [136,92,36,160] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1177 (cc c118 (cc c146 (cc c245 (cc c248 (cc c292 (cc c298 (cc c340 (cc c55 (cc c194 (cc c290 (cc c438 (cc c1178 (cc c98 (cc c359 (cc c125 (cc c137 (cc c562 (cc c188 (cc c48 (cc c124 (cc c276 (cc c0 (cc c1157 (cc c129 (cc c44 (cc c478 (cc c259 (cc c471 (cc c33 (cc c840 (cc c214 (cc c307 (cc c480 (cc c64 (cc c215 (cc c309 (cc c25 (cc c116 (cc c210 (cc c339 (cc c76 (cc c875 (cc c328 (cc c63 (cc c799 cn)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1180 : certSat p [170,174,36,234,232,97,160] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1177 (cc c33 (cc c34 (cc c233 (cc c236 (cc c118 (cc c38 (cc c146 (cc c248 (cc c98 (cc c292 (cc c298 (cc c340 (cc c125 (cc c137 (cc c402 (cc c828 (cc c1106 (cc c307 (cc c188 (cc c64 (cc c48 (cc c278 (cc c309 (cc c276 (cc c116 (cc c647 (cc c339 (cc c214 (cc c372 (cc c875 (cc c215 (cc c63 (cc c25 (cc c799 (cc c210 (cc c328 (cc c76 cn)))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1181 : certSat p [115,134,232,54,160,36] :=
    rup _ (cc c846 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1177 (cc c259 (cc c265 (cc c268 (cc c146 (cc c248 (cc c655 (cc c340 (cc c1180 (cc c438 (cc c487 (cc c182 (cc c424 (cc c48 (cc c123 (cc c367 (cc c1112 (cc c423 (cc c6 cn)))))))))))))))))))))))) (by decide)
  have c1182 : certSat p [137,36,160] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1177 (cc c57 (cc c58 (cc c195 (cc c288 (cc c118 (cc c146 (cc c298 (cc c340 (cc c452 (cc c98 (cc c1181 (cc c137 (cc c44 (cc c258 (cc c261 (cc c264 (cc c63 (cc c303 (cc c723 (cc c338 (cc c116 (cc c310 (cc c64 (cc c278 (cc c306 (cc c1084 (cc c233 (cc c69 (cc c1104 (cc c197 (cc c312 (cc c362 cn))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1183 : certSat p [97,36,160] :=
    rup _ (cc c1004 (cc c1103 (cc c1153 (cc c1177 (cc c34 (cc c233 (cc c1182 (cc c146 (cc c248 (cc c292 (cc c298 (cc c340 (cc c1179 (cc c55 (cc c165 (cc c194 (cc c290 (cc c12 (cc c438 (cc c169 (cc c175 (cc c828 (cc c108 (cc c307 (cc c140 (cc c64 (cc c278 (cc c356 (cc c373 (cc c920 (cc c44 (cc c1180 (cc c259 cn))))))))))))))))))))))))))))))))) (by decide)
  have c1184 : certSat p [96] :=
    rup _ (cc c846 (cc c1004 (cc c1140 (cc c1153 (cc c1177 (cc c625 (cc c1105 (cc c113 (cc c283 (cc c2 (cc c129 (cc c934 (cc c1155 (cc c101 cn)))))))))))))) (by decide)
  have c1185 : certSat p [10,147,238] :=
    rup _ (cc c714 (cc c1004 (cc c1140 (cc c1153 (cc c1177 (cc c1184 (cc c1155 (cc c723 (cc c292 (cc c298 (cc c340 (cc c33 (cc c233 (cc c236 (cc c101 (cc c338 (cc c799 (cc c129 (cc c116 (cc c328 (cc c334 (cc c0 (cc c310 (cc c125 (cc c64 (cc c98 (cc c306 (cc c288 (cc c69 (cc c55 (cc c319 (cc c290 (cc c104 (cc c324 (cc c73 (cc c313 (cc c1183 (cc c14 (cc c164 (cc c468 (cc c29 (cc c941 (cc c232 (cc c215 (cc c1118 (cc c82 cn)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1186 : certSat p [119] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1177 (cc c1184 (cc c258 (cc c270 (cc c118 (cc c248 (cc c292 (cc c298 (cc c340 (cc c34 (cc c233 (cc c236 (cc c63 (cc c723 (cc c1185 (cc c338 (cc c124 (cc c127 (cc c116 (cc c48 (cc c98 (cc c310 (cc c188 (cc c190 (cc c64 (cc c1106 (cc c17 (cc c306 (cc c312 (cc c183 (cc c69 (cc c1104 cn)))))))))))))))))))))))))))))))))))))) (by decide)
  have c1187 : certSat p [11] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1177 (cc c1184 (cc c1186 (cc c2 (cc c121 (cc c124 (cc c127 (cc c118 (cc c38 (cc c245 (cc c248 (cc c292 (cc c298 (cc c340 (cc c34 (cc c233 (cc c236 (cc c44 (cc c98 (cc c48 (cc c178 (cc c262 (cc c265 (cc c190 (cc c188 (cc c275 (cc c16 (cc c423 (cc c17 (cc c1106 (cc c654 (cc c132 (cc c142 (cc c183 (cc c312 (cc c1112 (cc c1104 (cc c58 (cc c69 (cc c562 (cc c150 (cc c316 (cc c747 (cc c1109 (cc c310 (cc c304 (cc c116 (cc c63 (cc c338 (cc c723 cn)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  have c1188 : certSat p [245] :=
    rup _ (cc c846 (cc c1103 (cc c1140 (cc c1177 (cc c1184 (cc c1187 (cc c201 (cc c319 (cc c146 (cc c248 (cc c292 (cc c1029 (cc c452 (cc c367 (cc c424 (cc c48 cn)))))))))))))))) (by decide)
  have c1189 : certSat p [] :=
    rup _ (cc c346 (cc c714 (cc c1004 (cc c1103 (cc c1140 (cc c1153 (cc c1177 (cc c1184 (cc c1186 (cc c1188 (cc c118 (cc c38 (cc c245 (cc c292 (cc c298 (cc c340 (cc c33 (cc c233 (cc c236 (cc c44 (cc c104 (cc c178 (cc c271 (cc c200 (cc c318 (cc c324 (cc c69 (cc c73 (cc c307 (cc c313 (cc c322 (cc c64 (cc c375 (cc c1183 (cc c309 (cc c14 (cc c164 (cc c173 (cc c116 (cc c540 (cc c339 (cc c55 (cc c875 (cc c290 (cc c63 (cc c468 (cc c29 (cc c1036 (cc c232 (cc c215 (cc c1118 (cc c82 cn)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  exact certUnsat c1189
