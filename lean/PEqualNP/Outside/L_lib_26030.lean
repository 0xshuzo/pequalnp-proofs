import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26030

def lt (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def negl (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

theorem lt_negl (a : Nat → Bool) (l : Nat) : lt a (negl l) = !lt a l := by
  unfold lt negl
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [if_pos h, h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h0 : ¬ l % 2 = 0 := by omega
    have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    rw [if_neg h0, h1, h2, h]
    cases a (l / 2) <;> rfl

def prop (S : List (List Nat)) : List Nat → List Nat → Bool
  | _, [] => false
  | fs, h :: hs =>
    match S[h]? with
    | none => false
    | some D =>
      match D.filter (fun l => !(fs.contains l)) with
      | [] => true
      | [u] => prop S (negl u :: fs) hs
      | _ :: _ :: _ => false

theorem prop_sound (a : Nat → Bool) (S : List (List Nat)) (hS : ∀ D ∈ S, ∃ l ∈ D, lt a l = true) :
    ∀ (hs fs : List Nat), (∀ l ∈ fs, lt a l = false) → prop S fs hs = true → False := by
  intro hs
  induction hs with
  | nil => intro fs _ h; simp [prop] at h
  | cons h hs ih =>
    intro fs hfs hp
    unfold prop at hp
    cases hg : S[h]? with
    | none => simp [hg] at hp
    | some D =>
      simp only [hg] at hp
      have hD : D ∈ S := List.mem_of_getElem? hg
      obtain ⟨l, hl, hlt⟩ := hS D hD
      have hlr : l ∈ D.filter (fun l => !(fs.contains l)) := by
        rw [List.mem_filter]
        refine ⟨hl, ?_⟩
        cases hc : fs.contains l
        · rfl
        · exfalso
          have h3 := hfs l (by simpa using hc)
          rw [h3] at hlt
          cases hlt
      split at hp
      · rename_i heq
        rw [heq] at hlr
        cases hlr
      · rename_i u heq
        rw [heq] at hlr
        have hu : l = u := by simpa using hlr
        subst hu
        apply ih (negl l :: fs) _ hp
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx, lt_negl, hlt]
          rfl
        · exact hfs x hx
      · simp at hp

def run (S : List (List Nat)) : List (List Nat × List Nat) → Bool
  | [] => false
  | (C, hs) :: rest => prop S C hs && (C.isEmpty || run (C :: S) rest)

theorem run_sound (a : Nat → Bool) : ∀ (steps : List (List Nat × List Nat)) (S : List (List Nat)),
    (∀ D ∈ S, ∃ l ∈ D, lt a l = true) → run S steps = true → False := by
  intro steps
  induction steps with
  | nil => intro S _ h; simp [run] at h
  | cons st rest ih =>
    obtain ⟨C, hs⟩ := st
    intro S hS h
    simp only [run, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hp, hr⟩ := h
    have hC : ∃ l ∈ C, lt a l = true := by
      apply Classical.byContradiction
      intro hn
      apply prop_sound a S hS hs C _ hp
      intro l hl
      cases hx : lt a l
      · rfl
      · exact absurd ⟨l, hl, hx⟩ hn
    rcases hr with he | hr
    · obtain ⟨l, hl, _⟩ := hC
      cases C with
      | nil => cases hl
      | cons _ _ => simp at he
    · apply ih (C :: S) _ hr
      intro D hD
      rcases List.mem_cons.mp hD with hD | hD
      · rw [hD]
        exact hC
      · exact hS D hD

def naeF (Cl : List (List Nat)) : List (List Nat) := Cl ++ Cl.map (List.map negl)

theorem val_lt (A : Nat → Bool) (x : Nat) : (A (x / 2) != (x % 2 == 1)) = lt A x := by
  unfold lt
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> cases A (x / 2) <;> rfl

theorem bridge (Cl : List (List Nat)) (steps : List (List Nat × List Nat)) (hrun : run (naeF Cl) steps = true) :
    ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < Cl.length → ∃ p : Nat, p < (Cl.getD c []).length ∧ ∃ q : Nat, q < (Cl.getD c []).length ∧
      (A ((Cl.getD c []).getD p 0 / 2) != ((Cl.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cl.getD c []).getD q 0 / 2) != ((Cl.getD c []).getD q 0 % 2 == 1)) := by
  rintro ⟨A, hA⟩
  have key : ∀ d ∈ Cl, (∃ l ∈ d, lt A l = true) ∧ (∃ l ∈ d, lt A l = false) := by
    intro d hd
    obtain ⟨c, hc, hcd⟩ := List.getElem_of_mem hd
    obtain ⟨p, hp, q, hq, hne⟩ := hA c hc
    have e : Cl.getD c [] = d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, hcd]
    rw [e] at hp hq hne
    rw [val_lt, val_lt] at hne
    have mp : d.getD p 0 ∈ d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
      exact List.getElem_mem hp
    have mq : d.getD q 0 ∈ d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
      exact List.getElem_mem hq
    cases h1 : lt A (d.getD p 0) <;> cases h2 : lt A (d.getD q 0) <;> rw [h1, h2] at hne
    · exact absurd rfl hne
    · exact ⟨⟨_, mq, h2⟩, ⟨_, mp, h1⟩⟩
    · exact ⟨⟨_, mp, h1⟩, ⟨_, mq, h2⟩⟩
    · exact absurd rfl hne
  apply run_sound A steps (naeF Cl) _ hrun
  intro D hD
  rcases List.mem_append.mp hD with hD | hD
  · exact (key D hD).1
  · obtain ⟨d, hd, hdD⟩ := List.mem_map.mp hD
    obtain ⟨l, hl, hf⟩ := (key d hd).2
    rw [← hdD]
    exact ⟨negl l, List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [lt_negl, hf]; rfl⟩

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [0, 24, 20], [2, 26, 22], [4, 28, 12], [0, 18, 26], [4, 22, 24], [8, 14, 22], [10, 16, 18], [6, 30, 32], [10, 34, 24], [10, 22, 36], [10, 38, 30], [10, 40, 0], [16, 34, 36], [14, 20, 28], [16, 22, 30], [26, 20, 4], [24, 36, 8], [28, 34, 0], [28, 38, 6], [30, 36, 20], [28, 40, 18], [34, 22, 6], [20, 32, 16]]

def steps : List (List Nat × List Nat) := [([31, 33, 16, 37, 39, 41], [38, 50, 41, 1, 10, 47, 51, 4, 17, 34, 36, 19, 5, 27]),
  ([23, 35, 37, 41], [44, 41, 53, 2, 11, 37, 31, 52, 18]),
  ([35, 37, 39, 41], [45, 0, 20, 52, 1, 28]),
  ([31, 34, 37, 39], [53, 44, 15, 50, 4, 52, 41, 24, 20, 29, 32, 48, 9, 6, 30, 37, 8]),
  ([22, 37, 39, 41], [1, 0, 22, 29, 53, 25, 46, 16, 51, 35, 13, 7, 33, 38, 10, 9, 31]),
  ([37, 39, 41], [2, 0, 45, 17, 52, 40, 6, 54, 26, 11, 36, 22, 24, 34, 39, 15]),
  ([30, 34, 39, 41], [0, 22, 29, 59, 17, 55, 27, 48, 37, 18]),
  ([34, 39, 41], [1, 23, 0, 48, 52, 20]),
  ([22, 39, 41], [0, 2, 21, 47, 50, 49, 28, 12, 26, 36, 61, 19]),
  ([17, 6, 23, 36], [54, 32, 20, 62]),
  ([21, 39, 41], [4, 1, 2, 62, 0, 40, 20, 52, 17, 56, 42, 10]),
  ([39, 41], [5, 3, 2, 63, 1, 0, 34, 52, 12, 21, 47, 62, 28]),
  ([16, 23, 36, 41], [0, 28, 64, 34, 60, 63, 19, 22, 44, 51, 12, 16, 58]),
  ([23, 36, 41], [1, 0, 58, 3, 36, 27, 41, 43, 55, 33, 20, 48, 45, 13]),
  ([18, 0, 11, 22], [17, 21, 60, 22, 53, 39, 35, 42, 58, 23]),
  ([36, 41], [3, 1, 28, 57, 0, 66, 36, 37, 54, 43, 35]),
  ([11, 22, 41], [0, 58, 1, 67, 53, 37, 34, 55, 66, 20]),
  ([22, 41], [1, 5, 0, 31, 67, 20, 68, 39, 34, 55, 43, 60, 46, 38, 23, 51, 44, 22]),
  ([41], [6, 2, 0, 58, 16, 32, 30, 68, 63, 65, 44, 19, 56]),
  ([19, 10, 23], [0, 34, 49, 53, 38, 54, 31, 71, 67, 20, 36, 55]),
  ([23, 37], [1, 60, 0, 30, 44, 63, 65, 32, 34, 67, 69, 21]),
  ([18, 10, 37], [2, 36, 0, 24, 31, 52, 64, 33]),
  ([10, 37], [3, 1, 37, 0, 56, 27, 49, 30, 41, 53]),
  ([16, 37], [0, 2, 41, 73, 64, 49, 61, 48, 45, 62, 71, 27]),
  ([37], [5, 3, 1, 0, 67, 61, 49, 27, 48, 52, 68, 33]),
  ([18, 22], [6, 0, 38, 28, 49, 10, 56, 73, 45, 50, 53]),
  ([22], [1, 39, 0, 63, 42, 44, 65, 67, 46, 34, 54, 48, 74, 59, 30, 28, 70]),
  ([19, 11], [0, 2, 57, 64, 50, 53, 43, 68, 65, 66, 49, 31, 75]),
  ([9, 11], [9, 3, 1, 0, 52, 64, 56, 18, 44, 30, 76, 61, 28, 35, 60]),
  ([11], [4, 2, 1, 0, 49, 68, 64, 45, 74, 52, 60, 29, 36, 61]),
  ([19], [0, 3, 10]),
  ([16], [0, 1, 41]),
  ([28], [1, 13, 56]),
  ([31], [1, 6, 78]),
  ([6], [2, 7, 9, 24]),
  ([38], [1, 5, 49]),
  ([], [1, 0, 3, 85])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26030

theorem PEqualNP.Outside.L_lib_26030 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [0, 24, 20], [2, 26, 22], [4, 28, 12], [0, 18, 26], [4, 22, 24], [8, 14, 22], [10, 16, 18], [6, 30, 32], [10, 34, 24], [10, 22, 36], [10, 38, 30], [10, 40, 0], [16, 34, 36], [14, 20, 28], [16, 22, 30], [26, 20, 4], [24, 36, 8], [28, 34, 0], [28, 38, 6], [30, 36, 20], [28, 40, 18], [34, 22, 6], [20, 32, 16]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26030.bridge PEqualNP.Outside.L_lib_26030.clList PEqualNP.Outside.L_lib_26030.steps PEqualNP.Outside.L_lib_26030.hrun
