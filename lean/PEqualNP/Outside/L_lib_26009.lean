import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26009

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

def clList : List (List Nat) := [[1, 3, 4], [7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 72]]

def steps : List (List Nat × List Nat) := [([45, 47, 49], [19, 53, 21]),
  ([31, 33, 50], [7, 13, 45, 39, 25]),
  ([17, 3, 20], [5, 12]),
  ([13, 27, 20, 50], [45, 26, 42, 49, 58, 3, 0, 53, 64, 47]),
  ([47, 49, 20, 50], [3, 19, 0, 57, 62]),
  ([16, 13, 20, 50], [49, 66, 6, 55, 54, 11, 64, 9, 16, 52, 5, 23, 44, 14]),
  ([9, 30, 17], [30, 55, 7]),
  ([44, 49, 20, 50], [2, 63, 64, 65, 21, 1, 10, 18, 11, 66, 5, 0, 20, 61, 15, 45, 56]),
  ([13, 49, 20, 50], [0, 3, 29, 2, 65, 11, 22, 19, 12, 67, 6, 1, 21, 62, 16, 46, 57]),
  ([17, 4, 20], [12, 22, 20, 33, 2, 13, 15, 68]),
  ([49, 50, 20], [5, 2, 62, 1, 15, 70, 12, 19, 28, 47, 0, 54, 57, 71, 11, 21, 59, 14, 16, 69]),
  ([45, 27, 35], [63, 30, 31, 62]),
  ([16, 20, 50], [1, 56, 6, 73, 13, 62, 61, 29, 18, 57, 71, 16, 23, 59, 12, 30, 21, 72, 17, 0, 70, 68, 63, 32]),
  ([50, 20], [2, 0, 10, 3, 50, 68, 59, 15, 9, 29, 34, 28, 69]),
  ([52, 55], [40, 76, 0]),
  ([55, 58], [43, 0]),
  ([17, 35, 49, 51], [23, 40, 54, 29, 24, 70]),
  ([16, 5, 21], [57, 67, 65, 78, 58, 55, 39, 29, 60]),
  ([14, 13, 51, 21], [57, 64, 73, 18, 0, 25, 28, 42, 56, 66, 30, 59, 61, 40]),
  ([42, 17, 26, 13, 51], [35, 2, 33, 76, 18, 34]),
  ([43, 26, 13], [41, 76, 35]),
  ([13, 21, 51], [2, 44, 63, 0, 1, 61, 3, 68, 21, 39, 30]),
  ([42, 27, 12], [80, 74, 41]),
  ([10, 7, 32], [66, 35]),
  ([7, 32, 16], [0, 85, 25]),
  ([16, 12, 21], [65, 7, 72, 73, 25, 66, 43, 47, 34, 85, 30, 2, 78, 42, 0, 70, 76, 13, 45, 81]),
  ([21, 51], [4, 0, 33, 50, 39, 64, 2, 48, 67, 74, 36, 63, 81, 28, 72]),
  ([53, 54], [52, 90, 0]),
  ([54, 56], [55, 0]),
  ([60, 63], [59, 95, 13, 0]),
  ([63, 66], [62, 0]),
  ([54, 59], [96, 3]),
  ([55, 57], [96, 17]),
  ([61, 62], [62, 100, 1, 0]),
  ([62, 64], [65, 0]),
  ([68, 71], [69, 105, 4, 0]),
  ([71, 73], [108, 0]),
  ([62, 67], [106, 3]),
  ([63, 65], [106, 8]),
  ([69, 70], [72, 110, 1, 0]),
  ([70, 73], [113, 0]),
  ([73], [4, 0]),
  ([70], [0, 77, 2]),
  ([69], [0, 1, 79]),
  ([], [0, 1, 8])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26009

theorem PEqualNP.Outside.L_lib_26009 :
∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 72]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26009.bridge PEqualNP.Outside.L_lib_26009.clList PEqualNP.Outside.L_lib_26009.steps PEqualNP.Outside.L_lib_26009.hrun
