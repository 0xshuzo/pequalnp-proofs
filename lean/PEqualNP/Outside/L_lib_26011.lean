import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26011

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

def clList : List (List Nat) := [[1, 3, 4], [7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 74], [77, 78, 72], [76, 79, 75], [76, 78, 80], [77, 79, 82], [85, 86, 80], [84, 87, 83], [84, 86, 88], [85, 87, 90], [93, 94, 88], [92, 95, 91], [92, 94, 96], [93, 95, 98], [101, 102, 96], [100, 103, 99], [100, 102, 104], [101, 103, 104]]

def steps : List (List Nat × List Nat) := [([45, 47, 49], [19, 69, 21]),
  ([31, 33, 50], [7, 13, 61, 55, 25]),
  ([17, 3, 20], [5, 12]),
  ([13, 27, 20, 50], [61, 26, 58, 65, 74, 3, 0, 69, 80, 63]),
  ([47, 49, 20, 50], [3, 19, 0, 73, 78]),
  ([16, 13, 20, 50], [65, 82, 6, 71, 70, 11, 80, 9, 16, 68, 5, 23, 60, 14]),
  ([9, 30, 17], [30, 71, 7]),
  ([44, 49, 20, 50], [2, 79, 80, 81, 21, 1, 10, 18, 11, 82, 5, 0, 20, 77, 15, 61, 72]),
  ([13, 49, 20, 50], [0, 3, 29, 2, 81, 11, 22, 19, 12, 83, 6, 1, 21, 78, 16, 62, 73]),
  ([17, 4, 20], [12, 22, 20, 33, 2, 13, 15, 84]),
  ([49, 50, 20], [5, 2, 78, 1, 15, 86, 12, 19, 28, 63, 0, 70, 73, 87, 11, 21, 75, 14, 16, 85]),
  ([45, 27, 35], [79, 30, 31, 78]),
  ([16, 20, 50], [1, 72, 6, 89, 13, 78, 77, 29, 18, 73, 87, 16, 23, 75, 12, 30, 21, 88, 17, 0, 86, 84, 79, 32]),
  ([50, 20], [2, 0, 10, 3, 66, 84, 75, 15, 9, 29, 34, 28, 85]),
  ([52, 55], [40, 92, 0]),
  ([55, 58], [43, 0]),
  ([17, 35, 49, 51], [23, 40, 70, 29, 24, 86]),
  ([16, 5, 21], [73, 83, 81, 94, 74, 71, 39, 29, 76]),
  ([14, 13, 51, 21], [73, 80, 89, 18, 0, 25, 28, 42, 72, 82, 30, 75, 77, 40]),
  ([42, 17, 26, 13, 51], [35, 2, 33, 92, 18, 34]),
  ([43, 26, 13], [41, 92, 35]),
  ([13, 21, 51], [2, 44, 79, 0, 1, 77, 3, 84, 21, 39, 30]),
  ([42, 27, 12], [96, 90, 41]),
  ([10, 7, 32], [82, 35]),
  ([7, 32, 16], [0, 101, 25]),
  ([16, 12, 21], [81, 7, 88, 89, 25, 82, 43, 47, 34, 101, 30, 2, 94, 42, 0, 86, 92, 13, 45, 97]),
  ([21, 51], [4, 0, 33, 50, 39, 80, 2, 48, 83, 90, 36, 79, 97, 28, 88]),
  ([53, 54], [52, 106, 0]),
  ([54, 56], [55, 0]),
  ([60, 63], [59, 111, 13, 0]),
  ([63, 66], [62, 0]),
  ([54, 59], [112, 3]),
  ([55, 57], [112, 17]),
  ([61, 62], [62, 116, 1, 0]),
  ([62, 64], [65, 0]),
  ([68, 71], [69, 121, 4, 0]),
  ([71, 74], [72, 0]),
  ([62, 67], [122, 3]),
  ([63, 65], [122, 8]),
  ([69, 70], [72, 126, 1, 0]),
  ([70, 72], [75, 0]),
  ([76, 79], [79, 131, 4, 0]),
  ([79, 82], [82, 0]),
  ([70, 75], [132, 3]),
  ([71, 73], [132, 8]),
  ([77, 78], [82, 136, 1, 0]),
  ([78, 80], [85, 0]),
  ([84, 87], [89, 141, 4, 0]),
  ([87, 90], [92, 0]),
  ([78, 83], [142, 3]),
  ([79, 81], [142, 8]),
  ([85, 86], [92, 146, 1, 0]),
  ([86, 88], [95, 0]),
  ([92, 95], [99, 151, 4, 0]),
  ([95, 98], [102, 0]),
  ([86, 91], [152, 3]),
  ([87, 89], [152, 8]),
  ([93, 94], [102, 156, 1, 0]),
  ([94, 96], [105, 0]),
  ([100, 103], [109, 161, 4, 0]),
  ([103, 105], [164, 0]),
  ([94, 99], [162, 3]),
  ([95, 97], [162, 8]),
  ([101, 102], [112, 166, 1, 0]),
  ([102, 105], [169, 0]),
  ([105], [4, 0]),
  ([102], [0, 117, 2]),
  ([101], [0, 1, 119]),
  ([], [0, 1, 8])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26011

theorem PEqualNP.Outside.L_lib_26011 :
∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 74], [77, 78, 72], [76, 79, 75], [76, 78, 80], [77, 79, 82], [85, 86, 80], [84, 87, 83], [84, 86, 88], [85, 87, 90], [93, 94, 88], [92, 95, 91], [92, 94, 96], [93, 95, 98], [101, 102, 96], [100, 103, 99], [100, 102, 104], [101, 103, 104]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26011.bridge PEqualNP.Outside.L_lib_26011.clList PEqualNP.Outside.L_lib_26011.steps PEqualNP.Outside.L_lib_26011.hrun
