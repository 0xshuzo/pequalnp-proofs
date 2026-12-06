import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26018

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

def clList : List (List Nat) := [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]]

def steps : List (List Nat × List Nat) := [([30, 43, 51], [16, 72]),
  ([31, 38, 37], [39, 14, 9]),
  ([38, 49, 37, 51, 55, 57], [0, 18, 1, 72, 10, 36, 11, 8, 46, 66, 12, 5, 70, 23, 16, 4, 42]),
  ([26, 24, 46], [54, 47]),
  ([39, 51, 53, 55, 57], [22, 73, 79, 69, 0, 20, 78, 42, 23, 71, 52, 7]),
  ([51, 53, 55, 57], [23, 0, 3, 2, 21, 4, 42, 75, 13, 39, 73, 14, 15, 49]),
  ([26, 38, 30, 55, 57], [78, 76, 14, 40, 15, 12, 50, 70, 16, 9, 74, 43, 20, 8, 27, 46]),
  ([38, 30, 50, 55, 57], [37, 0, 19, 26, 35, 71, 49, 13]),
  ([30, 53, 55, 57], [2, 0, 83, 73, 60, 71, 78, 47, 80, 67, 82]),
  ([20, 31, 55, 57], [28, 76, 12, 43, 57]),
  ([53, 55, 57], [4, 1, 65, 0, 84, 75, 40, 23, 22, 18, 44, 19]),
  ([27, 31, 55, 57], [1, 0, 85, 65, 76, 48, 47, 24, 54, 28, 19, 52, 79]),
  ([12, 41, 3, 25], [55, 80, 29, 53]),
  ([38, 31, 55, 57], [1, 68, 3, 2, 49, 26, 36, 21, 22, 0, 50, 74, 27, 34, 63, 53, 15]),
  ([31, 55, 57], [3, 4, 2, 0, 79, 29, 35, 85, 60]),
  ([39, 30, 52, 55], [67, 85, 62, 14, 92, 72]),
  ([38, 30, 57, 55], [9, 8, 32]),
  ([55, 57], [6, 2, 1, 0]),
  ([17, 38, 30, 54], [24, 82, 21, 46, 76]),
  ([38, 30, 57], [1, 0, 53, 67, 42, 27, 47, 61, 78, 58, 82, 35, 54, 34, 95, 23, 48, 75, 21]),
  ([24, 4, 39, 30], [83, 36, 89, 16]),
  ([1, 34, 39, 30, 54], [73, 68, 98, 60, 48, 0, 96, 78, 37, 90, 36, 72, 97, 35]),
  ([30, 57], [4, 2, 87, 74, 69, 99, 0, 81, 80, 96, 73, 37, 91, 98, 79, 26, 51, 97, 78, 24]),
  ([50, 24, 34, 57], [0, 5, 78, 86, 56, 97, 54, 82, 62]),
  ([24, 39, 57], [89, 1, 6, 0, 93, 20, 57, 98, 55, 73, 83, 71, 53, 51, 100, 65, 84, 25]),
  ([27, 17, 25, 34, 31], [99, 30, 28, 92]),
  ([28, 17, 57], [3, 8, 93, 84, 29]),
  ([39, 57], [4, 92, 2, 50, 1, 0, 82, 78, 96]),
  ([41, 57], [62, 37, 1]),
  ([57], [6, 1, 42, 37, 0]),
  ([2, 31, 41], [43, 77]),
  ([31, 17, 28], [1, 93, 104, 98, 69, 34, 89, 51, 0, 18, 31, 68, 55, 52, 86, 77, 85]),
  ([3, 17, 28], [2, 0, 38, 94, 105, 84, 19, 58, 13, 96, 69, 46, 86, 35, 53, 104, 72, 42, 34]),
  ([17, 28], [3, 106, 1, 0, 80, 14, 103, 32, 105, 63, 45]),
  ([27, 38, 30, 28], [50, 46, 64]),
  ([2, 30, 28], [5, 1, 83, 82, 61, 0, 107, 70, 105, 93]),
  ([30, 28], [6, 2, 84, 0, 88, 62, 1, 108, 71, 80, 46, 94, 56, 23, 38, 102, 73, 76, 57]),
  ([26, 28], [7, 0, 104, 3, 82, 62, 63, 85, 6, 92, 72, 81, 61, 57, 37]),
  ([16, 28], [8, 86, 1, 105, 76, 7, 83, 63, 64, 0, 71, 50, 92, 69, 68, 75, 56, 25, 74]),
  ([28], [5, 0]),
  ([27, 3, 31], [10, 0, 73, 71, 59, 60, 114, 106, 94, 93, 77]),
  ([3, 31], [11, 1, 0, 96, 92, 110, 67, 39, 76, 59, 61, 77, 41, 65]),
  ([26, 31], [2, 0, 55, 97, 93, 111]),
  ([2, 31], [3, 13, 56, 12, 116, 88, 68, 85, 62, 0, 76, 48, 92, 72, 119, 96, 84, 103, 44]),
  ([31], [2, 0]),
  ([19], [0, 5, 73]),
  ([15, 40, 20], [6, 65, 75, 122, 99, 87, 106, 47]),
  ([39, 27], [7, 17, 1, 2, 52, 109, 89, 63, 99, 94, 0, 58, 69, 51, 49, 103]),
  ([27], [8, 2, 18, 53, 110, 90, 0, 74, 84, 102, 108, 80, 55]),
  ([43], [0, 4, 121]),
  ([46], [1, 10, 101]),
  ([38], [21, 2, 6, 5, 77, 115, 86, 57, 93]),
  ([3], [0, 7, 104]),
  ([41], [1, 0, 100]),
  ([51], [2, 3, 123]),
  ([55], [2, 5, 125]),
  ([36], [2, 11, 133]),
  ([17], [3, 27, 130]),
  ([52], [1, 3, 115]),
  ([21], [1, 13, 101]),
  ([25], [1, 8, 135]),
  ([35], [1, 12, 96]),
  ([15], [2, 8, 15]),
  ([48], [1, 14, 78]),
  ([12], [0, 8, 140]),
  ([23], [0, 12, 69]),
  ([6], [1, 3, 68]),
  ([], [0, 1, 6, 123])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26018

theorem PEqualNP.Outside.L_lib_26018 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26018.bridge PEqualNP.Outside.L_lib_26018.clList PEqualNP.Outside.L_lib_26018.steps PEqualNP.Outside.L_lib_26018.hrun
