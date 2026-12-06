import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26029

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

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]]

def steps : List (List Nat × List Nat) := [([33, 28, 41, 30, 51], [53, 26, 49, 59, 15]),
  ([39, 41, 43, 45, 30, 49, 51], [68, 44, 0, 35, 62, 27, 45, 15, 46, 6, 51, 4]),
  ([32, 38, 43, 49, 53], [60, 7, 38, 58, 66, 35, 5, 50, 57, 70, 11]),
  ([41, 43, 45, 49, 51, 53], [61, 1, 0, 56, 2, 29, 71, 52, 17]),
  ([38, 40, 43, 45, 47, 49, 53], [10, 1, 70, 61, 75, 8]),
  ([37, 33, 28, 47], [71, 76, 9]),
  ([7, 33, 28, 51], [55, 65, 21]),
  ([33, 28, 39, 43, 45, 30, 51], [80, 0, 33, 51, 21, 52, 10, 34, 57]),
  ([43, 45, 47, 49, 51, 53], [66, 4, 3, 75, 0, 13, 24, 58, 52, 11, 22, 53]),
  ([5, 32, 42, 30, 51], [14, 58, 63, 35, 31, 44, 59, 48, 28]),
  ([32, 39, 42, 30, 49, 51], [77, 15, 0, 25, 70, 28, 49, 29, 60, 26, 36, 53, 71, 44]),
  ([39, 42, 45, 47, 30, 49, 51], [78, 0, 84, 5, 4, 30, 37, 61, 28, 38, 56]),
  ([3, 33, 38, 42, 47, 49], [60, 65, 30, 18, 58, 6]),
  ([33, 45, 47, 49, 51, 53], [71, 4, 1, 0, 39, 20, 6, 81]),
  ([45, 47, 49, 51, 53], [72, 5, 2, 0, 50, 4, 28, 82, 29, 74, 53, 32]),
  ([42, 32, 44, 30, 49, 51], [20, 5, 4, 23, 51, 79]),
  ([32, 44, 49, 51, 53], [74, 21, 0, 13, 83, 36, 59, 70, 32, 30, 60]),
  ([28, 33, 44, 47], [37, 11]),
  ([47, 49, 51, 53], [76, 3, 1, 0, 86, 85, 32, 67, 70, 44, 66, 64, 51, 20, 74, 5]),
  ([29, 38, 49, 51, 53], [77, 0, 47, 87, 33, 68, 71, 45, 67, 65, 52, 21, 75]),
  ([28, 44, 33, 30, 49, 51], [40, 13, 91, 46, 24, 68, 82, 21]),
  ([29, 49, 51, 53], [88, 1]),
  ([33, 28, 43, 30, 49, 51], [21, 15, 1, 48, 14, 70, 28, 23, 93, 84, 26]),
  ([49, 51, 53], [81, 4, 51, 1, 0, 28, 6, 19, 39, 67, 73, 37, 26, 68]),
  ([22, 20, 45, 30], [38, 27, 69]),
  ([3, 45, 32, 30, 28, 51], [30, 75, 0, 69, 15, 44, 40, 85, 64, 43]),
  ([2, 30, 28, 48, 51], [52, 37, 75, 86, 41]),
  ([32, 3, 30, 28, 51], [32, 77, 1, 47, 81, 35, 41, 91, 71, 46]),
  ([30, 28, 48, 51], [58, 1, 0, 21, 101, 52, 99, 48, 20, 47, 78, 45, 55, 73]),
  ([5, 3, 45, 31, 39], [92, 74, 80, 32, 99, 79, 56, 85, 102, 47, 51, 68]),
  ([42, 10, 13, 4, 3, 31], [48, 102, 69, 47, 49, 80]),
  ([3, 45, 31, 39, 28, 51], [94, 1, 46, 91, 32, 93, 0, 96, 75, 60, 100, 34, 81, 87, 58]),
  ([2, 28, 48, 51], [3, 41, 43, 87, 92, 39, 47, 83]),
  ([28, 48, 51], [63, 4, 0, 96, 1, 57, 53, 105, 104, 55, 93, 34, 51, 102, 77, 41, 36, 87, 89, 60]),
  ([12, 25, 14, 6, 3], [36, 56, 107, 87, 105, 40]),
  ([3, 44, 31, 48, 51], [1, 98, 81, 59, 76, 0, 95, 87, 36, 53, 43, 100, 104, 64]),
  ([2, 22, 48, 51], [47, 43, 96, 91, 38, 92, 49, 39, 100]),
  ([31, 3, 48, 51], [3, 83, 100, 1, 61, 94, 78, 2, 66, 97, 102, 55]),
  ([51, 53], [14, 4, 106, 1, 84, 0, 52, 87, 90, 62, 3]),
  ([29, 3, 30, 53], [0, 107, 85, 53, 74, 91, 76, 93, 62, 44, 87, 110, 63, 77, 49, 64, 105]),
  ([14, 5, 12, 39, 30], [75, 42, 94, 113, 45]),
  ([12, 39, 28, 30, 50], [56, 64, 111, 0, 96, 60, 114, 46, 63, 105, 95, 79, 73]),
  ([45, 5, 16, 3, 30], [87, 69, 92, 61, 17, 86]),
  ([5, 16, 13, 48, 28, 3, 30], [0, 63, 97, 48, 114, 102, 67]),
  ([16, 48, 28, 3, 30, 50], [74, 2, 0, 56, 58, 103, 88, 49, 63, 94]),
  ([48, 28, 3, 30, 50], [75, 3, 0, 84, 118, 80, 50, 95, 109, 99, 48, 57, 89, 73, 63, 111, 83, 70]),
  ([14, 10, 28, 3, 30], [81, 64, 90, 60, 83, 100, 51, 40, 56, 115, 73, 49, 102]),
  ([5, 16, 28, 3, 30], [84, 4, 67, 101, 52, 74, 41, 116, 57]),
  ([28, 3, 50, 30], [2, 96, 71, 1, 87, 0, 60, 62, 109, 107, 92, 52, 82, 76, 114]),
  ([3, 30, 53], [10, 9, 0]),
  ([13, 15, 7, 2], [109, 89, 66, 86, 93, 84, 111, 61, 120, 105, 69]),
  ([28, 2, 30, 50], [77, 60, 0, 66, 74, 106, 89, 79, 76, 117, 71, 83, 96]),
  ([30, 53], [13, 2, 0, 120, 66, 59, 104, 75, 107, 87, 54, 106, 108, 65]),
  ([17, 2, 22], [60, 109, 66, 56, 117]),
  ([2, 29, 53], [122, 1, 112, 15, 65, 61, 109, 0, 56, 106, 66, 92, 113, 79, 70, 90, 95, 97, 88]),
  ([29, 53], [2, 113, 16, 0, 118, 101, 67, 79, 107, 20]),
  ([43, 34, 37, 22, 0, 31], [121, 66, 125, 83, 59, 112]),
  ([3, 53], [4, 115, 1, 87, 18, 120, 69, 94, 108, 27, 77, 129, 111, 0, 75, 127, 60, 126, 82, 67, 123]),
  ([31, 53], [116, 2, 88, 0, 69, 67, 128, 113, 77, 65, 97, 109, 73]),
  ([53], [6, 0]),
  ([4, 2, 28], [69, 75, 60, 9, 86, 72, 132, 120, 61, 122, 107, 89]),
  ([2, 28], [1, 92, 0, 112, 9, 87, 110]),
  ([5, 28], [2, 93, 0, 106, 113, 14, 83, 13, 90, 34, 49, 135]),
  ([30, 28], [3, 94, 1, 107, 84, 14, 91, 35, 42, 50, 51]),
  ([28], [4, 95, 2, 108, 1, 79, 0, 127, 33, 76, 124]),
  ([51, 31, 3], [0, 128, 111, 27, 113, 132, 83, 66, 98, 130, 127, 115, 121, 94, 92, 134]),
  ([31, 3], [1, 112, 129, 0, 78, 118, 89, 31, 114, 90]),
  ([3], [7, 2, 113, 0, 88, 115, 134, 85, 100, 111, 123, 81, 69, 119]),
  ([10, 14, 50, 30], [0, 8, 3, 89, 135, 94, 86, 101, 91, 124, 127, 104]),
  ([13, 44, 30], [1, 9, 4, 90, 136, 95, 121, 128, 77, 74, 105, 133]),
  ([14, 50, 30], [5, 2, 96, 105, 127, 1, 108, 95, 136, 98, 0, 72, 126, 83, 134, 124, 78]),
  ([50, 30], [3, 97, 0, 20, 94, 126, 109, 78, 99, 96, 137, 103, 111, 84, 90, 135]),
  ([36, 17, 30], [4, 98, 0, 121, 72, 89, 136, 104, 134, 119, 101]),
  ([17, 30], [8, 5, 99, 1, 122, 87, 0, 130, 81, 113, 137, 86]),
  ([20, 15, 30], [14, 9, 0, 95, 141, 107, 93, 129]),
  ([18, 30], [7, 10, 101, 3, 124, 75, 83, 132, 107, 137, 122, 104]),
  ([30], [16, 8, 11, 97, 102, 143, 4, 125, 90, 2, 112, 0, 135, 116, 78, 1]),
  ([20, 19], [9, 0, 12, 90, 119, 141, 93, 113, 96, 120, 142, 111, 106, 118]),
  ([36, 22], [10, 1, 13, 85, 143, 24, 107, 119, 112, 120, 95, 130, 80, 133, 101, 127, 140, 79]),
  ([6, 19], [2, 11, 14, 1, 119, 25, 0, 151, 81, 131, 148, 80, 91, 139]),
  ([21, 19], [12, 3, 120, 26, 1, 152, 82, 0, 139, 96, 116, 123]),
  ([19], [3, 0]),
  ([4, 32], [14, 0, 17, 82, 90, 139, 114, 116, 129, 123, 111]),
  ([5], [18, 15, 6, 135, 134, 29, 4, 85, 155]),
  ([44], [0, 2, 92]),
  ([32], [1, 2]),
  ([37], [1, 21, 143]),
  ([35], [1, 10, 129]),
  ([], [0, 1, 4, 105])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26029

theorem PEqualNP.Outside.L_lib_26029 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26029.bridge PEqualNP.Outside.L_lib_26029.clList PEqualNP.Outside.L_lib_26029.steps PEqualNP.Outside.L_lib_26029.hrun
