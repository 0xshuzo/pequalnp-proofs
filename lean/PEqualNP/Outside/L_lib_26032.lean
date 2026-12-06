import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26032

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

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [18, 24, 26], [18, 28, 8], [30, 20, 26], [32, 34, 36], [22, 38, 34], [30, 0, 8], [32, 4, 6], [32, 40, 24], [22, 26, 4], [30, 6, 14], [22, 8, 16], [34, 4, 24], [42, 44, 4], [34, 46, 0], [20, 36, 14], [42, 26, 16], [24, 0, 48], [24, 12, 22], [38, 14, 32], [2, 8, 46], [2, 14, 50], [40, 46, 18], [28, 36, 44], [40, 10, 30], [46, 50, 30], [44, 8, 50], [46, 10, 36], [44, 48, 34], [44, 14, 10], [26, 8, 34], [36, 52, 8], [52, 12, 2], [48, 14, 4]]

def steps : List (List Nat × List Nat) := [([45, 47, 49, 51], [65, 66, 68, 9, 57, 15, 73, 13, 47, 7, 11, 63, 62, 5]),
  ([37, 44, 30, 47, 49, 53], [72, 68, 10, 33, 58, 55, 74, 16]),
  ([34, 41, 36, 30, 49], [9, 50, 17, 75, 49, 15]),
  ([41, 36, 30, 47, 49], [65, 0, 57, 12, 63, 73, 3, 7, 55]),
  ([35, 29, 30, 47], [58, 13, 64, 46, 74, 4, 8, 56]),
  ([0, 11, 30, 47, 49], [14, 65, 43, 5, 18, 78]),
  ([44, 30, 53, 47, 49], [4, 32, 2, 33, 1, 13, 0, 63, 21, 79, 53, 19]),
  ([47, 49, 51, 53], [72, 6, 0]),
  ([5, 44, 30, 46, 49], [81, 40, 21, 46, 31, 17, 45]),
  ([14, 24, 43, 44, 30, 46, 53], [41, 22, 47, 32, 81, 11, 30, 65, 15, 13, 49]),
  ([24, 4, 44, 30, 46, 51, 53], [26, 25, 0, 71, 33, 81, 80, 36, 14, 52]),
  ([44, 30, 49, 51, 53], [3, 2, 0, 68, 20, 11, 82, 72, 41, 24, 49]),
  ([30, 49, 51, 53], [4, 0, 78, 80, 35, 21, 69, 49, 27]),
  ([45, 46, 49, 51], [79, 81, 36, 30, 70, 50, 28]),
  ([8, 4, 49, 51, 53], [6, 0, 30, 1, 37, 86, 75, 16, 46, 70, 78, 47, 26, 39, 59, 54, 36, 32, 58]),
  ([9, 44, 31, 46, 53], [86, 41, 45, 57, 79, 40]),
  ([49, 51, 53], [8, 3, 2, 0, 39, 1, 88, 77, 53, 48, 33, 80, 68, 41, 37, 27, 56, 60, 34]),
  ([5, 44, 46, 48, 53], [48, 69, 37, 54, 40, 88, 87, 43, 21, 59]),
  ([44, 46, 51, 53], [1, 0, 54, 79, 18, 41, 89, 64, 44, 48, 7, 60, 56, 43, 28, 66]),
  ([46, 51, 53], [2, 0, 85, 42, 80, 55, 56, 36, 39, 71]),
  ([33, 39, 5, 30], [67, 79, 33]),
  ([37, 8, 45, 30, 47], [84, 88, 26, 48, 83]),
  ([14, 33, 30, 48], [58, 35, 69]),
  ([45, 47, 48, 51], [88, 89, 32, 77, 1, 30, 0, 92, 50, 24, 71, 70, 38]),
  ([51, 53], [7, 4, 89, 0, 55, 78, 19, 33, 50, 95]),
  ([37, 35, 47, 53], [79, 0, 96, 92, 54, 34, 26, 93, 75, 45, 61, 77]),
  ([45, 31, 35, 47], [80, 94, 46, 78, 62, 26, 95, 76, 86, 27]),
  ([44, 36, 35, 47, 50], [81, 56, 53, 87, 97, 69, 27, 31, 79]),
  ([35, 47, 53], [3, 82, 2, 0, 96, 1, 48, 37, 80, 88, 28]),
  ([9, 45, 30, 47, 53], [0, 4, 89, 100, 53, 36, 98, 88, 56, 37, 91, 77, 44, 33, 78]),
  ([5, 33, 27, 30, 34], [79, 9, 38]),
  ([45, 30, 47, 53], [2, 1, 40, 9, 64, 38, 0, 46, 88, 79, 8, 58, 100]),
  ([30, 47, 53], [3, 0, 63, 25]),
  ([44, 31, 34, 47, 50], [62, 64, 93, 79, 57, 33, 106]),
  ([9, 49, 31, 47, 50], [94, 80, 58, 34, 107]),
  ([5, 20, 27, 49, 53], [10, 84, 108, 38, 59, 76, 107, 56]),
  ([49, 47, 53], [11, 7, 3, 2, 1, 69, 79, 0, 51, 77, 41, 99, 54, 105, 86, 37]),
  ([15, 8, 45, 31], [106, 87, 38]),
  ([8, 47, 53], [1, 13, 9, 5, 4, 71, 81, 0, 62, 74, 110, 87, 59, 41, 79]),
  ([47, 53], [14, 10, 6, 5, 0, 99, 110, 85, 63, 46, 39, 98, 92, 47, 90, 88, 58]),
  ([9, 53], [15, 0, 68, 111, 86, 24, 70, 57, 108, 109, 60, 76, 92]),
  ([5, 53], [16, 0, 70, 1, 64, 78, 58, 109, 93, 61]),
  ([53], [17, 2, 70, 1, 71, 4, 0, 78, 110, 59, 57, 99]),
  ([31, 15, 45, 1], [89, 5]),
  ([46, 34, 4], [59, 61, 101, 75, 80, 0, 72, 110, 105, 67]),
  ([1, 45, 34, 4], [2, 0, 60, 102, 81, 114, 1, 72, 107, 93, 52, 100, 23, 48, 105, 103, 80]),
  ([45, 34, 4], [3, 1, 61, 0, 46, 106, 80, 79, 109, 87, 51]),
  ([34, 4], [62, 2, 0, 78, 104, 47, 107, 76, 56, 112]),
  ([47, 4], [0, 102, 48, 108, 57, 113, 21, 77]),
  ([8, 3, 44, 4], [6, 65, 1, 83, 78, 93, 110, 71, 94, 63, 61, 105]),
  ([14, 23, 9, 44, 35], [101, 95, 120, 72, 52, 94, 108, 76, 54, 92]),
  ([3, 44, 4], [2, 3, 1, 121, 63, 0, 112, 79, 101, 61, 95, 81, 77, 115, 93, 76]),
  ([2, 4], [9, 3, 4, 87, 75, 52, 98, 122, 58, 64, 92, 110, 56]),
  ([4], [5, 4, 0, 1, 121, 89, 122, 114, 83, 81, 97, 103, 63]),
  ([45, 35], [0, 106, 122, 74, 108, 91, 77, 120, 100, 82]),
  ([30, 37, 26, 9, 44], [61, 110, 87, 68, 93]),
  ([9, 35], [2, 1, 108, 126, 60, 98, 82, 100, 67, 0, 102, 120, 76, 88, 129]),
  ([0, 35], [14, 3, 109, 0, 91, 101, 68, 2, 77, 66, 130, 121, 89]),
  ([35], [4, 1, 0, 112, 95, 81]),
  ([8, 11], [16, 0, 5, 93, 126, 76, 82, 96]),
  ([44], [6, 1, 91, 133, 92, 0, 98, 73, 106, 77, 125, 25]),
  ([43], [0, 7, 114]),
  ([0, 9], [1, 19, 8, 0, 3, 128, 79, 122, 97, 86, 135, 101, 82, 81, 120, 103, 70, 65, 121, 117, 69]),
  ([9], [20, 2, 1, 9, 4, 129, 0, 100, 109, 98, 87, 91, 132, 102, 90, 82, 125, 112, 32, 66, 70, 118]),
  ([36], [0, 21, 98]),
  ([26], [1, 6, 98]),
  ([11], [2, 6]),
  ([29], [2, 6, 130]),
  ([6], [1, 4, 69]),
  ([18], [1, 5, 74]),
  ([33], [1, 16, 117]),
  ([25], [1, 5, 112]),
  ([40], [0, 1, 83]),
  ([47], [0, 3, 135]),
  ([0], [0, 15, 91]),
  ([2], [1, 11, 98]),
  ([], [1, 0, 22, 113])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26032

theorem PEqualNP.Outside.L_lib_26032 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [18, 24, 26], [18, 28, 8], [30, 20, 26], [32, 34, 36], [22, 38, 34], [30, 0, 8], [32, 4, 6], [32, 40, 24], [22, 26, 4], [30, 6, 14], [22, 8, 16], [34, 4, 24], [42, 44, 4], [34, 46, 0], [20, 36, 14], [42, 26, 16], [24, 0, 48], [24, 12, 22], [38, 14, 32], [2, 8, 46], [2, 14, 50], [40, 46, 18], [28, 36, 44], [40, 10, 30], [46, 50, 30], [44, 8, 50], [46, 10, 36], [44, 48, 34], [44, 14, 10], [26, 8, 34], [36, 52, 8], [52, 12, 2], [48, 14, 4]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26032.bridge PEqualNP.Outside.L_lib_26032.clList PEqualNP.Outside.L_lib_26032.steps PEqualNP.Outside.L_lib_26032.hrun
