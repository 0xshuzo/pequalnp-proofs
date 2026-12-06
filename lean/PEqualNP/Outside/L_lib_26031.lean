import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26031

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

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [2, 8, 12], [0, 14, 16], [4, 12, 18], [2, 20, 22], [2, 24, 26], [4, 28, 30], [10, 22, 32], [10, 26, 18], [6, 14, 34], [6, 36, 38], [10, 40, 30], [42, 30, 34], [42, 14, 38], [42, 36, 24], [18, 44, 34], [18, 30, 38], [18, 14, 24], [16, 24, 10], [44, 30, 24], [22, 12, 30], [38, 20, 12], [38, 34, 10], [22, 40, 6], [30, 32, 8], [26, 40, 36], [12, 28, 32], [34, 24, 22]]

def steps : List (List Nat × List Nat) := [([37, 39, 43, 45], [43, 40, 44, 10, 18, 45]),
  ([35, 39, 43, 45], [44, 53, 46, 43, 10, 19, 58, 36, 22, 6, 52]),
  ([39, 41, 43, 45], [45, 0, 12, 55, 30, 51, 23, 53, 7, 37, 33, 27, 58, 9, 31, 35, 5, 11, 50]),
  ([7, 19, 11, 41], [44, 56, 33, 24, 28, 36, 59, 10]),
  ([34, 38, 41, 43], [27, 45, 21, 42, 0, 15, 48, 32, 10, 41, 38, 29, 26, 35]),
  ([41, 43, 45], [2, 0, 50, 47, 22]),
  ([35, 38, 43, 45], [51, 48, 23]),
  ([18, 34, 38, 45], [30, 24, 56, 35, 44, 57, 11, 34, 43]),
  ([38, 43, 45], [2, 1, 31, 0, 46, 34, 52, 36, 14, 45, 42, 30, 39, 58, 33]),
  ([19, 27, 39, 40], [55, 47, 21]),
  ([43, 45], [4, 1, 53, 9, 8, 20, 36, 0, 28, 59, 45, 22, 40, 12, 35, 61, 47, 15]),
  ([30, 18, 39, 42], [24, 63, 23, 20, 66, 26, 68, 46, 32, 16, 62]),
  ([10, 6, 37, 31, 18], [21, 13, 67, 66, 36, 62, 16, 39, 48]),
  ([6, 18, 37, 31], [0, 54, 37, 50, 63, 17, 40, 49]),
  ([18, 39, 45], [3, 2, 63, 29, 54, 0]),
  ([39, 45], [4, 0, 60, 61, 28]),
  ([19, 45], [5, 0, 30, 61, 63, 39, 29, 44, 54, 66, 22, 38, 50]),
  ([45], [6, 1, 31, 0, 34, 9, 66, 56, 32, 3]),
  ([38, 31, 18], [0, 34, 60, 32, 57, 29, 4]),
  ([6, 31, 18], [1, 35, 0, 71, 61, 5, 20, 34, 73, 76, 27]),
  ([31, 18], [2, 36, 1, 72, 29, 0, 59, 38, 77, 55, 25, 28, 71, 74, 22]),
  ([18], [3, 37, 0, 38, 41, 73, 78, 30, 42, 56, 72, 26]),
  ([35, 30], [4, 0, 42, 69, 79, 43, 55, 29, 78, 30, 47, 74, 52, 36, 33, 66]),
  ([11, 30], [5, 1, 43, 0, 36, 67, 70, 33, 61, 19, 49]),
  ([30], [6, 2, 44, 71, 1, 34, 0, 36, 77, 45, 32, 57, 80, 31]),
  ([39], [0, 3, 71]),
  ([35, 7], [1, 0, 68, 65, 40]),
  ([24, 34], [5, 2, 1, 50, 65, 55, 33, 77, 61, 49]),
  ([34], [3, 6, 2, 51, 69, 66, 54, 0, 75, 72, 42]),
  ([43], [0, 4, 71]),
  ([7], [1, 3]),
  ([14], [1, 5, 45]),
  ([25], [0, 10, 79]),
  ([23, 3], [8, 7, 83, 67, 55]),
  ([22], [3, 9, 58, 75, 35, 42, 88]),
  ([13], [0, 10, 85]),
  ([3], [1, 2]),
  ([26], [0, 4, 43]),
  ([8], [1, 2, 40]),
  ([11], [1, 17, 77]),
  ([33], [1, 15, 94]),
  ([16], [1, 8, 60]),
  ([28], [1, 6, 69]),
  ([1], [1, 11, 75]),
  ([5], [1, 19, 80]),
  ([], [1, 0, 8, 45])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26031

theorem PEqualNP.Outside.L_lib_26031 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [2, 8, 12], [0, 14, 16], [4, 12, 18], [2, 20, 22], [2, 24, 26], [4, 28, 30], [10, 22, 32], [10, 26, 18], [6, 14, 34], [6, 36, 38], [10, 40, 30], [42, 30, 34], [42, 14, 38], [42, 36, 24], [18, 44, 34], [18, 30, 38], [18, 14, 24], [16, 24, 10], [44, 30, 24], [22, 12, 30], [38, 20, 12], [38, 34, 10], [22, 40, 6], [30, 32, 8], [26, 40, 36], [12, 28, 32], [34, 24, 22]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26031.bridge PEqualNP.Outside.L_lib_26031.clList PEqualNP.Outside.L_lib_26031.steps PEqualNP.Outside.L_lib_26031.hrun
