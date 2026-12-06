import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26014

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

def clList : List (List Nat) := [[1, 2, 5], [6, 9, 2], [10, 13, 14], [16, 18, 21], [6, 12, 23], [18, 15, 24], [11, 19, 6], [24, 27, 12], [29, 6, 20], [31, 11, 4], [11, 3, 32], [35, 36, 0], [38, 40, 6], [43, 21, 19], [31, 44, 34], [36, 15, 38], [29, 35, 42], [25, 27, 39], [36, 20, 39], [44, 37, 16], [23, 20, 24], [45, 19, 29], [46, 36, 24], [43, 21, 11], [28, 39, 10], [7, 28, 46], [41, 35, 38], [8, 44, 32]]

def steps : List (List Nat × List Nat) := [([39, 41, 43, 47], [40, 53, 24, 6, 23, 18, 43, 50, 5]),
  ([41, 43, 45, 47], [0, 27, 45, 53, 54, 22, 35]),
  ([29, 7, 38, 45], [54, 23, 36]),
  ([24, 20, 7, 38], [48, 23, 10, 35]),
  ([11, 1, 31, 7, 45], [13, 4, 33, 14, 59]),
  ([38, 43, 45, 47], [3, 17, 2, 41, 49, 47, 1, 55, 16, 20, 0, 38, 39]),
  ([36, 39, 43, 45], [24, 53, 19, 9]),
  ([43, 45, 47], [1, 0, 50, 57, 12, 28, 20, 31, 27, 37, 39, 13]),
  ([37, 39, 45, 47], [51, 58, 13, 29, 32, 14, 38, 44, 40, 28]),
  ([39, 45, 47], [0, 27, 56, 12, 30, 33, 45, 15]),
  ([19, 14, 38, 45], [31, 43, 55, 17, 12, 16, 46, 6]),
  ([36, 38, 42, 45], [26, 58, 0, 14, 52]),
  ([45, 47], [4, 2, 0, 58, 62, 8, 63, 53, 18]),
  ([37, 38, 47], [0, 59, 63, 32, 9, 44, 66, 62]),
  ([18, 38, 47], [1, 63, 66, 67, 48]),
  ([38, 47], [1, 30, 0, 48, 60, 22, 17, 21, 67, 51, 11]),
  ([20, 19, 47], [0, 3, 34, 47, 35]),
  ([7, 42, 21, 39], [57, 71, 53, 33]),
  ([19, 47], [2, 1, 31, 0, 71, 24, 42]),
  ([47], [6, 3, 0, 68, 72, 59, 53, 73, 35, 42, 37, 62, 69, 24]),
  ([7, 18, 39], [0, 45, 60, 54, 74, 36, 43, 38, 63, 25, 50, 37, 55]),
  ([25, 21, 6, 39], [38, 69, 56, 25]),
  ([24, 18, 39], [2, 44, 27, 65]),
  ([18, 39], [2, 0, 40, 1, 58, 41, 31, 66, 47, 53]),
  ([6, 39], [4, 0, 30, 48, 45, 32, 37, 2, 40, 46, 38, 63, 61, 52, 62, 25, 51]),
  ([39], [5, 1, 0, 50, 65, 46, 79, 41, 38, 43, 56, 44]),
  ([20, 7, 19], [6, 0, 51, 47, 22, 57, 59, 45, 41]),
  ([36, 19], [1, 7, 42, 49, 60]),
  ([20, 19], [2, 1, 40, 34, 36, 54, 79, 72]),
  ([19], [3, 1, 75, 0]),
  ([6, 20], [0, 4, 71, 42, 38, 56, 74]),
  ([7], [11, 1, 5, 56, 65, 83]),
  ([20], [0, 1]),
  ([16], [0, 3, 36]),
  ([37], [1, 8, 80]),
  ([15], [0, 9, 50]),
  ([24], [1, 16, 58]),
  ([45], [2, 3, 84]),
  ([22], [1, 5, 86]),
  ([28], [1, 9, 88]),
  ([12], [1, 8, 44]),
  ([11], [1, 15, 93]),
  ([], [1, 0, 6, 44])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26014

theorem PEqualNP.Outside.L_lib_26014 :
∀ (Cl : List (List ℕ)),
  Cl = [[1, 2, 5], [6, 9, 2], [10, 13, 14], [16, 18, 21], [6, 12, 23], [18, 15, 24], [11, 19, 6], [24, 27, 12], [29, 6, 20], [31, 11, 4], [11, 3, 32], [35, 36, 0], [38, 40, 6], [43, 21, 19], [31, 44, 34], [36, 15, 38], [29, 35, 42], [25, 27, 39], [36, 20, 39], [44, 37, 16], [23, 20, 24], [45, 19, 29], [46, 36, 24], [43, 21, 11], [28, 39, 10], [7, 28, 46], [41, 35, 38], [8, 44, 32]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26014.bridge PEqualNP.Outside.L_lib_26014.clList PEqualNP.Outside.L_lib_26014.steps PEqualNP.Outside.L_lib_26014.hrun
