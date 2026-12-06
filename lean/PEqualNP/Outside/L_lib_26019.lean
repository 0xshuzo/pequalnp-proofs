import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26019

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

def clList : List (List Nat) := [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]]

def steps : List (List Nat × List Nat) := [([12, 16, 49, 53, 55], [58, 33, 63, 31, 16, 46, 66]),
  ([13, 49, 51, 55], [20, 61, 55, 19]),
  ([49, 51, 53, 55], [0, 60, 1, 66, 45, 51, 41, 16, 56]),
  ([46, 6, 11, 30, 48], [18, 25, 42, 45, 43, 30]),
  ([30, 17, 48, 53], [37, 47, 39, 8, 0, 52, 24, 56]),
  ([9, 31, 48, 51], [34, 52, 13, 56]),
  ([29, 13, 17], [71, 56, 38, 18]),
  ([17, 51, 53, 55], [4, 2, 32, 65, 67, 55, 22, 1, 0, 20, 48, 30, 7, 28, 18, 57, 53, 73]),
  ([51, 53, 55], [5, 0, 38, 23, 56, 68, 28, 66, 13, 60, 41, 12, 43]),
  ([12, 16, 53, 55], [0, 62, 8, 39, 24, 57, 29, 61]),
  ([48, 45, 16], [40, 58, 25]),
  ([30, 49, 50, 53], [44, 74, 24, 53, 28]),
  ([16, 53, 55], [3, 2, 72, 1, 66, 30, 0, 37, 50, 75, 25, 53, 35, 12, 22, 74]),
  ([49, 53, 55], [0, 4, 1, 38, 71, 73, 6, 67, 31, 51, 26, 54, 36, 13, 23, 75]),
  ([53, 55], [5, 1, 0, 9, 39, 72, 7, 43, 27, 55, 37, 14, 24, 76]),
  ([31, 48, 17, 55], [0, 82, 73, 44, 8]),
  ([48, 17, 55], [1, 0, 75, 59, 12, 64, 76, 36, 68, 69, 20, 45, 63, 23, 73, 50, 44, 60]),
  ([17, 55], [2, 0, 81, 66, 31, 71, 35, 56, 60, 84, 55, 18]),
  ([31, 49, 55], [0, 3, 27, 85, 76, 19, 78, 56, 72, 36]),
  ([3, 4, 30, 52], [26, 53, 76]),
  ([13, 9, 49, 55], [5, 1, 79, 2, 18, 56, 23, 75, 0, 67, 37, 62]),
  ([39, 12, 16], [37, 52, 53, 33]),
  ([28, 38, 12], [53, 88, 68]),
  ([9, 49, 55], [8, 4, 82, 5, 2, 1, 0, 45, 70, 72, 3, 68, 78]),
  ([49, 55], [6, 5, 0, 87, 37, 66, 41, 22, 2, 1]),
  ([55], [10, 7, 0, 55, 14, 85, 45, 83, 3, 77, 84, 2, 70, 29, 72, 80, 5]),
  ([16, 9, 48], [0, 55, 73, 56, 15, 46, 31, 78, 35, 59, 50, 6, 85, 79, 70, 54]),
  ([9, 48], [1, 56, 74, 0, 20, 53, 47, 79, 80, 21, 60, 7, 86, 71, 55]),
  ([3, 31, 51, 8], [41, 79, 36]),
  ([12, 17, 48], [3, 1, 55, 49, 81, 33, 82, 31, 64, 66, 72, 50, 96, 0, 70, 29, 52]),
  ([17, 48], [4, 2, 0, 54, 23, 97, 43, 55, 71, 86, 53, 45, 30, 51, 41, 80, 96, 76]),
  ([48], [3, 0, 61, 20, 51, 83, 36, 35, 66]),
  ([13, 8], [6, 0, 95, 45, 56, 99, 73, 57, 55, 88, 32, 46, 42, 86, 94, 50, 51]),
  ([8], [7, 1, 96, 0, 59, 64, 10, 47, 49, 82, 97]),
  ([31, 12], [8, 2, 60, 48, 83, 98, 12, 11, 43, 42, 39, 95, 40]),
  ([12], [9, 3, 1, 61, 49, 84, 99, 13, 12, 80, 82, 0, 68, 15, 94, 90]),
  ([30], [0, 10, 60]),
  ([29], [1, 0, 5, 30, 45, 46, 98, 43, 91, 42, 51, 86]),
  ([22], [6, 1, 92, 52, 87, 102, 43, 47]),
  ([7], [5, 1, 0, 7, 77, 95, 57, 53]),
  ([10], [0, 6, 41]),
  ([16], [0, 4, 50]),
  ([24], [1, 3, 81]),
  ([], [0, 1, 11, 107])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26019

theorem PEqualNP.Outside.L_lib_26019 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26019.bridge PEqualNP.Outside.L_lib_26019.clList PEqualNP.Outside.L_lib_26019.steps PEqualNP.Outside.L_lib_26019.hrun
