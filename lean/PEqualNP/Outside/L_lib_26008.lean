import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26008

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

def clList : List (List Nat) := [[3, 4, 0], [2, 5, 0], [2, 4, 6], [3, 5, 8], [11, 12, 6], [10, 13, 9], [10, 12, 14], [11, 13, 16], [19, 20, 14], [18, 21, 17], [18, 20, 22], [19, 21, 24], [27, 28, 22], [26, 29, 25], [26, 28, 30], [27, 29, 32], [35, 36, 30], [34, 37, 33], [34, 36, 38], [35, 37, 40], [43, 44, 38], [42, 45, 41], [42, 44, 46], [43, 45, 48], [51, 52, 46], [50, 53, 49], [50, 52, 54], [51, 53, 56], [59, 60, 54], [58, 61, 57], [58, 60, 62], [59, 61, 62]]

def steps : List (List Nat × List Nat) := [([5, 2], [32, 1]),
  ([5, 8], [4, 0]),
  ([3, 4], [2, 35]),
  ([4, 6], [5, 0]),
  ([10, 13], [9, 40, 2, 0]),
  ([13, 16], [12, 0]),
  ([4, 9], [41, 3]),
  ([5, 7], [41, 6]),
  ([11, 12], [12, 45, 1, 0]),
  ([29, 32, 25], [24, 22]),
  ([37, 40, 25, 22], [29, 27, 58, 0, 24, 22]),
  ([28, 33, 22], [58, 23]),
  ([45, 48, 25, 22], [35, 33, 64, 1, 30, 28, 61, 0, 25, 58]),
  ([36, 41, 25, 22], [64, 29, 62, 1, 26, 59]),
  ([53, 56, 25, 22], [41, 39, 70, 1, 36, 34, 67, 0, 64, 31, 62, 4, 28, 26]),
  ([34, 37, 25, 22], [32, 63, 5, 29, 27]),
  ([44, 38, 49], [71, 36]),
  ([37, 49, 47, 25, 22], [6, 1, 67, 0, 71, 38]),
  ([35, 36, 25, 22], [34, 67, 6, 31, 64]),
  ([45, 39, 47], [73, 71]),
  ([49, 47, 22, 25], [2, 6, 1, 38, 0, 75, 73]),
  ([61, 63, 25, 22], [83, 50, 81, 6, 47, 45, 78, 0]),
  ([52, 48, 57], [81, 79]),
  ([47, 63, 25, 22], [1, 86, 84, 51, 2, 0, 81, 79]),
  ([44, 46, 25, 22], [46, 44, 77, 10, 8, 74]),
  ([53, 49, 55], [83, 50]),
  ([63, 22, 25], [4, 89, 54, 87, 2, 1, 13, 0, 85, 50]),
  ([60, 56, 62], [57, 88]),
  ([52, 46, 62], [52, 54, 87, 0, 59, 88]),
  ([61, 57, 62], [60, 58]),
  ([49, 25, 22], [3, 9, 1, 15, 4, 0, 60, 58]),
  ([53, 25, 22], [0, 18, 6, 4, 16, 87, 1, 89, 61, 59]),
  ([22, 25], [5, 1, 0, 89, 9, 58, 4, 63, 92]),
  ([19, 21], [75, 44, 0]),
  ([21, 15], [74, 0]),
  ([29, 32, 23], [50, 79]),
  ([37, 39, 12], [27, 42, 1, 75, 77, 79, 46, 86, 53, 84, 0, 81, 50]),
  ([28, 33, 24], [84, 82]),
  ([44, 49, 12], [29, 44, 3, 77, 79, 81, 48, 93, 21, 91, 1, 89, 54, 87, 0, 82, 84]),
  ([36, 38, 12], [30, 45, 4, 78, 80, 82, 49, 57, 55, 88, 1, 83, 85]),
  ([51, 52, 12], [31, 46, 5, 79, 81, 83, 50, 64, 97, 1, 94, 20, 61, 0, 59, 57, 88, 4, 85, 54]),
  ([59, 61], [72, 103]),
  ([55, 61], [102, 0]),
  ([60, 56], [104, 15, 106]),
  ([50, 52], [70, 103, 1, 0]),
  ([52, 12], [4, 0]),
  ([58, 60], [109, 76]),
  ([34, 37, 12], [38, 53, 12, 86, 88, 90, 57, 64, 95, 11, 92, 61]),
  ([45, 41, 48], [71, 69]),
  ([37, 50, 12], [3, 105, 74, 12, 1, 68, 0, 71, 69]),
  ([35, 36, 12], [41, 56, 15, 89, 91, 93, 60, 66, 99, 12, 94, 96]),
  ([44, 40, 46], [73, 104]),
  ([50, 12], [6, 77, 108, 2, 12, 1, 103, 0, 75, 104]),
  ([60, 54], [6, 81]),
  ([51, 53], [112, 81, 0, 12, 83]),
  ([12], [9, 2, 0]),
  ([16], [0, 50]),
  ([10], [1, 52]),
  ([15], [0, 2, 96]),
  ([34, 36, 51], [4, 116, 83, 77, 110, 39, 114, 112]),
  ([20, 22], [1, 68, 70]),
  ([21], [4, 27, 70]),
  ([19], [0, 3, 70]),
  ([22], [1, 2]),
  ([25], [1, 2, 107]),
  ([29, 31], [1, 111, 109]),
  ([35, 36], [1, 82, 115, 28, 0]),
  ([36, 51], [7, 0]),
  ([35, 51], [0, 13, 125, 92, 118, 87, 51, 89, 122]),
  ([30, 28], [4, 83, 114]),
  ([34, 37], [6, 87, 118, 34, 0]),
  ([51], [3, 2, 0]),
  ([52], [0, 27]),
  ([49], [0, 1, 98]),
  ([47], [1, 2, 130]),
  ([35, 37], [0, 1, 125, 94, 26, 97, 95]),
  ([37], [5, 0]),
  ([35], [0, 10]),
  ([38], [0, 1, 96]),
  ([41], [1, 2, 130]),
  ([44], [0, 5, 28]),
  ([42], [0, 2, 133]),
  ([], [0, 1, 8, 105])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26008

theorem PEqualNP.Outside.L_lib_26008 :
∀ (Cl : List (List ℕ)),
  Cl = [[3, 4, 0], [2, 5, 0], [2, 4, 6], [3, 5, 8], [11, 12, 6], [10, 13, 9], [10, 12, 14], [11, 13, 16], [19, 20, 14], [18, 21, 17], [18, 20, 22], [19, 21, 24], [27, 28, 22], [26, 29, 25], [26, 28, 30], [27, 29, 32], [35, 36, 30], [34, 37, 33], [34, 36, 38], [35, 37, 40], [43, 44, 38], [42, 45, 41], [42, 44, 46], [43, 45, 48], [51, 52, 46], [50, 53, 49], [50, 52, 54], [51, 53, 56], [59, 60, 54], [58, 61, 57], [58, 60, 62], [59, 61, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26008.bridge PEqualNP.Outside.L_lib_26008.clList PEqualNP.Outside.L_lib_26008.steps PEqualNP.Outside.L_lib_26008.hrun
