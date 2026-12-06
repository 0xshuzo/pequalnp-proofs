import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26020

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

def clList : List (List Nat) := [[0, 3, 4], [6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], [52, 0, 50], [38, 32, 1], [26, 28, 61]]

def steps : List (List Nat × List Nat) := [([57, 59, 4, 61], [56, 22, 0, 38, 65, 72, 28, 11, 54, 7]),
  ([28, 32, 31, 56, 4], [62, 29, 1, 8]),
  ([20, 37, 31, 4], [9, 2, 61, 5, 29]),
  ([19, 2, 37], [6, 30]),
  ([38, 2, 34], [61, 20, 52]),
  ([2, 34, 37, 14, 25], [1, 35, 26, 0, 17, 34]),
  ([32, 31, 50, 56, 4, 63], [39, 4, 69, 40, 51, 58, 50, 80, 14, 3, 0, 6, 26, 43, 48, 24]),
  ([45, 50, 56, 59, 4, 63], [61, 0, 72, 57]),
  ([33, 50, 59, 61, 63], [39, 7, 41, 73, 71, 42, 53, 75, 60, 52, 31, 82, 2, 28, 50, 26, 24, 56]),
  ([50, 59, 61, 63], [40, 8, 42, 1, 0, 20, 72, 43, 54, 61, 53, 83, 17, 3, 9, 46, 27, 51, 36]),
  ([3, 32, 51, 59, 4], [10, 47, 85, 28, 42, 52, 37]),
  ([25, 34, 37, 23, 2], [55, 5]),
  ([37, 23, 2, 32, 51], [20, 8, 7, 71, 0, 47, 87, 55, 58, 65, 41, 42, 13, 14, 22, 70]),
  ([29, 32, 51, 59, 4], [2, 76, 0, 38, 45, 87]),
  ([32, 51, 56, 59, 4], [3, 0, 75]),
  ([59, 61, 63], [46, 14, 5, 0, 80, 78, 65, 82, 30, 38, 61, 62, 90, 50, 3, 35, 57, 33, 31, 63]),
  ([3, 51, 58, 61], [33, 38, 88, 54]),
  ([28, 2, 51, 61], [55, 78, 89]),
  ([51, 33, 58, 4, 61], [1, 0, 81, 68, 85, 33, 41, 64, 65, 6, 93, 53]),
  ([29, 33, 61, 63], [50, 3, 0, 53, 86, 71, 42, 90, 66]),
  ([35, 2, 61], [43, 79, 23, 77, 29, 75]),
  ([37, 28, 58], [85, 92, 56]),
  ([39, 3, 35], [40, 31, 77]),
  ([33, 61, 63], [7, 54, 3, 1, 70, 46, 2, 23, 30, 27, 37, 0, 91, 63, 72, 42, 64, 92, 65, 89]),
  ([35, 32, 4, 61], [3, 24, 1, 61]),
  ([3, 45, 20, 58, 4, 61], [25, 8, 32, 79]),
  ([61, 63], [57, 10, 2, 52, 54, 37, 4, 1, 0, 8, 85, 21, 80, 33, 79, 62, 55, 100, 77, 86]),
  ([20, 2, 60], [89, 86, 30, 84, 36, 82]),
  ([36, 59, 29], [53, 60, 102]),
  ([2, 32, 60], [1, 57, 106, 55, 85, 62, 14, 68, 72, 75, 82, 0, 37, 25, 24, 58, 59, 30, 31, 39, 87]),
  ([34, 3, 60], [92, 50, 72, 48, 46, 78]),
  ([29, 36, 32], [57, 2]),
  ([18, 36, 3], [74, 98]),
  ([24, 19, 22, 38], [38, 93, 102, 84, 101]),
  ([32, 60], [4, 3, 42, 11, 71, 34, 2, 58, 1, 0, 40, 108, 66, 70, 51, 106]),
  ([1, 20, 19, 38, 33], [42, 39, 49, 103, 75, 104, 84, 76, 54]),
  ([3, 36, 35, 33], [13, 3, 56, 103, 101, 53, 0, 36, 60, 2, 42, 110, 108, 72]),
  ([16, 2, 35], [94, 46, 92]),
  ([36, 35, 33], [1, 0, 41, 104]),
  ([52, 4, 1, 18, 37, 63], [12, 4, 74, 103, 60, 73, 89, 102, 91, 54, 83, 53, 69, 51]),
  ([1, 2, 37, 63], [36, 13, 5, 79, 0, 111, 115, 96, 105, 73, 117]),
  ([59, 31, 2, 60], [6, 97, 106, 118, 91, 74, 56]),
  ([2, 37, 63], [15, 7, 14, 1, 88, 0, 113, 20, 78, 92, 57]),
  ([25, 38, 3, 37, 60], [8, 107, 120, 65, 93, 110, 76, 63, 58, 64, 89, 57, 111, 55]),
  ([35, 63], [17, 9, 5, 1, 21, 0, 79, 115, 109, 121, 66, 94, 111, 77, 119, 59, 90]),
  ([63], [18, 10, 0, 92, 14, 2]),
  ([0, 59, 33, 21, 2], [122, 92, 41, 4, 69]),
  ([53, 33, 2, 37], [1, 43, 106, 118, 103, 112, 0, 86, 122, 117, 110, 80, 26, 35, 92]),
  ([4, 25, 2, 37], [2, 112, 118, 111, 27, 36]),
  ([33, 2, 37], [45, 108, 1, 84, 113, 99, 0, 88, 95, 85, 64]),
  ([25, 2, 37], [0, 58, 45, 46, 109, 1, 44, 89, 93, 96, 52, 103, 108, 79, 60, 51]),
  ([2, 37], [47, 110, 1, 59, 79, 46, 77, 107, 0, 86, 96, 84, 38, 126, 56, 94, 97, 53, 104, 109, 80, 61, 52]),
  ([17, 34, 3], [70, 68, 100]),
  ([16, 37], [1, 95, 80]),
  ([53, 37], [2, 0, 1, 62, 72, 125, 119, 76, 104, 121, 77, 10, 99, 87, 129, 69, 100]),
  ([37], [3, 1, 73, 2, 63, 0, 90, 119, 11, 122, 78]),
  ([35, 3], [0, 23, 17, 33, 21, 24, 31, 93, 80, 22, 130, 88, 92, 39]),
  ([38, 3], [1, 0, 104, 25, 24, 77, 119, 94, 57, 81, 23, 131, 89, 93, 40]),
  ([52, 3], [2, 1, 105, 26, 69, 25, 78, 120, 90, 41, 94, 112, 65]),
  ([19, 3], [3, 13, 79, 2, 106, 27, 70, 132, 1, 0, 133, 72, 119, 113, 66, 112, 88, 110]),
  ([3], [4, 27, 0]),
  ([20, 0, 53], [15, 0, 5, 135, 86, 134, 74, 120, 33, 64, 121, 40, 118, 108, 72, 115, 114, 90, 112]),
  ([33], [6, 109, 23]),
  ([60], [0, 28]),
  ([53], [8, 18, 1, 138, 89, 137, 77, 92, 75, 2, 118, 71]),
  ([29], [2, 9, 33]),
  ([21], [3, 0, 94]),
  ([44], [4, 1, 78]),
  ([51], [4, 7, 2, 50]),
  ([30], [1, 0, 123]),
  ([0], [1, 5, 106]),
  ([], [1, 0, 4, 78])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26020

theorem PEqualNP.Outside.L_lib_26020 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], [52, 0, 50], [38, 32, 1], [26, 28, 61]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26020.bridge PEqualNP.Outside.L_lib_26020.clList PEqualNP.Outside.L_lib_26020.steps PEqualNP.Outside.L_lib_26020.hrun
