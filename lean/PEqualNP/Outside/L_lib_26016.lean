import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26016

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

def clList : List (List Nat) := [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]]

def steps : List (List Nat × List Nat) := [([13, 14, 11], [2, 31, 19, 25, 3, 30]),
  ([27, 29, 31, 33], [35, 7, 0, 36, 23, 34, 28, 29, 1, 14, 6, 20, 26]),
  ([17, 19, 1, 20, 9, 26, 31], [14, 26, 1, 21, 24, 27, 29, 2, 30]),
  ([19, 1, 31, 20, 9, 26], [0, 6, 23, 25, 30, 31, 8, 3]),
  ([20, 9, 26, 29, 31], [37, 12, 0]),
  ([12, 21, 9], [25, 40]),
  ([19, 13, 9, 26], [37, 9, 31, 18, 25, 30]),
  ([9, 26, 31, 29], [2, 1, 11, 38, 18, 0, 15, 25, 17, 31, 6]),
  ([29, 31, 33], [6, 40, 0]),
  ([21, 9, 26, 28, 31], [24, 3, 13, 40, 20, 27, 19, 33, 8]),
  ([18, 12, 14], [31, 40]),
  ([19, 9, 26, 28, 31], [1, 37, 7]),
  ([14, 18, 26], [36, 1, 11]),
  ([9, 26, 31, 28], [3, 1, 0, 33, 30]),
  ([26, 31, 33], [5, 46, 0]),
  ([31, 33], [6, 0, 49, 21, 14, 50, 37, 4, 42, 41, 43, 15, 28, 20, 34, 40]),
  ([27, 28, 33], [0, 50, 22, 15, 51, 38, 5, 45, 42, 44, 16, 29, 21, 35, 41]),
  ([14, 9, 26, 28, 30], [41, 4, 16, 36, 43, 52, 39, 46, 45, 17, 22, 42]),
  ([9, 26, 30, 28], [0, 38, 35, 22, 49, 33, 27, 36, 28]),
  ([28, 33], [3, 2, 51, 0]),
  ([15, 26, 33], [52, 0, 4, 40, 37, 24, 51, 13, 29, 28, 30, 38]),
  ([26, 33], [1, 5, 53, 0, 45, 20, 40, 56, 43, 54, 50, 49, 21, 26, 46]),
  ([33], [6, 2, 0, 56, 28, 21, 57, 44, 55, 51, 50, 22, 35, 27, 41, 47]),
  ([14, 30, 8, 29], [25, 58, 45, 36, 56, 52, 23, 51]),
  ([12, 7, 15, 8], [37, 31, 45, 36]),
  ([4, 25, 7], [32, 48]),
  ([30, 27, 29], [3, 40, 2, 32, 27, 1, 43, 30, 35, 36, 0, 44, 34, 38, 29]),
  ([5, 27, 29], [4, 0, 41, 40, 29, 44, 31, 38, 37, 45, 35, 39, 30]),
  ([11, 27, 29], [0, 1, 34, 27, 63, 61, 50, 28, 55, 56]),
  ([14, 27, 29], [6, 1, 43, 0, 30, 3, 31, 57, 64, 29, 62]),
  ([27, 29], [7, 44, 3, 2, 1, 31, 4, 41, 0, 5, 47, 34]),
  ([24, 22], [40, 42]),
  ([8, 29], [9, 1, 48, 56, 33, 7, 49, 36, 0, 42, 6, 50, 40, 44, 35]),
  ([29], [10, 2, 49, 57, 0, 53, 50, 64, 26, 37, 41, 1, 51, 43]),
  ([26, 9], [0, 15, 20]),
  ([9], [12, 49, 0]),
  ([11, 15], [13, 52, 42]),
  ([13, 25], [1, 3, 39, 47, 0, 54, 38, 52, 11, 55]),
  ([23, 25], [67, 65]),
  ([25], [3, 1, 52, 13, 40, 2, 74, 61, 0]),
  ([22], [0, 8]),
  ([14, 12], [5, 1, 7, 54, 69, 30, 41, 67]),
  ([12], [6, 0, 5, 17, 43]),
  ([14], [0, 7, 45]),
  ([21], [1, 3, 48]),
  ([], [0, 1, 2, 62])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26016

theorem PEqualNP.Outside.L_lib_26016 :
∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26016.bridge PEqualNP.Outside.L_lib_26016.clList PEqualNP.Outside.L_lib_26016.steps PEqualNP.Outside.L_lib_26016.hrun
