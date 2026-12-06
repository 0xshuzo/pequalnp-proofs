import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26012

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

def clList : List (List Nat) := [[1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]]

def steps : List (List Nat × List Nat) := [([4, 31, 26, 37], [22, 40, 24, 30, 20, 27]),
  ([3, 5, 26, 37], [1, 21, 41, 28, 31]),
  ([35, 37, 39], [23, 40, 45, 1, 0, 41, 36, 14, 25, 13, 43, 30]),
  ([26, 31, 24, 37], [2, 1, 42, 37, 15, 14, 31, 11, 36]),
  ([20, 5, 24], [32, 12, 37]),
  ([2, 28, 27, 37], [28, 49, 23]),
  ([28, 5, 27, 31, 37], [0, 6, 46, 43, 36, 24, 33]),
  ([5, 31, 24, 37], [3, 2, 0, 17, 19, 46, 18]),
  ([31, 37, 24], [4, 0, 30, 48, 45, 32, 38, 18, 35, 26]),
  ([33, 28, 3, 30, 37], [22, 27, 49, 36, 39]),
  ([12, 4, 24], [18, 14, 43]),
  ([4, 27, 34, 24, 37], [2, 0, 28, 24, 35, 21, 1]),
  ([37, 39], [33, 9, 3, 55, 0, 58, 25, 12, 35]),
  ([30, 5, 39], [0, 56, 59, 29, 13, 19, 57, 16]),
  ([5, 32, 39], [1, 0, 51, 30, 14, 20, 17, 56, 58, 48]),
  ([32, 24, 39], [0, 4, 32, 53, 58, 52, 37]),
  ([4, 2, 33], [40, 29, 38]),
  ([24, 39], [4, 1, 64, 56, 0, 12, 28, 29, 51, 35, 61]),
  ([1, 17, 36], [34, 24]),
  ([18, 5, 39], [6, 4, 66, 1, 37, 22, 31, 0, 50, 48, 44, 51, 21, 52, 30]),
  ([5, 39], [2, 7, 5, 67, 0, 64, 34, 61, 52, 48, 29]),
  ([2, 39], [0, 8, 45, 43, 2, 64, 24, 65]),
  ([21, 39], [1, 4, 26, 54, 31]),
  ([39], [10, 5, 2, 1, 70, 38, 0, 58, 59, 33, 65, 43]),
  ([3, 36, 29], [71, 34, 66, 44]),
  ([36, 29, 4], [0, 8, 49, 67, 6, 28]),
  ([2, 37, 4], [49, 9]),
  ([29, 4], [1, 0, 37, 26, 47, 69, 54, 40, 67, 57]),
  ([2, 4], [0, 52, 1, 62, 9, 72, 31]),
  ([25, 4], [0, 1, 65, 44, 64, 33, 61, 38]),
  ([0, 4], [6, 1, 0, 19, 75, 2, 21, 20, 47, 68, 50, 57, 70, 60]),
  ([28, 4], [7, 67, 2, 1, 76, 20, 22, 21, 48, 69, 51, 0, 36, 38, 40, 32, 66, 57]),
  ([4], [4, 0]),
  ([3], [9, 0, 33, 79, 52, 70, 31, 80]),
  ([13, 23], [1, 62, 43]),
  ([33, 23], [1, 11, 0, 43, 64, 48, 76, 54, 49]),
  ([23], [2, 65, 0, 59, 17, 39, 80, 78, 70]),
  ([27, 36], [13, 4, 3, 56, 81, 83, 40, 18]),
  ([32], [4, 5, 61, 0, 72, 80, 41, 19, 84, 75]),
  ([31, 34], [15, 58, 53, 84, 30]),
  ([30], [7, 1, 86, 53]),
  ([34], [0, 1]),
  ([12], [0, 3, 83]),
  ([25], [0, 6, 75]),
  ([36], [0, 20, 89]),
  ([], [0, 1, 4, 36])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26012

theorem PEqualNP.Outside.L_lib_26012 :
∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26012.bridge PEqualNP.Outside.L_lib_26012.clList PEqualNP.Outside.L_lib_26012.steps PEqualNP.Outside.L_lib_26012.hrun
