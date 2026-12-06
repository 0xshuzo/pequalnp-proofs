import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26028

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

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]]

def steps : List (List Nat × List Nat) := [([31, 33, 35, 37], [45, 47, 3, 50, 49, 36, 14, 8, 26]),
  ([28, 30, 33, 18, 35, 26, 39], [12, 6, 45, 17, 52, 2, 10, 44, 27, 4]),
  ([33, 35, 37, 39], [47, 48, 1, 0, 52, 12, 5, 45]),
  ([35, 37, 39], [49, 48, 0, 15, 53, 52, 8, 17, 44, 29, 10, 12, 33]),
  ([5, 26, 37], [54, 9, 45, 11, 34, 13, 30, 43, 26]),
  ([2, 37, 39], [51, 0, 5, 27, 56, 44, 9]),
  ([25, 21, 4, 26], [18, 53, 50, 38, 15, 10, 22, 45]),
  ([37, 39], [53, 3, 2, 19, 30, 1, 47, 10, 54, 0, 17, 12, 22, 41, 40, 35, 20]),
  ([0, 26, 4, 39], [0, 32, 8, 17, 45, 59, 18, 24, 35]),
  ([26, 4, 39], [1, 33, 0, 43, 19, 46, 31, 60, 48, 13]),
  ([4, 39], [2, 34, 0, 41, 25, 43, 14, 61, 45, 23]),
  ([29, 23, 12, 27, 39], [0, 41, 3, 42, 44, 17, 13, 40, 60, 30]),
  ([7, 32, 39], [1, 4, 48, 33, 41, 55, 31]),
  ([12, 0, 27, 39], [2, 51, 0, 21, 26, 1]),
  ([0, 27, 39], [3, 52, 1, 6, 22, 45, 0, 62, 65, 20, 43, 33, 28, 63]),
  ([18, 2, 39], [4, 7, 34, 29, 64]),
  ([27, 39], [5, 54, 3, 1, 51, 42, 17, 0, 45, 33, 37, 22, 65, 58, 57, 18]),
  ([1, 39], [0, 6, 43, 39, 1, 68, 56, 46, 23, 58, 24, 51, 18, 61, 59, 38]),
  ([39], [7, 1, 0, 27, 69, 48, 31]),
  ([26, 5], [0, 39, 14]),
  ([20, 5, 0], [0, 58, 41, 56, 28, 51, 38, 26, 62, 50, 33]),
  ([2, 0], [21, 0, 50, 35, 70, 40, 71, 29, 32, 57]),
  ([5, 0], [3, 0, 2, 70, 35, 47, 52]),
  ([21, 12, 0], [4, 48, 36, 0, 55, 38, 56, 31, 50, 41, 39, 70]),
  ([12, 0], [1, 2, 37, 0, 27, 64, 47, 26, 69, 57, 48]),
  ([19, 0], [6, 3, 0, 73, 45, 2, 65, 70, 48]),
  ([0], [4, 3, 1, 74, 38, 0, 29, 19, 73, 41, 36, 54, 69, 49]),
  ([26, 21, 4], [0, 39, 20, 74, 32, 37, 61]),
  ([27, 3], [9, 1, 76, 63, 53]),
  ([3], [2, 10, 55, 0, 49, 1, 32, 69, 74, 52]),
  ([26], [11, 0, 3, 50, 52, 10, 2, 69, 33, 75, 53, 47, 58, 64, 37]),
  ([9], [0, 4, 66]),
  ([12], [0, 13, 57]),
  ([23], [0, 6, 72]),
  ([4], [0, 2, 38]),
  ([33], [0, 4, 73]),
  ([25], [5, 1, 2, 67, 77, 43]),
  ([20], [0, 5, 43]),
  ([10], [1, 2, 56]),
  ([19], [1, 4, 68]),
  ([31], [1, 7, 82]),
  ([14], [1, 11, 55]),
  ([28], [1, 12, 53]),
  ([35], [1, 8, 92]),
  ([37], [1, 9, 94]),
  ([], [1, 0, 5, 64])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26028

theorem PEqualNP.Outside.L_lib_26028 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26028.bridge PEqualNP.Outside.L_lib_26028.clList PEqualNP.Outside.L_lib_26028.steps PEqualNP.Outside.L_lib_26028.hrun
