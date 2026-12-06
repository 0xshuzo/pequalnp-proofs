import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26026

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

def clList : List (List Nat) := [[0, 2, 4], [2, 6, 8], [4, 8, 10], [12, 14, 16], [14, 18, 20], [22, 16, 24], [0, 26, 24], [6, 4, 12], [26, 8, 14], [28, 30, 20], [30, 12, 24], [2, 12, 18], [6, 14, 22], [4, 22, 20], [8, 16, 32], [0, 28, 32], [0, 8, 12], [4, 30, 16], [4, 14, 32], [8, 18, 24], [6, 10, 20], [26, 30, 32]]

def steps : List (List Nat × List Nat) := [([0, 31, 33], [43, 6, 32, 16, 36, 41, 3, 11, 40, 23, 7]),
  ([3, 12, 1, 26], [23, 8, 24, 9, 3, 35, 43, 14]),
  ([25, 31, 33], [1, 45, 34, 0, 13, 43, 10, 3, 28, 42, 36, 15]),
  ([15, 19, 1, 33], [29, 43, 16, 37, 10, 41, 36, 4]),
  ([14, 31, 33], [3, 47, 12, 42, 40, 7]),
  ([31, 33], [48, 4, 2, 0, 1, 24, 43, 3, 16]),
  ([15, 18, 33], [0, 46, 23, 42, 31, 25, 22, 17, 34, 4]),
  ([12, 14, 33], [1, 10, 17, 43, 15, 23, 35]),
  ([7, 8, 13, 21], [50, 37, 10]),
  ([8, 13, 14, 18, 30], [13, 28, 0, 21, 44, 36, 26]),
  ([18, 33], [4, 3, 14, 2, 0, 46, 27, 45, 39, 22]),
  ([9, 13, 33], [0, 44, 49, 47, 52, 11, 16, 40, 35, 46, 31]),
  ([13, 33], [1, 6, 45, 0, 13, 41, 3, 12, 21, 49]),
  ([33], [7, 2, 0, 23, 5, 54, 9, 29]),
  ([4, 12, 20, 15], [21, 27, 48]),
  ([8, 5, 12], [1, 31, 29, 54, 36, 25, 43]),
  ([12, 15, 19], [2, 42, 1, 0, 40, 46, 57, 36, 37, 50, 55, 21]),
  ([15, 19], [3, 0, 42, 31, 55, 47, 58, 23]),
  ([13, 19], [4, 0, 36, 51, 47, 30, 19, 53, 42, 38]),
  ([19], [5, 1, 37, 0, 22, 3, 58, 60, 29]),
  ([7, 5], [0, 49, 31, 4, 43]),
  ([14], [1, 7, 25, 39, 56, 33, 0]),
  ([9, 12], [2, 0, 8, 33, 52, 45, 43, 20, 29, 37, 46, 53, 42]),
  ([12], [3, 34, 0, 42, 39, 51, 21]),
  ([17], [0, 2, 49]),
  ([8], [0, 11, 39]),
  ([1], [0, 2, 64]),
  ([27], [1, 5, 57]),
  ([24], [1, 0, 34]),
  ([30], [1, 15, 50]),
  ([], [1, 0, 6, 62])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26026

theorem PEqualNP.Outside.L_lib_26026 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 8, 10], [12, 14, 16], [14, 18, 20], [22, 16, 24], [0, 26, 24], [6, 4, 12], [26, 8, 14], [28, 30, 20], [30, 12, 24], [2, 12, 18], [6, 14, 22], [4, 22, 20], [8, 16, 32], [0, 28, 32], [0, 8, 12], [4, 30, 16], [4, 14, 32], [8, 18, 24], [6, 10, 20], [26, 30, 32]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26026.bridge PEqualNP.Outside.L_lib_26026.clList PEqualNP.Outside.L_lib_26026.steps PEqualNP.Outside.L_lib_26026.hrun
