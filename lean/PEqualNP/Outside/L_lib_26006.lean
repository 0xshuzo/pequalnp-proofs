import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26006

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

def clList : List (List Nat) := [[0, 2, 16], [17, 4, 12], [1, 3, 18], [19, 4, 12], [1, 2, 20], [21, 5, 12], [1, 2, 22], [23, 4, 13], [1, 2, 24], [25, 4, 14], [0, 3, 26], [27, 4, 14], [0, 2, 28], [29, 5, 14], [0, 2, 30], [31, 4, 15], [7, 8, 32], [33, 10, 12], [6, 9, 34], [35, 10, 12], [6, 8, 36], [37, 11, 12], [6, 8, 38], [39, 10, 13], [7, 8, 40], [41, 10, 14], [6, 9, 42], [43, 10, 14], [6, 8, 44], [45, 11, 14], [6, 8, 46], [47, 10, 15]]

def steps : List (List Nat × List Nat) := [([9, 41, 47], [62, 56]),
  ([3, 25, 31], [47, 41]),
  ([5, 18, 29, 37, 47], [15, 37, 33, 23]),
  ([4, 27, 31], [18, 14]),
  ([27, 29, 31, 37, 47], [0, 17, 1, 45, 2, 46, 38]),
  ([14, 43, 45], [34, 32]),
  ([31, 37, 15, 47], [21, 49, 47, 1, 4, 18, 48]),
  ([3, 17, 25], [47, 39]),
  ([5, 30, 13, 15], [51, 49, 41, 0, 22, 50]),
  ([3, 21, 29], [53, 45]),
  ([30, 13, 15], [1, 55, 47, 17, 0, 24, 16]),
  ([37, 15, 47], [42, 32, 4, 0]),
  ([8, 36, 43], [32, 70]),
  ([43, 45, 47], [7, 44, 1, 0, 70, 75, 69]),
  ([15, 42, 47], [73, 45]),
  ([9, 42, 47], [77, 41]),
  ([2, 24, 30], [30, 24]),
  ([30, 12, 14], [64, 28, 26, 20, 0, 27, 19]),
  ([3, 31, 12], [64, 28, 56, 14, 57]),
  ([0, 12, 14], [1, 0, 31, 19, 32, 20]),
  ([12, 14], [2, 1, 0, 28, 24, 29, 25]),
  ([45, 47], [7, 6, 50, 46, 5, 45, 43, 44, 0]),
  ([10, 14, 47], [1, 47, 49, 45, 6, 44, 46]),
  ([8, 35, 44], [51, 73]),
  ([14, 47], [2, 3, 1, 73, 75, 0, 86, 72]),
  ([47], [3, 0, 86, 13, 10, 82, 12, 24]),
  ([15, 13], [15, 41, 69, 67, 61, 24, 60, 68]),
  ([9, 13], [1, 0, 90, 80, 54, 79, 53]),
  ([13], [2, 1, 91, 53, 0, 58, 52]),
  ([14], [0, 8]),
  ([7, 8], [0, 1, 46, 88, 47, 89]),
  ([8], [5, 61, 0]),
  ([7], [0, 2, 3, 92, 86, 93, 87]),
  ([34], [0, 1, 51]),
  ([41], [1, 2, 90]),
  ([10], [1, 6, 54]),
  ([], [1, 0, 6, 93])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26006

theorem PEqualNP.Outside.L_lib_26006 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 16], [17, 4, 12], [1, 3, 18], [19, 4, 12], [1, 2, 20], [21, 5, 12], [1, 2, 22], [23, 4, 13], [1, 2, 24], [25, 4, 14], [0, 3, 26], [27, 4, 14], [0, 2, 28], [29, 5, 14], [0, 2, 30], [31, 4, 15], [7, 8, 32], [33, 10, 12], [6, 9, 34], [35, 10, 12], [6, 8, 36], [37, 11, 12], [6, 8, 38], [39, 10, 13], [7, 8, 40], [41, 10, 14], [6, 9, 42], [43, 10, 14], [6, 8, 44], [45, 11, 14], [6, 8, 46], [47, 10, 15]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26006.bridge PEqualNP.Outside.L_lib_26006.clList PEqualNP.Outside.L_lib_26006.steps PEqualNP.Outside.L_lib_26006.hrun
