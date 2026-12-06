import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26027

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

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [2, 12, 14], [4, 16, 18], [0, 20, 22], [4, 24, 26], [0, 18, 8], [4, 14, 6], [16, 10, 26], [12, 28, 10], [16, 24, 6], [8, 28, 30], [6, 26, 2], [8, 22, 4], [10, 30, 18], [20, 18, 2], [20, 32, 12], [18, 26, 12], [18, 32, 22]]

def steps : List (List Nat × List Nat) := [([25, 27, 8, 33], [24, 13, 37, 3, 27, 29, 1]),
  ([6, 24, 27, 8], [11, 2, 28]),
  ([23, 2, 8, 33], [39, 8, 17, 25]),
  ([27, 8, 33], [2, 1, 34, 0, 16, 29, 5, 38, 39, 18]),
  ([2, 7, 8, 29, 33], [0, 1, 17, 30, 6, 32, 39, 12, 19, 26]),
  ([22, 3, 8], [18, 24, 9, 11, 39]),
  ([7, 8, 29, 33], [2, 1, 0, 43, 23, 12, 34, 25, 14, 11, 35]),
  ([29, 31, 33], [37, 3, 0, 8, 40, 35, 24]),
  ([6, 26, 8, 31], [20, 9, 41, 25, 14, 29, 27, 15]),
  ([18, 7, 8, 33], [5, 26, 15, 44, 24, 28, 14, 12, 38]),
  ([8, 31, 33], [6, 1, 0, 47, 43, 23, 18, 32]),
  ([19, 20, 9, 33], [36, 48, 15]),
  ([7, 31, 33], [1, 4, 32, 21, 47, 0, 27, 43, 20, 41, 17, 44, 31, 16]),
  ([13, 22, 18, 6, 33], [48, 28, 17, 34, 32, 20]),
  ([12, 18, 6, 28], [23, 31, 41, 17, 24, 38]),
  ([18, 31, 33], [2, 4, 7, 0, 50, 1, 30, 47, 36, 22]),
  ([31, 33], [8, 5, 0, 49, 4, 25, 51]),
  ([13, 19, 33], [0, 52, 5, 28, 10, 45, 18]),
  ([8, 29, 22, 33], [14, 11, 12, 30]),
  ([9, 19, 33], [1, 44, 7, 53, 21, 19, 45, 41, 31, 29, 43]),
  ([19, 33], [3, 57, 0, 31, 1]),
  ([27, 33], [4, 0, 35, 17, 48, 41, 24, 31, 45]),
  ([33], [5, 1, 36, 0, 39, 57, 50, 37, 33, 43, 42, 29, 8, 54]),
  ([26, 15, 6, 18], [40, 35, 44]),
  ([2, 4, 18], [1, 42, 39, 24, 47]),
  ([7, 3, 17, 4], [56, 54, 30]),
  ([9, 18], [3, 44, 58, 29, 1, 0, 33, 2, 47, 53, 11, 40, 56]),
  ([18], [4, 45, 0, 33, 50, 43, 42, 48, 46, 34, 30, 1]),
  ([3, 4], [5, 0, 62, 44, 64, 49, 33, 35, 57, 36, 61, 48, 56, 39]),
  ([2, 4], [1, 6, 29, 54, 42, 52, 45, 65, 34, 41, 58, 37, 62, 57, 40]),
  ([4], [1, 0]),
  ([17], [0, 3, 53]),
  ([13, 8], [0, 4, 68, 40, 65, 60, 43]),
  ([6, 2], [2, 1, 45, 43, 57]),
  ([2], [3, 6, 2, 0, 60, 36, 70, 1, 42, 54]),
  ([21], [0, 7, 69]),
  ([1], [1, 5, 55]),
  ([12], [1, 14, 53]),
  ([22], [1, 2, 42]),
  ([8], [1, 6]),
  ([], [0, 1, 9, 72])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26027

theorem PEqualNP.Outside.L_lib_26027 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [2, 12, 14], [4, 16, 18], [0, 20, 22], [4, 24, 26], [0, 18, 8], [4, 14, 6], [16, 10, 26], [12, 28, 10], [16, 24, 6], [8, 28, 30], [6, 26, 2], [8, 22, 4], [10, 30, 18], [20, 18, 2], [20, 32, 12], [18, 26, 12], [18, 32, 22]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26027.bridge PEqualNP.Outside.L_lib_26027.clList PEqualNP.Outside.L_lib_26027.steps PEqualNP.Outside.L_lib_26027.hrun
