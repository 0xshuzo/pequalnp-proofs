import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26007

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

def clList : List (List Nat) := [[1, 2, 4], [7, 2, 4], [7, 2, 5], [6, 2, 5], [9, 10, 0], [8, 11, 6], [8, 10, 12], [13, 14, 16], [9, 11, 18], [19, 14, 16], [21, 22, 14], [20, 23, 17], [20, 22, 24], [25, 26, 28], [21, 23, 30], [31, 26, 28], [33, 34, 26], [32, 35, 29], [32, 34, 36], [37, 38, 40], [33, 35, 42], [43, 38, 40], [45, 46, 38], [44, 47, 41], [49, 50, 41], [48, 51, 38], [44, 46, 52], [53, 54, 56], [45, 47, 58], [59, 54, 56], [48, 50, 7], [6, 55, 56], [48, 50, 60], [61, 54, 57]]

def steps : List (List Nat × List Nat) := [([47, 41, 53], [23, 60]),
  ([5, 0, 7], [35, 3]),
  ([4, 7], [39, 3]),
  ([0, 7], [1, 0]),
  ([8, 11], [9, 42, 0]),
  ([11, 18], [13, 0]),
  ([4, 6, 1], [6, 42]),
  ([5, 6], [42, 10]),
  ([6, 1], [1, 0]),
  ([9, 10], [13, 48, 0]),
  ([10, 12], [16, 0]),
  ([14, 16], [18, 20, 5, 0]),
  ([20, 23], [23, 56, 0]),
  ([23, 30], [27, 0]),
  ([10, 19], [56, 4]),
  ([11, 13], [55, 10]),
  ([17, 15], [57, 59, 1, 0]),
  ([21, 22], [27, 62, 0]),
  ([22, 24], [30, 0]),
  ([26, 28], [32, 34, 5, 0]),
  ([32, 35], [37, 70, 0]),
  ([35, 37], [73, 0]),
  ([22, 31], [70, 4]),
  ([23, 25], [69, 10]),
  ([29, 27], [71, 73, 1, 0]),
  ([33, 34], [41, 76, 0]),
  ([34, 43], [80, 0]),
  ([41, 39], [80, 82, 5, 0]),
  ([48, 51], [53, 86, 0]),
  ([51, 61], [95, 0]),
  ([41, 53, 59], [2, 29, 52, 92]),
  ([34, 36], [49, 5]),
  ([38, 40], [51, 53, 0, 11, 52]),
  ([47, 39, 53], [89, 93]),
  ([53, 59], [3, 1, 0, 91, 96]),
  ([46, 40, 52], [61, 92]),
  ([57, 52, 61], [69, 97]),
  ([49, 50], [61, 96, 4]),
  ([47, 58, 41], [61, 66]),
  ([52, 38, 61], [6, 9, 1, 69, 2, 70, 68, 0, 61, 65]),
  ([56, 53, 6], [71, 67]),
  ([53, 61], [11, 3, 71, 6, 0, 104, 74]),
  ([61], [12, 4, 72, 0, 5, 2, 73, 14, 71, 6, 98, 70]),
  ([56, 39], [0, 15, 110, 70, 72, 7, 99, 71]),
  ([50], [1, 76, 6]),
  ([48], [0, 16]),
  ([6], [0, 1, 110]),
  ([55, 57], [108, 110, 12]),
  ([57], [1, 113, 0]),
  ([55], [0, 6, 116]),
  ([39], [1, 6]),
  ([53], [1, 2, 78]),
  ([59], [2, 3, 81]),
  ([40], [2, 20]),
  ([47], [1, 0, 15]),
  ([45], [0, 4, 77]),
  ([], [1, 0, 4, 82])]

theorem hrun : run (naeF clList) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26007

theorem PEqualNP.Outside.L_lib_26007 :
∀ (Cl : List (List ℕ)),
  Cl = [[1, 2, 4], [7, 2, 4], [7, 2, 5], [6, 2, 5], [9, 10, 0], [8, 11, 6], [8, 10, 12], [13, 14, 16], [9, 11, 18], [19, 14, 16], [21, 22, 14], [20, 23, 17], [20, 22, 24], [25, 26, 28], [21, 23, 30], [31, 26, 28], [33, 34, 26], [32, 35, 29], [32, 34, 36], [37, 38, 40], [33, 35, 42], [43, 38, 40], [45, 46, 38], [44, 47, 41], [49, 50, 41], [48, 51, 38], [44, 46, 52], [53, 54, 56], [45, 47, 58], [59, 54, 56], [48, 50, 7], [6, 55, 56], [48, 50, 60], [61, 54, 57]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26007.bridge PEqualNP.Outside.L_lib_26007.clList PEqualNP.Outside.L_lib_26007.steps PEqualNP.Outside.L_lib_26007.hrun
