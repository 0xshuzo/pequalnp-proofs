import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28113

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

def walkF (N : List (List Nat)) (a b : Nat) : List (List Nat) :=
  [[4 * a], [4 * b + 2]] ++
  (List.range N.length).map (fun v => [4 * v + 1, 4 * v + 3]) ++
  (List.range N.length).map (fun v => (4 * v + 1) :: (N.getD v []).map (fun w => 4 * w)) ++
  (List.range N.length).map (fun v => (4 * v + 3) :: (N.getD v []).map (fun w => 4 * w + 2))

theorem walkBridge (N : List (List Nat)) (a b : Nat) (steps : List (List Nat × List Nat))
    (hrun : run (walkF N a b) steps = true) :
    ¬ (∃ p q : Nat → Nat, p 0 = a ∧ q 0 = b ∧
      (∀ i : Nat, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  classical
  let A : Nat → Bool := fun y => if y % 2 = 0 then decide (∃ i, p i = y / 2) else decide (∃ j, q j = y / 2)
  have L0 : ∀ v, lt A (4 * v) = decide (∃ i, p i = v) := by
    intro v
    have h1 : 4 * v / 2 = 2 * v := by omega
    have h2 : 4 * v % 2 = 0 := by omega
    have h3 : 2 * v % 2 = 0 := by omega
    have h4 : 2 * v / 2 = v := by omega
    simp only [lt, A, h1, h2, h3, h4]
    simp
  have L1 : ∀ v, lt A (4 * v + 1) = !decide (∃ i, p i = v) := by
    intro v
    have h1 : (4 * v + 1) / 2 = 2 * v := by omega
    have h2 : (4 * v + 1) % 2 = 1 := by omega
    have h3 : 2 * v % 2 = 0 := by omega
    have h4 : 2 * v / 2 = v := by omega
    simp only [lt, A, h1, h2, h3, h4]
    simp
  have L2 : ∀ v, lt A (4 * v + 2) = decide (∃ j, q j = v) := by
    intro v
    have h1 : (4 * v + 2) / 2 = 2 * v + 1 := by omega
    have h2 : (4 * v + 2) % 2 = 0 := by omega
    have h3 : (2 * v + 1) % 2 = 1 := by omega
    have h4 : (2 * v + 1) / 2 = v := by omega
    simp only [lt, A, h1, h2, h3, h4]
    simp
  have L3 : ∀ v, lt A (4 * v + 3) = !decide (∃ j, q j = v) := by
    intro v
    have h1 : (4 * v + 3) / 2 = 2 * v + 1 := by omega
    have h2 : (4 * v + 3) % 2 = 1 := by omega
    have h3 : (2 * v + 1) % 2 = 1 := by omega
    have h4 : (2 * v + 1) / 2 = v := by omega
    simp only [lt, A, h1, h2, h3, h4]
    simp
  apply run_sound A steps (walkF N a b) _ hrun
  intro D hD
  simp only [walkF, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hD
  rcases hD with ((((hD | hD) | ⟨v, _, hD⟩) | ⟨v, _, hD⟩) | ⟨v, _, hD⟩)
  · subst hD
    exact ⟨4 * a, by simp, by rw [L0]; exact decide_eq_true ⟨0, hp0⟩⟩
  · subst hD
    exact ⟨4 * b + 2, by simp, by rw [L2]; exact decide_eq_true ⟨0, hq0⟩⟩
  · subst hD
    by_cases h : ∃ i, p i = v
    · obtain ⟨i, hi⟩ := h
      refine ⟨4 * v + 3, by simp, ?_⟩
      rw [L3]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨j, hj⟩
      exact hdis i j (hi.trans hj.symm)
    · refine ⟨4 * v + 1, by simp, ?_⟩
      rw [L1]
      simpa using h
  · subst hD
    by_cases h : ∃ i, p i = v
    · obtain ⟨i, hi⟩ := h
      refine ⟨4 * p (i + 1), ?_, ?_⟩
      · apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        exact ⟨p (i + 1), hi ▸ (hstep i).1, rfl⟩
      · rw [L0]
        exact decide_eq_true ⟨i + 1, rfl⟩
    · refine ⟨4 * v + 1, by simp, ?_⟩
      rw [L1]
      simpa using h
  · subst hD
    by_cases h : ∃ j, q j = v
    · obtain ⟨j, hj⟩ := h
      refine ⟨4 * q (j + 1) + 2, ?_, ?_⟩
      · apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        exact ⟨q (j + 1), hj ▸ (hstep j).2, rfl⟩
      · rw [L2]
        exact decide_eq_true ⟨j + 1, rfl⟩
    · refine ⟨4 * v + 3, by simp, ?_⟩
      rw [L3]
      simpa using h

def nbr : List (List Nat) := [[1, 16], [2, 9, 10], [4, 10, 11], [2, 4, 7, 8], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [3, 17], [3, 18], [3, 19], [3, 20], [3, 21], [3, 22], [0, 3]]

set_option maxHeartbeats 4000000 in
def steps : List (List Nat × List Nat) := [([3], [0, 2]),
  ([13], [2, 6]),
  ([4, 64], [2, 27]),
  ([65, 68], [1, 44]),
  ([69, 72], [2, 46]),
  ([73, 76], [3, 48]),
  ([77, 80], [4, 50]),
  ([81, 84], [5, 52]),
  ([85, 88], [6, 54]),
  ([10, 18, 30, 34], [10, 60]),
  ([35, 62], [9, 66]),
  ([63, 90], [10, 74]),
  ([60, 88], [3, 4, 5, 6, 7, 8, 9, 51, 50, 49, 48, 47, 46, 38, 16, 39, 18, 41, 42, 43, 21, 44, 2, 22]),
  ([56, 88], [0, 30, 2, 4, 5, 6, 7, 8, 9, 10, 51, 50, 49, 48, 47, 39, 17, 40, 19, 42, 3, 43, 22, 44]),
  ([44, 88], [1, 31, 3, 0, 30, 69, 5, 6, 7, 8, 9, 10, 11, 49, 48, 40, 18, 41, 4, 20]),
  ([88], [6, 7, 8, 9, 10, 11, 12, 2, 32, 4, 1, 31, 70, 0, 28, 51, 29, 52, 30, 69, 68, 67, 5, 19, 65, 27, 49, 41]),
  ([91], [0, 40]),
  ([63], [0, 5]),
  ([35], [0, 7]),
  ([84, 23, 30, 49, 76], [33, 11, 56, 34, 57, 72, 35, 73]),
  ([54, 58, 23, 30, 50], [73, 74]),
  ([59, 49, 76], [4, 3, 37, 83, 44, 13, 59, 58]),
  ([40, 8, 68], [18, 19, 56, 48]),
  ([23, 49, 76], [4, 5, 1, 78, 37, 3, 2, 46, 38, 84, 60, 45]),
  ([19, 22, 50, 72], [19, 20, 21, 30, 76, 37, 59, 51, 58, 50]),
  ([49, 76], [7, 6, 19, 20, 39, 3, 80, 1, 0, 15, 29, 2, 37, 60, 75, 38]),
  ([76], [7, 9, 8, 20, 21, 0, 62, 61, 3, 30, 53, 32, 55, 16, 35, 81, 42, 88, 49, 18, 64, 56, 57]),
  ([79], [0, 48]),
  ([80], [1, 21]),
  ([83], [0, 51]),
  ([84], [1, 22]),
  ([87], [0, 54]),
  ([59], [0, 14, 15, 94]),
  ([55], [1, 0, 3, 94]),
  ([31], [1, 15, 16, 89]),
  ([51], [1, 7, 5, 95]),
  ([23], [2, 3, 1, 0, 15]),
  ([47, 8], [9, 1, 50, 96, 57, 32, 14, 72]),
  ([18], [19, 3, 28, 42, 0, 88, 50, 15, 57, 33, 96, 58]),
  ([46], [0, 2, 3, 91]),
  ([72], [1, 4, 3, 15]),
  ([74], [1, 5, 13, 100]),
  ([], [1, 0, 62])]

set_option maxHeartbeats 4000000 in
theorem hrun : run (walkF nbr 0 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28113

theorem PEqualNP.Outside.L_lib_28113 :
let N : List (List ℕ) := [[1, 16], [2, 9, 10], [4, 10, 11], [2, 4, 7, 8], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [3, 17], [3, 18], [3, 19], [3, 20], [3, 21], [3, 22], [0, 3]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  exact PEqualNP.Outside.L_lib_28113.walkBridge PEqualNP.Outside.L_lib_28113.nbr 0 3 PEqualNP.Outside.L_lib_28113.steps PEqualNP.Outside.L_lib_28113.hrun
