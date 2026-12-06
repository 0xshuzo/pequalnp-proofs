import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26777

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

def nbr : List (List Nat) := [[3, 4, 5, 7], [0, 3], [1, 4], [4, 6], [1, 3, 6, 7], [2, 4], [0, 2], [2, 4, 5]]

def steps : List (List Nat × List Nat) := [([7], [0, 3]),
  ([25], [2, 9]),
  ([0, 12], [2, 13]),
  ([13, 16], [1, 16]),
  ([11, 18], [3, 24]),
  ([2, 10], [6, 29]),
  ([12, 16, 28, 20], [16, 3]),
  ([16, 20, 28], [3, 0]),
  ([23, 28], [15, 0, 14, 3, 31]),
  ([18, 31], [18, 0, 4, 34]),
  ([31], [19, 0, 16, 6, 2, 7, 25, 12, 14, 4]),
  ([8, 20, 16], [28, 3]),
  ([8, 16], [27, 0]),
  ([16], [9, 10, 15, 7, 17, 0]),
  ([19], [0, 20]),
  ([11], [0, 10]),
  ([2], [0, 10]),
  ([1], [0, 19]),
  ([12], [0, 15]),
  ([15], [0, 24]),
  ([23], [4, 5, 43]),
  ([], [4, 1, 6, 0, 10, 39])]

theorem hrun : run (walkF nbr 1 6) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26777

theorem PEqualNP.Outside.L_lib_26777 :
let N : List (List ℕ) := [[3, 4, 5, 7], [0, 3], [1, 4], [4, 6], [1, 3, 6, 7], [2, 4], [0, 2], [2, 4, 5]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  exact PEqualNP.Outside.L_lib_26777.walkBridge PEqualNP.Outside.L_lib_26777.nbr 1 6 PEqualNP.Outside.L_lib_26777.steps PEqualNP.Outside.L_lib_26777.hrun
