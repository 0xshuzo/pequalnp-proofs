import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25915_aux

def litVal (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

theorem litVal_not (A : ℕ → Bool) (l : ℕ) :
    litVal (fun v => !(A v)) l = !(litVal A l) := by
  simp only [litVal]
  cases A (l / 2) <;> cases (l % 2 == 1) <;> rfl

def naeL' (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    litVal A ((F.getD c []).getD p 0) ≠ litVal A ((F.getD c []).getD q 0)

theorem naeL_not (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ)
    (h : naeL' F A c) : naeL' F (fun v => !(A v)) c := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  refine ⟨p, hp, q, hq, ?_⟩
  rw [litVal_not, litVal_not]
  intro heq
  exact hpq (Bool.not_inj heq)

def img' (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def chkSq1 (F : List (List ℕ)) : Bool :=
  (List.range F.length).all (fun c =>
    let cl := F.getD c []
    (List.range cl.length).all (fun p => decide (cl.getD p 0 / 2 < F.length)))

theorem chkSq1_sound (F : List (List ℕ)) (h : chkSq1 F = true) :
    ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length →
      (F.getD c []).getD p 0 / 2 < F.length := by
  intro c hc p hp
  simp only [chkSq1, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h c hc p hp

def chkSq2 (F : List (List ℕ)) : Bool :=
  (List.range F.length).all (fun v =>
    (List.range F.length).any (fun c =>
      let cl := F.getD c []
      (List.range cl.length).any (fun p => decide (cl.getD p 0 / 2 = v))))

theorem chkSq2_sound (F : List (List ℕ)) (h : chkSq2 F = true) :
    ∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧
      ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v := by
  intro v hv
  simp only [chkSq2, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨c, hc, p, hp, heq⟩ := h v hv
  exact ⟨c, hc, p, hp, heq⟩

def chkOnto (Cp F : List (List ℕ)) (fL ds : List ℕ) : Bool :=
  (List.range Cp.length).all (fun c =>
    let d := ds.getD c 0
    decide (d < F.length) &&
    decide ((Cp.getD c []).map (img' (fun v => fL.getD v 0)) = F.getD d []))

theorem chkOnto_sound (Cp F : List (List ℕ)) (fL ds : List ℕ)
    (h : chkOnto Cp F fL ds = true) :
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧
      (Cp.getD c []).map (img' (fun v => fL.getD v 0)) = F.getD d [] := by
  intro c hc
  simp only [chkOnto, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨ds.getD c 0, h c hc⟩

def chkNaeMask (cl : List ℕ) (mask : ℕ) : Bool :=
  (List.range cl.length).any (fun p =>
    (List.range cl.length).any (fun q =>
      let lp := cl.getD p 0
      let lq := cl.getD q 0
      decide ((mask.testBit (lp / 2) != (lp % 2 == 1)) ≠
              (mask.testBit (lq / 2) != (lq % 2 == 1)))))

def chkMinl (Cp : List (List ℕ)) (wits : List ℕ) : Bool :=
  (List.range Cp.length).all (fun c =>
    let w := wits.getD c 0
    (List.range Cp.length).all (fun d =>
      decide (d = c) || chkNaeMask (Cp.getD d []) w))

theorem chkMinl_sound (Cp : List (List ℕ)) (wits : List ℕ)
    (h : chkMinl Cp wits = true) :
    ∀ c : ℕ, c < Cp.length → ∃ A : ℕ → Bool,
      ∀ d : ℕ, d < Cp.length → d ≠ c → naeL' Cp A d := by
  intro c hc
  refine ⟨fun v => (wits.getD c 0).testBit v, ?_⟩
  intro d hd hdc
  simp only [chkMinl, chkNaeMask, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h c hc d hd with rfl | ⟨p, hp, q, hq, hneq⟩
  · exact absurd rfl hdc
  · exact ⟨p, hp, q, hq, hneq⟩

inductive RefTree where
  | contra : ℕ → RefTree
  | prop : ℕ → ℕ → Bool → RefTree → RefTree
  | branch : ℕ → RefTree → RefTree → RefTree

def lookupA : List (ℕ × Bool) → ℕ → Option Bool
  | [], _ => none
  | (k, val) :: rest, v => if v == k then some val else lookupA rest v

theorem lookupA_sound (A : ℕ → Bool) :
    ∀ (assgn : List (ℕ × Bool)) (v : ℕ) (a : Bool),
      (∀ p ∈ assgn, A p.1 = p.2) → lookupA assgn v = some a → A v = a
  | [], _, _, _, h => by simp [lookupA] at h
  | (k, val) :: rest, v, a, hA, h => by
    simp only [lookupA] at h
    split_ifs at h with hvk
    · have hvk' : v = k := beq_iff_eq.mp hvk
      have ha : val = a := Option.some.inj h
      rw [hvk', ← ha]
      exact hA (k, val) List.mem_cons_self
    · exact lookupA_sound A rest v a (fun p hp => hA p (List.mem_cons_of_mem _ hp)) h

def allVal (assgn : List (ℕ × Bool)) (cl : List ℕ) (b : Bool) : Bool :=
  (List.range cl.length).all (fun p =>
    let l := cl.getD p 0
    match lookupA assgn (l / 2) with
    | some a => (a != (l % 2 == 1)) == b
    | none => false)

theorem allVal_sound (A : ℕ → Bool) (assgn : List (ℕ × Bool)) (cl : List ℕ) (b : Bool)
    (hA : ∀ p ∈ assgn, A p.1 = p.2) (h : allVal assgn cl b = true) :
    ∀ p : ℕ, p < cl.length → litVal A (cl.getD p 0) = b := by
  intro p hp
  simp only [allVal, List.all_eq_true, List.mem_range] at h
  have h1 := h p hp
  dsimp only [litVal]
  cases hlu : lookupA assgn (cl.getD p 0 / 2) with
  | none =>
    rw [hlu] at h1
    exact False.elim (Bool.false_ne_true h1)
  | some a =>
    rw [hlu] at h1
    have ha := lookupA_sound A assgn (cl.getD p 0 / 2) a hA hlu
    rw [ha]
    exact beq_iff_eq.mp h1

theorem contra_of_allVal (Cp : List (List ℕ)) (A : ℕ → Bool) (assgn : List (ℕ × Bool)) (c : ℕ)
    (_hc : c < Cp.length) (hnae : naeL' Cp A c) (hA : ∀ p ∈ assgn, A p.1 = p.2)
    (h : (allVal assgn (Cp.getD c []) false || allVal assgn (Cp.getD c []) true) = true) : False := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hnae
  simp only [Bool.or_eq_true] at h
  rcases h with hf | ht
  · have h1 := allVal_sound A assgn (Cp.getD c []) false hA hf p hp
    have h2 := allVal_sound A assgn (Cp.getD c []) false hA hf q hq
    exact hpq (h1.trans h2.symm)
  · have h1 := allVal_sound A assgn (Cp.getD c []) true hA ht p hp
    have h2 := allVal_sound A assgn (Cp.getD c []) true hA ht q hq
    exact hpq (h1.trans h2.symm)

def checkRef (Cp : List (List ℕ)) : RefTree → List (ℕ × Bool) → Bool
  | .contra c, assgn =>
      decide (c < Cp.length) &&
      (allVal assgn (Cp.getD c []) false || allVal assgn (Cp.getD c []) true)
  | .prop c v b t, assgn =>
      decide (c < Cp.length) &&
      (allVal ((v, !b) :: assgn) (Cp.getD c []) false ||
       allVal ((v, !b) :: assgn) (Cp.getD c []) true) &&
      checkRef Cp t ((v, b) :: assgn)
  | .branch v tF tT, assgn =>
      checkRef Cp tF ((v, false) :: assgn) &&
      checkRef Cp tT ((v, true) :: assgn)

theorem checkRef_sound (Cp : List (List ℕ)) (A : ℕ → Bool) (hnae : ∀ c : ℕ, c < Cp.length → naeL' Cp A c) :
    ∀ (t : RefTree) (assgn : List (ℕ × Bool)),
      (∀ p ∈ assgn, A p.1 = p.2) → checkRef Cp t assgn = true → False
  | .contra c, assgn, hA, h => by
    simp only [checkRef, Bool.and_eq_true, decide_eq_true_eq] at h
    exact contra_of_allVal Cp A assgn c h.1 (hnae c h.1) hA h.2
  | .prop c v b t, assgn, hA, h => by
    simp only [checkRef, Bool.and_eq_true, decide_eq_true_eq] at h
    have hvb : A v = b := by
      by_contra hne
      have hnot : A v = !b := by cases hb : b <;> cases ha : A v <;> simp_all
      have hA' : ∀ p ∈ ((v, !b) :: assgn), A p.1 = p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hnot
        · exact hA p hp'
      exact contra_of_allVal Cp A ((v, !b) :: assgn) c h.1.1 (hnae c h.1.1) hA' h.1.2
    have hA' : ∀ p ∈ ((v, b) :: assgn), A p.1 = p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hvb
      · exact hA p hp'
    exact checkRef_sound Cp A hnae t ((v, b) :: assgn) hA' h.2
  | .branch v tF tT, assgn, hA, h => by
    simp only [checkRef, Bool.and_eq_true] at h
    cases hv : A v with
    | false =>
      have hA' : ∀ p ∈ ((v, false) :: assgn), A p.1 = p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hv
        · exact hA p hp'
      exact checkRef_sound Cp A hnae tF ((v, false) :: assgn) hA' h.1
    | true =>
      have hA' : ∀ p ∈ ((v, true) :: assgn), A p.1 = p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hv
        · exact hA p hp'
      exact checkRef_sound Cp A hnae tT ((v, true) :: assgn) hA' h.2

theorem bad_of_checkRef (Cp : List (List ℕ)) (t : RefTree)
    (h : checkRef Cp t [(0, false)] = true) :
    ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → naeL' Cp A c := by
  rintro ⟨A, hnae⟩
  cases h0 : A 0 with
  | false =>
    have hA : ∀ p ∈ ([(0, false)] : List (ℕ × Bool)), A p.1 = p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact h0
    exact checkRef_sound Cp A hnae t [(0, false)] hA h
  | true =>
    have hA : ∀ p ∈ ([(0, false)] : List (ℕ × Bool)), (!(A p.1)) = p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; rw [hp, h0]; rfl
    exact checkRef_sound Cp (fun v => !(A v)) (fun c hc => naeL_not Cp A c (hnae c hc)) t [(0, false)] hA h

def clData : List (List ℕ) := [[0, 2, 4], [2, 6, 8], [4, 8, 10], [8, 12, 14], [12, 16, 18], [2, 18, 20], [22, 6, 20], [22, 2, 12], [6, 4, 14], [4, 12, 20], [2, 16, 14], [6, 10, 18], [22, 4, 18], [0, 8, 20]]
def cpData : List (List ℕ) := [[30, 2, 0], [4, 18, 6], [18, 8, 10], [6, 10, 12], [18, 0, 14], [16, 8, 14], [16, 18, 30], [8, 12, 0], [4, 10, 14], [18, 22, 24], [20, 24, 26], [24, 30, 28], [22, 20, 28], [18, 2, 28], [22, 26, 0], [32, 34, 36], [34, 38, 40], [34, 0, 42], [44, 38, 42], [44, 34, 30], [36, 30, 42], [44, 36, 0], [32, 40, 42]]
def fData : List ℕ := [18, 16, 0, 4, 6, 8, 10, 20, 22, 2, 4, 6, 8, 10, 14, 12, 0, 2, 4, 6, 8, 20, 22]
def dsData : List ℕ := [4, 0, 1, 2, 5, 6, 7, 11, 13, 1, 2, 3, 8, 10, 11, 0, 1, 5, 6, 7, 9, 12, 13]
def witsData : List ℕ := [761151, 624157, 7764422, 624149, 7764326, 7764438, 7764182, 624213, 624153, 7748578, 7747554, 7743458, 7746530, 7762914, 7739362, 990527, 6362979, 2825535, 6887267, 7513826, 4922687, 7608163, 7411555]
def refTree : RefTree := .branch 9 (.prop 4 7 true (.branch 4 (.prop 2 5 true (.prop 7 6 true (.prop 3 3 false (.prop 1 2 true (.contra 8))))) (.prop 5 8 false (.prop 6 15 true (.branch 17 (.prop 17 21 true (.prop 20 18 false (.prop 15 16 true (.prop 21 22 true (.prop 18 19 false (.prop 16 20 true (.contra 22))))))) (.prop 19 22 false (.prop 21 18 true (.prop 15 16 false (.prop 20 21 false (.prop 18 19 true (.prop 16 20 false (.contra 22)))))))))))) (.branch 15 (.prop 0 1 true (.prop 13 14 false (.prop 11 12 true (.prop 9 11 false (.prop 12 10 true (.prop 10 13 false (.contra 14))))))) (.prop 6 8 false (.branch 4 (.prop 5 7 true (.prop 7 6 true (.branch 17 (.prop 17 21 true (.prop 20 18 false (.prop 15 16 true (.prop 21 22 true (.prop 18 19 false (.prop 16 20 true (.contra 22))))))) (.prop 19 22 false (.prop 21 18 true (.prop 15 16 false (.prop 20 21 false (.prop 18 19 true (.prop 16 20 false (.contra 22)))))))))) (.prop 2 5 false (.branch 17 (.prop 17 21 true (.prop 20 18 false (.prop 15 16 true (.prop 21 22 true (.prop 18 19 false (.prop 16 20 true (.contra 22))))))) (.prop 19 22 false (.prop 21 18 true (.prop 15 16 false (.prop 20 21 false (.prop 18 19 true (.prop 16 20 false (.contra 22))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_sq1 : chkSq1 cpData = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_sq2 : chkSq2 cpData = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_onto : chkOnto cpData clData fData dsData = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_minl : chkMinl cpData witsData = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_bad : checkRef cpData refTree [(0, false)] = true := by decide +kernel

theorem h_len : cpData.length ≤ 23 := by decide

end PEqualNP.Outside.L_lib_25915_aux

theorem PEqualNP.Outside.L_lib_25915 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [2, 6, 8], [4, 8, 10], [8, 12, 14], [12, 16, 18], [2, 18, 20], [22, 6, 20], [22, 2, 12], [6, 4, 14], [4, 12, 20], [2, 16, 14], [6, 10, 18], [22, 4, 18], [0, 8, 20]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 23
  ) := by
  intro Cl hCl
  subst hCl
  refine ⟨PEqualNP.Outside.L_lib_25915_aux.cpData, fun v => PEqualNP.Outside.L_lib_25915_aux.fData.getD v 0, ?_, PEqualNP.Outside.L_lib_25915_aux.h_len⟩
  refine ⟨⟨PEqualNP.Outside.L_lib_25915_aux.chkSq1_sound _ PEqualNP.Outside.L_lib_25915_aux.h_sq1,
      PEqualNP.Outside.L_lib_25915_aux.chkSq2_sound _ PEqualNP.Outside.L_lib_25915_aux.h_sq2⟩,
    PEqualNP.Outside.L_lib_25915_aux.bad_of_checkRef _ _ PEqualNP.Outside.L_lib_25915_aux.h_bad,
    PEqualNP.Outside.L_lib_25915_aux.chkMinl_sound _ _ PEqualNP.Outside.L_lib_25915_aux.h_minl,
    PEqualNP.Outside.L_lib_25915_aux.chkOnto_sound _ _ _ _ PEqualNP.Outside.L_lib_25915_aux.h_onto⟩
