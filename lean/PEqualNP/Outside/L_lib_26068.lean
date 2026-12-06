import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26068

def litR (k : ℕ) (v : List Bool) (l : ℕ) : Bool := v.getD (k - 1 - l / 2) false != (l % 2 == 1)

def dead (Cp : List (List ℕ)) (k : ℕ) (v : List Bool) : Bool :=
  Cp.any fun cl => cl.all fun l => decide (l / 2 < k) && (litR k v l == litR k v (cl.headD 0))

def chk (Cp : List (List ℕ)) : ℕ → ℕ → List Bool → Bool
  | 0, k, v => dead Cp k v
  | f + 1, k, v => dead Cp k v || (chk Cp f (k + 1) (false :: v) && chk Cp f (k + 1) (true :: v))

theorem dead_sound (Cp : List (List ℕ)) (k : ℕ) (v : List Bool) (hd : dead Cp k v = true)
    (A : ℕ → Bool) (hA : ∀ j, j < k → A j = v.getD (k - 1 - j) false) :
    ¬ ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧ ∃ q : ℕ, q < (Cp.getD c []).length ∧
      (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1)) := by
  intro hgood
  simp only [dead, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨cl, hcl, hall⟩ := hd
  obtain ⟨c, hc, hcc⟩ := List.getElem_of_mem hcl
  have hgd : Cp.getD c [] = cl := by rw [List.getD_eq_getElem _ _ hc, hcc]
  obtain ⟨p, hp, q, hq, hne⟩ := hgood c hc
  rw [hgd] at hp hq hne
  have key : ∀ r, r < cl.length → (A (cl.getD r 0 / 2) != (cl.getD r 0 % 2 == 1)) = litR k v (cl.headD 0) := by
    intro r hr
    have hmem : cl.getD r 0 ∈ cl := by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨hlt, heq⟩ := hall _ hmem
    rw [← heq, litR, hA _ hlt]
  exact hne ((key p hp).trans (key q hq).symm)

theorem chk_sound (Cp : List (List ℕ)) : ∀ (f k : ℕ) (v : List Bool), chk Cp f k v = true →
    ∀ A : ℕ → Bool, (∀ j, j < k → A j = v.getD (k - 1 - j) false) →
    ¬ ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧ ∃ q : ℕ, q < (Cp.getD c []).length ∧
      (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1)) := by
  intro f
  induction f with
  | zero =>
    intro k v h A hA
    exact dead_sound Cp k v h A hA
  | succ f ih =>
    intro k v h A hA
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h0, h1⟩
    · exact dead_sound Cp k v h A hA
    · have hstep : chk Cp f (k + 1) (A k :: v) = true := by
        cases hk : A k
        · exact h0
        · exact h1
      refine ih (k + 1) (A k :: v) hstep A ?_
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have e : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        rw [e, List.getD_cons_succ]
        exact hA j hlt
      · simp

def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBools k).flatMap fun t => [false :: t, true :: t]

theorem mem_allBools : ∀ s : List Bool, s ∈ allBools s.length := by
  intro s
  induction s with
  | nil => simp [allBools]
  | cons b t ih =>
    simp only [List.length_cons, allBools, List.mem_flatMap]
    exact ⟨t, ih, by cases b <;> simp⟩

def evT (x : ℕ) (b : Bool) (w l : ℕ) : Bool :=
  (w.testBit (l / 2) != (l % 2 == 1)) != (b && (l / 2 == x))

def goodT (F : List (List ℕ)) (x : ℕ) (s : List Bool) (w : ℕ) : Bool :=
  (List.range F.length).all fun c =>
    (List.range (F.getD c []).length).any fun p => (List.range (F.getD c []).length).any fun q =>
      evT x (s.getD c true) w ((F.getD c []).getD p 0) != evT x (s.getD c true) w ((F.getD c []).getD q 0)

def hasV (F : List (List ℕ)) (c x : ℕ) : Bool :=
  (List.range (F.getD c []).length).any fun p => (F.getD c []).getD p 0 / 2 == x

def mixed (F : List (List ℕ)) (x : ℕ) (s : List Bool) : Bool :=
  ((List.range F.length).any fun c => hasV F c x && s.getD c true) &&
  ((List.range F.length).any fun c => hasV F c x && !(s.getD c true))

def chkTw (F : List (List ℕ)) (n : ℕ) (cands : List ℕ) : Bool :=
  (List.range n).all fun x => (allBools F.length).all fun s =>
    bif mixed F x s then cands.any (goodT F x s) else true

theorem tw_sound (F : List (List ℕ)) (n : ℕ) (cands : List ℕ) (hchk : chkTw F n cands = true)
    (x : ℕ) (g : ℕ → Bool) (hx : x < n)
    (h1 : ∃ c : ℕ, c < F.length ∧ g c = true ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = x)
    (h0 : ∃ c : ℕ, c < F.length ∧ g c = false ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = x) :
    ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      ((A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) != (g c && ((F.getD c []).getD p 0 / 2 == x))) ≠
      ((A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1)) != (g c && ((F.getD c []).getD q 0 / 2 == x))) := by
  obtain ⟨s, hs⟩ : ∃ s : List Bool, s = (List.range F.length).map g := ⟨_, rfl⟩
  have hslen : s.length = F.length := by rw [hs, List.length_map, List.length_range]
  have hsc : ∀ c : ℕ, c < F.length → s.getD c true = g c := by
    intro c hc
    have hc2 : c < s.length := by rw [hslen]; exact hc
    rw [List.getD_eq_getElem _ _ hc2]
    subst hs
    rw [List.getElem_map, List.getElem_range]
  have hsm : s ∈ allBools F.length := by
    have h := mem_allBools s
    rw [hslen] at h
    exact h
  have hmixed : mixed F x s = true := by
    obtain ⟨c1, hc1, hg1, p1, hp1, hx1⟩ := h1
    obtain ⟨c0, hc0, hg0, p0, hp0, hx0⟩ := h0
    simp only [mixed, Bool.and_eq_true, List.any_eq_true, List.mem_range, hasV, beq_iff_eq,
      Bool.not_eq_true']
    refine ⟨⟨c1, hc1, ⟨p1, hp1, hx1⟩, ?_⟩, ⟨c0, hc0, ⟨p0, hp0, hx0⟩, ?_⟩⟩
    · rw [hsc c1 hc1]; exact hg1
    · rw [hsc c0 hc0]; exact hg0
  have hall := hchk
  simp only [chkTw, List.all_eq_true, List.mem_range] at hall
  have h2 := hall x hx s hsm
  rw [hmixed, Bool.cond_true] at h2
  obtain ⟨w, _, hwg⟩ := List.any_eq_true.mp h2
  simp only [goodT, List.all_eq_true, List.mem_range, List.any_eq_true, bne_iff_ne] at hwg
  refine ⟨fun v => w.testBit v, ?_⟩
  intro c hc
  obtain ⟨p, hp, q, hq, hpq⟩ := hwg c hc
  rw [hsc c hc] at hpq
  exact ⟨p, hp, q, hq, hpq⟩

end PEqualNP.Outside.L_lib_26068

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_26068 : (
  ¬ (∀ (Cl : List (List ℕ)) (n : ℕ),
    let m : ℕ := Cl.length
    let len : ℕ → ℕ := fun c => (Cl.getD c []).length
    let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
    let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
      ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
        (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
    n = 7 →
    (∀ c : ℕ, c < m → ((len c = 3) ∧
       (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) →
    (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
    (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
    (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
    m = n + 1 →
    ∃ (x : ℕ) (g : ℕ → Bool), x < n ∧
      (∃ c : ℕ, c < m ∧ g c = true ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = x) ∧
      (∃ c : ℕ, c < m ∧ g c = false ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = x) ∧
      (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
         ((A (lit c p / 2) != (lit c p % 2 == 1)) != (g c && (lit c p / 2 == x))) ≠
         ((A (lit c q / 2) != (lit c q % 2 == 1)) != (g c && (lit c q / 2 == x)))))
  ) := by
  intro h
  have h1 := h [[0, 2, 4], [0, 3, 5], [2, 7, 9], [2, 6, 10], [2, 7, 13], [4, 9, 10], [4, 10, 13], [8, 10, 12]] 7
  dsimp only at h1
  obtain ⟨x, g, hx, hm1, hm0, hbad⟩ := h1 rfl (by decide +kernel) (by decide +kernel)
    (by
      rintro ⟨A, hA⟩
      exact PEqualNP.Outside.L_lib_26068.chk_sound _ 7 0 [] (by decide +kernel) A (fun j hj => absurd hj (Nat.not_lt_zero j)) hA)
    (by
      intro c hc
      refine ⟨fun v => Nat.testBit ([31, 30, 99, 20, 51, 26, 52, 13].getD c 0) v, ?_⟩
      revert c
      decide +kernel)
    (by decide)
  exact hbad (PEqualNP.Outside.L_lib_26068.tw_sound _ 7 [10, 28, 30, 53, 59, 48, 27, 50, 21, 12, 23, 42, 29] (by decide +kernel) x g hx hm1 hm0)
