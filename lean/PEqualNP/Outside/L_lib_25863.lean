import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25863

def lk : List (ℕ × Bool) → ℕ → Option Bool
  | [], _ => none
  | (w, b) :: ρ, v => if w = v then some b else lk ρ v

def plv (ρ : List (ℕ × Bool)) (l : ℕ) : Option Bool :=
  match lk ρ (l / 2) with
  | some a => some (a != (l % 2 == 1))
  | none => none

def conf (F : List (List ℕ)) (ρ : List (ℕ × Bool)) (c : ℕ) (b : Bool) : Bool :=
  decide (c < F.length) && (F.getD c []).all (fun x => plv ρ x == some b)

def impl (F : List (List ℕ)) (ρ : List (ℕ × Bool)) (c l : ℕ) (b : Bool) : Bool :=
  decide (c < F.length) && (F.getD c []).all (fun x => x == l || plv ρ x == some b)

def chk (F : List (List ℕ)) : ℕ → List ℕ → List (ℕ × Bool) → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | n + 1, x :: rest, ρ =>
    if x % 3 = 0 then
      (if conf F ρ (x / 3 / 2) (x / 3 % 2 == 1) then some rest else none)
    else if x % 3 = 1 then
      (if impl F ρ (x / 3 / 2 % 1024) (x / 3 / 2 / 1024) (x / 3 % 2 == 1) then
        chk F n rest ((x / 3 / 2 / 1024 / 2, (!(x / 3 % 2 == 1)) != (x / 3 / 2 / 1024 % 2 == 1)) :: ρ)
      else none)
    else
      match chk F n rest ((x / 3, false) :: ρ) with
      | some r => chk F n r ((x / 3, true) :: ρ)
      | none => none

def lv (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def Ag (A : ℕ → Bool) (ρ : List (ℕ × Bool)) : Prop := ∀ p ∈ ρ, A p.1 = p.2

def Sat (F : List (List ℕ)) (A : ℕ → Bool) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

theorem lk_mem : ∀ (ρ : List (ℕ × Bool)) (v : ℕ) (b : Bool), lk ρ v = some b → (v, b) ∈ ρ
  | [], _, _, h => by simp [lk] at h
  | (w, a) :: ρ, v, b, h => by
    unfold lk at h
    by_cases hw : w = v
    · rw [if_pos hw] at h
      cases h
      subst hw
      exact List.Mem.head _
    · rw [if_neg hw] at h
      exact List.Mem.tail _ (lk_mem ρ v b h)

theorem plv_ok (A : ℕ → Bool) (ρ : List (ℕ × Bool)) (hA : Ag A ρ) (l : ℕ) (b : Bool)
    (h : plv ρ l = some b) : lv A l = b := by
  unfold plv at h
  unfold lv
  cases hl : lk ρ (l / 2) with
  | none => rw [hl] at h; cases h
  | some a =>
    rw [hl] at h
    have hm : A (l / 2) = a := hA _ (lk_mem ρ _ a hl)
    simp only [Option.some.injEq] at h
    rw [hm]
    exact h

theorem getD_mem : ∀ (L : List ℕ) (p : ℕ), p < L.length → L.getD p 0 ∈ L
  | [], p, h => absurd h (Nat.not_lt_zero _)
  | a :: L, 0, _ => List.Mem.head _
  | a :: L, p + 1, h => List.Mem.tail _ (getD_mem L p (Nat.lt_of_succ_lt_succ h))

theorem allsame (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) (hc : c < F.length) (b : Bool)
    (hall : ∀ x ∈ F.getD c [], lv A x = b) (hS : Sat F A) : False := by
  obtain ⟨p, hp, q, hq, hne⟩ := hS c hc
  apply hne
  have h1 := hall _ (getD_mem _ p hp)
  have h2 := hall _ (getD_mem _ q hq)
  unfold lv at h1 h2
  rw [h1, h2]

theorem bool_fix (a s t : Bool) (h : (a != s) = t) : a = (t != s) := by
  cases a <;> cases s <;> cases t <;> simp_all

theorem bool_ne (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem chk_sound (F : List (List ℕ)) : ∀ (n : ℕ) (t : List ℕ) (ρ : List (ℕ × Bool)) (r : List ℕ),
    chk F n t ρ = some r → ∀ A : ℕ → Bool, Ag A ρ → Sat F A → False := by
  intro n
  induction n with
  | zero => intro t ρ r h; simp [chk] at h
  | succ n ih =>
    intro t ρ r h A hA hS
    cases t with
    | nil => simp [chk] at h
    | cons x rest =>
      simp only [chk] at h
      by_cases h0 : x % 3 = 0
      · rw [if_pos h0] at h
        by_cases h1 : conf F ρ (x / 3 / 2) (x / 3 % 2 == 1) = true
        · simp only [conf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1
          exact allsame F A _ h1.1 _ (fun z hz => plv_ok A ρ hA z _ (h1.2 z hz)) hS
        · rw [if_neg h1] at h; cases h
      rw [if_neg h0] at h
      by_cases h2 : x % 3 = 1
      · rw [if_pos h2] at h
        by_cases h3 : impl F ρ (x / 3 / 2 % 1024) (x / 3 / 2 / 1024) (x / 3 % 2 == 1) = true
        · rw [if_pos h3] at h
          simp only [impl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
            beq_iff_eq] at h3
          have key : lv A (x / 3 / 2 / 1024) ≠ (x / 3 % 2 == 1) := by
            intro hl
            refine allsame F A _ h3.1 (x / 3 % 2 == 1) ?_ hS
            intro z hz
            rcases h3.2 z hz with e | e
            · rw [e]; exact hl
            · exact plv_ok A ρ hA z _ e
          have k2 := bool_fix _ _ _ (bool_ne _ _ key)
          apply ih rest _ r h A _ hS
          intro p hp
          rcases List.mem_cons.mp hp with e | e
          · rw [e]; exact k2
          · exact hA p e
        · rw [if_neg h3] at h; cases h
      · rw [if_neg h2] at h
        split at h
        · rename_i r1 hr1
          cases hv : A (x / 3) with
          | false =>
            apply ih rest _ r1 hr1 A _ hS
            intro p hp
            rcases List.mem_cons.mp hp with e | e
            · rw [e]; exact hv
            · exact hA p e
          | true =>
            apply ih r1 _ r h A _ hS
            intro p hp
            rcases List.mem_cons.mp hp with e | e
            · rw [e]; exact hv
            · exact hA p e
        · cases h

theorem bad_of (F : List (List ℕ)) (n : ℕ) (t : List ℕ) (h : (chk F n t []).isSome = true) :
    ¬ ∃ A : ℕ → Bool, Sat F A := by
  rintro ⟨A, hS⟩
  cases e : chk F n t [] with
  | none => rw [e] at h; cases h
  | some r => exact chk_sound F n t [] r e A (fun p hp => by cases hp) hS

def cp : List (List ℕ) := [[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [34, 32, 31], [36, 39, 13], [37, 32, 39], [2, 7, 27], [1, 29, 4], [20, 10, 26], [39, 6, 19], [33, 23, 40], [22, 43, 30], [40, 22, 19], [35, 43, 31], [12, 40, 14], [2, 18, 31]]

def fl : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 20, 28, 34, 36, 28]

def wt : List (List Bool) := [[true, true, true, false, false, true, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false], [false, false, true, true, true, true, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, true], [false, false, true, false, true, true, true, false, false, true, false, true, true, false, true, false, true, false, true, false, true, true], [false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false], [false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, true, false, true, false, false, false, false], [false, true, false, false, false, true, false, true, true, false, false, false, true, true, false, true, false, true, false, false, false, false], [true, true, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false], [true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false], [false, true, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, false, false, false, false], [true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, true, false, true, false, false], [false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, false, true, false, true, false, true, true], [false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, false, true, false, false, false, true, true], [false, false, true, true, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, true, true], [true, true, false, false, false, true, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false], [false, true, false, false, false, true, false, true, true, false, true, false, false, true, false, true, false, true, false, false, false, false], [false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, false, true, false, false, true, true, true], [true, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, true, false, false, true, false, true], [true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, true], [true, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, true, false, false, true, true, true], [true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, false], [false, false, true, false, true, true, true, true, false, true, false, true, true, false, true, false, true, false, true, false, true, true], [true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false]]

def tk : List ℕ := [2, 5, 30724, 178258, 11, 47, 196651, 208954, 264310, 135271, 245857, 116848, 239707, 227398, 79936, 86140, 15, 110719, 239707, 20, 221248, 196678, 208951, 264307, 135274, 245869, 99, 92176, 245884, 135277, 202849, 264298, 215155, 54, 165961, 98344, 116758, 147487, 122932, 61525, 55303, 141337, 245869, 202852, 184366, 208954, 264295, 117, 26, 116758, 190594, 35, 245869, 202852, 36910, 165964, 239707, 172069, 227398, 79936, 86140, 15, 264298, 215155, 196663, 245857, 36910, 165964, 239707, 172069, 227398, 79936, 86140, 15, 147490, 122929, 17, 11, 55306, 141340, 165964, 29, 245872, 202849, 184363, 208951, 264298, 114, 239707, 190594, 264298, 215155, 196663, 227398, 245857, 79936, 86140, 15, 47, 110722, 239710, 20, 92173, 245881, 135280, 49180, 202852, 264295, 215158, 57, 221245, 196675, 208954, 264310, 135271, 245872, 96, 196654, 208951, 264307, 135274, 49180, 245860, 116845, 239710, 227395, 79933, 86137, 12, 159832, 172072, 43084, 24658, 55303, 47, 110722, 239710, 20, 92173, 245881, 135280, 202852, 264295, 215158, 57, 221245, 196675, 208954, 264310, 135271, 245872, 96, 196654, 208951, 264307, 135274, 245860, 116845, 239710, 227395, 79933, 86137, 12, 5, 26, 147487, 122932, 17, 159829, 172069, 43081, 24655, 55306, 47, 196651, 208954, 264310, 135271, 245857, 116848, 239707, 227398, 79936, 86140, 15, 110719, 239707, 20, 221248, 196678, 208951, 264307, 135274, 245869, 99, 92176, 245884, 135277, 202849, 264298, 215155, 54, 11, 47, 196651, 208954, 264310, 135271, 49177, 245857, 116848, 239707, 227398, 79936, 86140, 15, 110719, 239707, 20, 221248, 196678, 208951, 264307, 135274, 245869, 99, 92176, 245884, 135277, 49177, 202849, 264298, 215155, 54, 55303, 141337, 165961, 29, 239710, 190591, 264295, 215158, 196666, 227395, 245860, 79933, 86137, 12, 245869, 202852, 184366, 208954, 264295, 117, 116755, 190591, 35, 264295, 215158, 196666, 245860, 36907, 165961, 239710, 172072, 227395, 79933, 86137, 12, 245872, 202849, 36907, 165961, 239710, 172072, 227395, 79933, 86137, 12, 30721, 178255, 11, 165964, 98341, 116755, 147490, 122929, 61528, 55306, 141340, 245872, 202849, 184363, 208951, 264298, 114, 47, 110722, 239710, 20, 92173, 245881, 135280, 202852, 264295, 215158, 57, 221245, 196675, 208954, 264310, 135271, 245872, 96, 196654, 208951, 264307, 135274, 245860, 116845, 239710, 227395, 79933, 86137, 12]

theorem sqOK : (∀ c : ℕ, c < cp.length → ∀ p : ℕ, p < (cp.getD c []).length → (cp.getD c []).getD p 0 / 2 < cp.length) ∧
    (∀ v : ℕ, v < cp.length → ∃ c : ℕ, c < cp.length ∧ ∃ p : ℕ, p < (cp.getD c []).length ∧ (cp.getD c []).getD p 0 / 2 = v) := by
  decide +kernel

theorem tkOK : (chk cp 24 tk []).isSome = true := by
  decide +kernel

theorem badOK : ¬ ∃ A : ℕ → Bool, Sat cp A := bad_of cp 24 tk tkOK

theorem minW : ∀ c : ℕ, c < cp.length → ∀ d : ℕ, d < cp.length → d ≠ c →
    ∃ p : ℕ, p < (cp.getD d []).length ∧ ∃ q : ℕ, q < (cp.getD d []).length ∧
    ((fun v => (wt.getD c []).getD v false) ((cp.getD d []).getD p 0 / 2) != ((cp.getD d []).getD p 0 % 2 == 1)) ≠
    ((fun v => (wt.getD c []).getD v false) ((cp.getD d []).getD q 0 / 2) != ((cp.getD d []).getD q 0 % 2 == 1)) := by
  decide +kernel

theorem ontoOK : ∀ c : ℕ, c < cp.length → ∃ d : ℕ, d < ([[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [20, 32, 31], [28, 35, 13], [29, 32, 35], [2, 7, 27], [1, 29, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 29, 30], [36, 22, 19], [21, 29, 31], [12, 36, 14], [2, 18, 31]]).length ∧
    (cp.getD c []).map (fun l => 2 * ((fun v => fl.getD v 0) (l / 2) / 2) + ((fun v => fl.getD v 0) (l / 2) % 2 + l % 2) % 2) = ([[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [20, 32, 31], [28, 35, 13], [29, 32, 35], [2, 7, 27], [1, 29, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 29, 30], [36, 22, 19], [21, 29, 31], [12, 36, 14], [2, 18, 31]]).getD d [] := by
  decide +kernel

end PEqualNP.Outside.L_lib_25863

theorem PEqualNP.Outside.L_lib_25863 :
    ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [20, 32, 31], [28, 35, 13], [29, 32, 35], [2, 7, 27], [1, 29, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 29, 30], [36, 22, 19], [21, 29, 31], [12, 36, 14], [2, 18, 31]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 44 := by
  intro Cl hCl
  subst hCl
  exact ⟨PEqualNP.Outside.L_lib_25863.cp, fun v => PEqualNP.Outside.L_lib_25863.fl.getD v 0,
    ⟨PEqualNP.Outside.L_lib_25863.sqOK, PEqualNP.Outside.L_lib_25863.badOK, fun c hc => ⟨fun v => (PEqualNP.Outside.L_lib_25863.wt.getD c []).getD v false, PEqualNP.Outside.L_lib_25863.minW c hc⟩,
      PEqualNP.Outside.L_lib_25863.ontoOK⟩, by decide⟩
