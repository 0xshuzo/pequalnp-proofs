import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25865

def ev (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

inductive T where
  | leaf (c : ℕ)
  | br (v : ℕ) (t f : T)

def setv (ρ : ℕ → Option Bool) (v : ℕ) (b : Bool) : ℕ → Option Bool := fun u => if u = v then some b else ρ u

def pv (ρ : ℕ → Option Bool) (l : ℕ) : Option Bool := (ρ (l / 2)).map (fun b => b != (l % 2 == 1))

def mono (ρ : ℕ → Option Bool) : List ℕ → Bool
  | [] => false
  | l :: L => (pv ρ l).isSome && L.all (fun l' => pv ρ l' == pv ρ l)

def chk (F : List (List ℕ)) : (ℕ → Option Bool) → T → Bool
  | ρ, .leaf c => decide (c < F.length) && mono ρ (F.getD c [])
  | ρ, .br v t f => chk F (setv ρ v true) t && chk F (setv ρ v false) f

theorem pv_ev {ρ : ℕ → Option Bool} {A : ℕ → Bool} (hA : ∀ v b, ρ v = some b → A v = b) {l : ℕ} {x : Bool}
    (h : pv ρ l = some x) : ev A l = x := by
  unfold pv at h
  cases hρ : ρ (l / 2) with
  | none => simp [hρ] at h
  | some b =>
    simp only [hρ, Option.map_some, Option.some.injEq] at h
    unfold ev
    rw [hA _ _ hρ]
    exact h

theorem mono_sound {ρ : ℕ → Option Bool} {A : ℕ → Bool} (hA : ∀ v b, ρ v = some b → A v = b) :
    ∀ {L : List ℕ}, mono ρ L = true → ∀ l ∈ L, ∀ l' ∈ L, ev A l = ev A l'
  | [], h => by simp [mono] at h
  | l :: L, h => by
    simp only [mono, Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨x, hx⟩, hall⟩ := h
    have key : ∀ l'' ∈ l :: L, ev A l'' = x := by
      intro l'' hl''
      rcases List.mem_cons.1 hl'' with h1 | hm
      · rw [h1]; exact pv_ev hA hx
      · exact pv_ev hA ((hall l'' hm).trans hx)
    intro a ha b hb
    rw [key a ha, key b hb]

theorem chk_sound (F : List (List ℕ)) : ∀ (t : T) (ρ : ℕ → Option Bool) (A : ℕ → Bool), chk F ρ t = true →
    (∀ v b, ρ v = some b → A v = b) →
    ∃ c, c < F.length ∧ ∀ l ∈ F.getD c [], ∀ l' ∈ F.getD c [], ev A l = ev A l'
  | .leaf c, ρ, A, h, hA => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨c, h.1, mono_sound hA h.2⟩
  | .br v t f, ρ, A, h, hA => by
    simp only [chk, Bool.and_eq_true] at h
    cases hv : A v
    · refine chk_sound F f _ A h.2 (fun u b hu => ?_)
      unfold setv at hu
      split_ifs at hu with he
      · subst he; rw [hv]; exact Option.some.inj hu
      · exact hA u b hu
    · refine chk_sound F t _ A h.1 (fun u b hu => ?_)
      unfold setv at hu
      split_ifs at hu with he
      · subst he; rw [hv]; exact Option.some.inj hu
      · exact hA u b hu

theorem bad_of_chk (F : List (List ℕ)) (t : T) (h : chk F (fun _ => none) t = true) :
    ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1)) := by
  rintro ⟨A, hA⟩
  obtain ⟨c, hc, hall⟩ := chk_sound F t _ A h (fun v b hv => by simp at hv)
  obtain ⟨p, hp, q, hq, hne⟩ := hA c hc
  apply hne
  have mp : (F.getD c []).getD p 0 ∈ F.getD c [] := by
    rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp
  have mq : (F.getD c []).getD q 0 ∈ F.getD c [] := by
    rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq
  exact hall _ mp _ mq

def naeB (F : List (List ℕ)) (A : ℕ → Bool) (d : ℕ) : Bool :=
  (F.getD d []).any (fun l => (F.getD d []).any (fun l' => ev A l != ev A l'))

theorem nae_of {F : List (List ℕ)} {A : ℕ → Bool} {d : ℕ} (h : naeB F A d = true) : ∃ p : ℕ, p < (F.getD d []).length ∧ ∃ q : ℕ, q < (F.getD d []).length ∧
        (A ((F.getD d []).getD p 0 / 2) != ((F.getD d []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD d []).getD q 0 / 2) != ((F.getD d []).getD q 0 % 2 == 1)) := by
  simp only [naeB, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨l, hl, l', hl', hne⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hl
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hl'
  refine ⟨p, hp, q, hq, ?_⟩
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
  exact hne

def minB (F : List (List ℕ)) (W : List ℕ) : Bool :=
  (List.range F.length).all (fun c => (List.range F.length).all
    (fun d => d == c || naeB F (fun v => (W.getD c 0).testBit v) d))

theorem minl_of (F : List (List ℕ)) (W : List ℕ) (h : minB F W = true) :
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → ∃ p : ℕ, p < (F.getD d []).length ∧ ∃ q : ℕ, q < (F.getD d []).length ∧
        (A ((F.getD d []).getD p 0 / 2) != ((F.getD d []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD d []).getD q 0 / 2) != ((F.getD d []).getD q 0 % 2 == 1)) := by
  intro c hc
  refine ⟨fun v => (W.getD c 0).testBit v, fun d hd hdc => nae_of ?_⟩
  simp only [minB, List.all_eq_true, List.mem_range] at h
  have := h c hc d hd
  simpa [hdc] using this

def sqB (F : List (List ℕ)) : Bool :=
  (List.range F.length).all (fun c => (F.getD c []).all (fun l => decide (l / 2 < F.length))) &&
  (List.range F.length).all (fun v => (List.range F.length).any (fun c => (F.getD c []).any (fun l => l / 2 == v)))

theorem sq_of (F : List (List ℕ)) (h : sqB F = true) :
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧
      (F.getD c []).getD p 0 / 2 = v) := by
  simp only [sqB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun c hc p hp => ?_, fun v hv => ?_⟩
  · rw [List.getD_eq_getElem _ _ hp]; exact h1 c hc _ (List.getElem_mem hp)
  · obtain ⟨c, hc, l, hl, he⟩ := h2 v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hl
    exact ⟨c, hc, p, hp, by rw [List.getD_eq_getElem _ _ hp]; exact he⟩

def ontoB (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Bool :=
  (List.range Cp.length).all (fun c => (List.range F.length).any (fun d =>
    (Cp.getD c []).map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) == F.getD d []))

theorem onto_of (Cp F : List (List ℕ)) (f : ℕ → ℕ) (h : ontoB Cp F f = true) :
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧
      (Cp.getD c []).map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) = F.getD d [] := by
  simp only [ontoB, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

def Cl0 : List (List ℕ) := [[0, 2, 4], [2, 6, 8], [4, 8, 10], [8, 12, 14], [12, 16, 18], [2, 18, 20], [22, 6, 20], [22, 2, 12], [6, 4, 14], [4, 12, 20], [2, 16, 14], [6, 10, 18], [22, 4, 18], [0, 8, 20]]

def Cp0 : List (List ℕ) := [[0, 2, 4], [2, 6, 8], [4, 10, 12], [8, 14, 16], [14, 18, 20], [2, 20, 22], [24, 26, 22], [24, 2, 14], [6, 28, 16], [30, 14, 22], [2, 18, 16], [6, 32, 20], [24, 30, 20], [0, 10, 22], [26, 12, 34], [2, 26, 10], [24, 4, 34], [28, 8, 32]]

def fL : List ℕ := [0, 2, 4, 6, 8, 8, 10, 12, 14, 16, 18, 20, 22, 6, 4, 4, 10, 18]

def W0 : List ℕ := [254607, 184955, 254603, 250475, 233835, 3414, 229867, 233963, 234034, 256653, 234347, 238989, 251171, 254606, 254667, 254635, 236340, 256534]

def T0 : T := (.br 1 (.br 7 (.br 12 (.leaf 7) (.br 10 (.br 9 (.leaf 4) (.br 11 (.leaf 5) (.br 13 (.br 5 (.leaf 15) (.br 0 (.br 2 (.leaf 0) (.br 6 (.br 17 (.leaf 14) (.leaf 16)) (.leaf 2))) (.leaf 13))) (.leaf 6)))) (.br 15 (.br 11 (.leaf 9) (.br 13 (.br 5 (.leaf 15) (.br 0 (.br 2 (.leaf 0) (.br 6 (.br 17 (.leaf 14) (.leaf 16)) (.leaf 2))) (.leaf 13))) (.leaf 6))) (.leaf 12)))) (.br 10 (.br 11 (.leaf 5) (.br 15 (.br 12 (.leaf 12) (.br 13 (.br 5 (.leaf 15) (.br 0 (.br 2 (.leaf 0) (.br 6 (.br 17 (.leaf 14) (.leaf 16)) (.leaf 2))) (.leaf 13))) (.leaf 6))) (.leaf 9))) (.br 9 (.br 8 (.leaf 10) (.br 4 (.br 3 (.leaf 1) (.br 14 (.br 16 (.leaf 17) (.leaf 11)) (.leaf 8))) (.leaf 3))) (.leaf 4)))) (.br 7 (.br 10 (.br 9 (.leaf 4) (.br 8 (.br 4 (.leaf 3) (.br 3 (.br 14 (.leaf 8) (.br 16 (.leaf 11) (.leaf 17))) (.leaf 1))) (.leaf 10))) (.br 11 (.br 15 (.leaf 9) (.br 12 (.br 13 (.leaf 6) (.br 5 (.br 0 (.leaf 13) (.br 2 (.br 6 (.leaf 2) (.br 17 (.leaf 16) (.leaf 14))) (.leaf 0))) (.leaf 15))) (.leaf 12))) (.leaf 5))) (.br 12 (.br 10 (.br 15 (.leaf 12) (.br 11 (.br 13 (.leaf 6) (.br 5 (.br 0 (.leaf 13) (.br 2 (.br 6 (.leaf 2) (.br 17 (.leaf 16) (.leaf 14))) (.leaf 0))) (.leaf 15))) (.leaf 9))) (.br 9 (.br 11 (.br 13 (.leaf 6) (.br 5 (.br 0 (.leaf 13) (.br 2 (.br 6 (.leaf 2) (.br 17 (.leaf 16) (.leaf 14))) (.leaf 0))) (.leaf 15))) (.leaf 5)) (.leaf 4))) (.leaf 7))))

theorem main :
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
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 28 := by
  intro Cl hCl
  subst hCl
  intro naeL bad minl img onto sq fold
  exact ⟨Cp0, fun v => fL.getD v 0,
    ⟨sq_of Cp0 (by decide +kernel), bad_of_chk Cp0 T0 (by decide +kernel), minl_of Cp0 W0 (by decide +kernel),
      onto_of Cp0 Cl0 (fun v => fL.getD v 0) (by decide +kernel)⟩, by decide⟩

end PEqualNP.Outside.L_lib_25865

theorem PEqualNP.Outside.L_lib_25865 : (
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
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 28
  ) := by
  exact PEqualNP.Outside.L_lib_25865.main
