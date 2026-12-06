import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26119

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

def Cl0 : List (List ℕ) := [[0, 2, 4], [0, 3, 6], [0, 5, 8], [2, 6, 8], [4, 7, 8], [0, 2, 5, 7, 9]]

def T0 : T := (.br 0 (.br 1 (.br 2 (.leaf 0) (.br 3 (.br 4 (.leaf 2) (.leaf 4)) (.br 4 (.leaf 2) (.leaf 5)))) (.br 2 (.br 3 (.leaf 1) (.br 4 (.leaf 4) (.leaf 3))) (.br 3 (.leaf 1) (.br 4 (.leaf 2) (.leaf 3))))) (.br 1 (.br 2 (.br 3 (.br 4 (.leaf 3) (.leaf 2)) (.leaf 1)) (.br 3 (.br 4 (.leaf 3) (.leaf 4)) (.leaf 1))) (.br 2 (.br 3 (.br 4 (.leaf 5) (.leaf 2)) (.br 4 (.leaf 4) (.leaf 2))) (.leaf 0))))

def W0 : List ℕ := [7, 2, 12, 1, 10, 3]

def len (c : ℕ) : ℕ := (Cl0.getD c []).length

def V (c p : ℕ) : ℕ := (Cl0.getD c []).getD p 0 / 2

def sg (c p : ℕ) : Bool := (Cl0.getD c []).getD p 0 % 2 == 1

def pls : List (List (ℕ × ℕ)) := [[(0, 0), (1, 0), (2, 0), (5, 0)], [(0, 1), (1, 1), (3, 0), (5, 1)], [(0, 2), (2, 1), (4, 0), (5, 2)], [(1, 2), (3, 1), (4, 1), (5, 3)], [(2, 2), (3, 2), (4, 2), (5, 4)]]

def pl (v i : ℕ) : ℕ × ℕ := (pls.getD v []).getD i (0, 0)

def hit (v : ℕ) (b : ℕ → Bool) (c p : ℕ) : Bool := (List.range 4).any (fun i => pl v i == (c, p) && b i)

def nv (v : ℕ) (b : ℕ → Bool) (c p : ℕ) : ℕ := if hit v b c p = true then 5 else V c p

def cutSat (v : ℕ) (b : ℕ → Bool) (B : ℕ) : Bool :=
  (List.range 6).all (fun c => (List.range (len c)).any (fun p => (List.range (len c)).any (fun q =>
    (B.testBit (nv v b c p) != sg c p) != (B.testBit (nv v b c q) != sg c q))))

def tblL : List ℕ := [0, 7, 13, 13, 17, 19, 17, 29, 3, 3, 13, 13, 3, 3, 17, 0, 0, 7, 2, 7, 26, 15, 18, 30, 3, 3, 2, 3, 26, 15, 18, 0, 0, 7, 12, 7, 20, 7, 20, 7, 28, 15, 12, 14, 20, 21, 20, 0, 0, 13, 26, 29, 10, 9, 10, 11, 28, 13, 26, 28, 10, 9, 10, 0, 0, 17, 26, 19, 20, 17, 30, 19, 28, 17, 26, 26, 20, 17, 28, 0]

def bm (b0 b1 b2 b3 : Bool) : ℕ := b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat

def bf (b0 b1 b2 b3 : Bool) : ℕ → Bool := fun i => [b0, b1, b2, b3].getD i false

theorem cuts_ok : ∀ v, v < 5 → ∀ b0 b1 b2 b3 : Bool, (b0 || b1 || b2 || b3) = true →
    (b0 && b1 && b2 && b3) = false → cutSat v (bf b0 b1 b2 b3) (tblL.getD (v * 16 + bm b0 b1 b2 b3) 0) = true := by
  decide +kernel

theorem V_lt : ∀ c, c < 6 → ∀ p, p < len c → V c p < 5 := by decide +kernel

theorem place_in : ∀ c, c < 6 → ∀ p, p < len c → (List.range 4).any (fun i => pl (V c p) i == (c, p)) = true := by
  decide +kernel

def Ucp (Cp : List (List ℕ)) (c p : ℕ) : ℕ := (Cp.getD c []).getD p 0 / 2

theorem nocut (Cp : List (List ℕ)) (g : ℕ → ℕ) (hlen : Cp.length = Cl0.length)
    (hmap : ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = Cl0.getD c [])
    (hsq2 : ∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧
      (Cp.getD c []).getD p 0 / 2 = v) :
    ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧ ∃ q : ℕ, q < (Cp.getD c []).length ∧
        (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1)) := by
  have h6 : Cp.length = 6 := by rw [hlen]; rfl
  have hL : ∀ c, c < 6 → (Cp.getD c []).length = len c := fun c hc => by
    have := congrArg List.length (hmap c (by omega))
    simpa [len] using this
  have hF : ∀ c, c < 6 → ∀ p, p < len c →
      g (Ucp Cp c p) = V c p ∧ ((Cp.getD c []).getD p 0 % 2 == 1) = sg c p := by
    intro c hc p hp
    have hp' : p < (Cp.getD c []).length := by rw [hL c hc]; exact hp
    have e := congrArg (fun L => L.getD p 0) (hmap c (by omega))
    rw [List.getD_eq_getElem _ _ (by simpa using hp'), List.getElem_map, ← List.getD_eq_getElem _ 0 hp'] at e
    simp only [Ucp, V, sg, ← e]
    constructor
    · omega
    · have h2 : (2 * g ((Cp.getD c []).getD p 0 / 2) + (Cp.getD c []).getD p 0 % 2) % 2 =
          (Cp.getD c []).getD p 0 % 2 := by omega
      rw [h2]
  have hmaps : ∀ u ∈ Finset.range 6, g u ∈ Finset.range 5 := by
    intro u hu
    obtain ⟨c, hc, p, hp, hU⟩ := hsq2 u (by simp at hu; omega)
    have hc6 : c < 6 := by omega
    have hp' : p < len c := by rw [← hL c hc6]; exact hp
    have := (hF c hc6 p hp').1
    simp only [Ucp] at this
    rw [hU] at this
    rw [Finset.mem_range, this]
    exact V_lt c hc6 p hp'
  obtain ⟨u1, hu1, u2, hu2, hne, hgeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  have hu1' : u1 < 6 := by simpa using hu1
  have hu2' : u2 < 6 := by simpa using hu2
  have hv5 : g u1 < 5 := by simpa using hmaps u1 hu1

  let b : ℕ → Bool := fun i => decide (Ucp Cp (pl (g u1) i).1 (pl (g u1) i).2 = u1)
  have hbf : ∀ i, i < 4 → bf (b 0) (b 1) (b 2) (b 3) i = b i := by
    intro i hi; interval_cases i <;> rfl
  have hhit : ∀ c, c < 6 → ∀ p, p < len c → (hit (g u1) (bf (b 0) (b 1) (b 2) (b 3)) c p = true ↔ Ucp Cp c p = u1) := by
    intro c hc p hp
    constructor
    · intro h
      simp only [hit, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨i, hi, hpl, hb⟩ := h
      rw [hbf i hi] at hb
      simp only [b, decide_eq_true_eq] at hb
      rw [hpl] at hb
      exact hb
    · intro h
      have hV : V c p = g u1 := by rw [← (hF c hc p hp).1, h]
      have hin := place_in c hc p hp
      rw [hV] at hin
      simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hin
      obtain ⟨i, hi, hpl⟩ := hin
      simp only [hit, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      refine ⟨i, hi, hpl, ?_⟩
      rw [hbf i hi]
      simp only [b, decide_eq_true_eq]
      rw [hpl]
      exact h
  obtain ⟨c1, hc1, p1, hp1, hU1⟩ := hsq2 u1 (by omega)
  obtain ⟨c2, hc2, p2, hp2, hU2⟩ := hsq2 u2 (by omega)
  have hc1' : c1 < 6 := by omega
  have hc2' : c2 < 6 := by omega
  have hp1' : p1 < len c1 := by rw [← hL c1 hc1']; exact hp1
  have hp2' : p2 < len c2 := by rw [← hL c2 hc2']; exact hp2
  have hor : (b 0 || b 1 || b 2 || b 3) = true := by
    have h := (hhit c1 hc1' p1 hp1').2 hU1
    simp only [hit, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨i, hi, _, hb⟩ := h
    rw [hbf i hi] at hb
    interval_cases i <;> simp [hb]
  have hand : (b 0 && b 1 && b 2 && b 3) = false := by
    have hV2 : V c2 p2 = g u1 := by
      rw [← (hF c2 hc2' p2 hp2').1]; simp only [Ucp]; rw [hU2, hgeq]
    have hin := place_in c2 hc2' p2 hp2'
    rw [hV2] at hin
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hin
    obtain ⟨j, hj, hpl⟩ := hin
    have hbj : b j = false := by
      simp only [b, decide_eq_false_iff_not]
      rw [hpl]; simp only [Ucp]; rw [hU2]; exact fun h => hne h.symm
    interval_cases j <;> simp [hbj]
  have hB := cuts_ok (g u1) hv5 (b 0) (b 1) (b 2) (b 3) hor hand
  set B := tblL.getD (g u1 * 16 + bm (b 0) (b 1) (b 2) (b 3)) 0 with hBdef
  let A : ℕ → Bool := fun w => if w = u1 then B.testBit 5 else B.testBit (g w)
  refine ⟨A, fun c hc => ?_⟩
  have hc6 : c < 6 := by omega
  have hA : ∀ p, p < len c → A ((Cp.getD c []).getD p 0 / 2) =
      B.testBit (nv (g u1) (bf (b 0) (b 1) (b 2) (b 3)) c p) := by
    intro p hp
    by_cases h : (Cp.getD c []).getD p 0 / 2 = u1
    · have hh : hit (g u1) (bf (b 0) (b 1) (b 2) (b 3)) c p = true := (hhit c hc6 p hp).2 h
      simp only [A, nv, hh, h, if_true]
    · have hh : ¬ hit (g u1) (bf (b 0) (b 1) (b 2) (b 3)) c p = true := fun h' => h ((hhit c hc6 p hp).1 h')
      have hg : g ((Cp.getD c []).getD p 0 / 2) = V c p := (hF c hc6 p hp).1
      simp only [A, nv, hh, h, if_false, hg]
      rfl
  simp only [cutSat, List.all_eq_true, List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hB
  obtain ⟨p, hp, q, hq, hpq⟩ := hB c hc6
  refine ⟨p, by rw [hL c hc6]; exact hp, q, by rw [hL c hc6]; exact hq, ?_⟩
  rw [hA p hp, hA q hq, (hF c hc6 p hp).2, (hF c hc6 q hq).2]
  intro h
  apply hpq
  simpa using h

theorem main :
  ∃ (Cl : List (List ℕ)) (n : ℕ),
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
      Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
    let has : ℕ → ℕ → Prop := fun c v => ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v
    n ≤ 5 ∧ Cl.length = n + 1 ∧ bad Cl ∧ minl Cl ∧
    (∀ c : ℕ, c < Cl.length → (3 ≤ (Cl.getD c []).length ∧
       (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
          (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
    (∀ v : ℕ, v < n → ∃ c1 c2 c3 : ℕ, c1 < c2 ∧ c2 < c3 ∧ c3 < Cl.length ∧ has c1 v ∧ has c2 v ∧ has c3 v) ∧
    (¬ ∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp) := by
  refine ⟨Cl0, 5, ?_⟩
  intro naeL bad minl sq cutting has
  refine ⟨by norm_num, rfl, bad_of_chk Cl0 T0 (by decide +kernel), minl_of Cl0 W0 (by decide +kernel),
    by decide +kernel, ?_, ?_⟩
  · intro v hv
    interval_cases v
    · exact ⟨0, 1, 2, by decide, by decide, by decide, ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩
    · exact ⟨0, 1, 3, by decide, by decide, by decide, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩
    · exact ⟨0, 2, 4, by decide, by decide, by decide, ⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩
    · exact ⟨1, 3, 4, by decide, by decide, by decide, ⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩
    · exact ⟨2, 3, 4, by decide, by decide, by decide, ⟨2, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨2, by decide, by decide⟩⟩
  · rintro ⟨Cp, g, ⟨hlen, hmap⟩, ⟨_, hsq2⟩, hbad⟩
    exact hbad (nocut Cp g hlen hmap hsq2)

end PEqualNP.Outside.L_lib_26119

theorem PEqualNP.Outside.L_lib_26119 : (
  ∃ (Cl : List (List ℕ)) (n : ℕ),
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
      Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
    let has : ℕ → ℕ → Prop := fun c v => ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v
    n ≤ 5 ∧ Cl.length = n + 1 ∧ bad Cl ∧ minl Cl ∧
    (∀ c : ℕ, c < Cl.length → (3 ≤ (Cl.getD c []).length ∧
       (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
          (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
    (∀ v : ℕ, v < n → ∃ c1 c2 c3 : ℕ, c1 < c2 ∧ c2 < c3 ∧ c3 < Cl.length ∧ has c1 v ∧ has c2 v ∧ has c3 v) ∧
    (¬ ∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp)
  ) := by
  exact PEqualNP.Outside.L_lib_26119.main
