import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26045_aux

def V (F : List (List ℕ)) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))

theorem mem_V (F : List (List ℕ)) (S : Finset ℕ) (v : ℕ) :
    v ∈ V F S ↔ ∃ c ∈ S, ∃ p, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v := by
  simp [V, Finset.mem_biUnion, Finset.mem_image]

theorem V_mono (F : List (List ℕ)) {S T : Finset ℕ} (h : S ⊆ T) : V F S ⊆ V F T := by
  intro v hv
  rw [mem_V] at hv ⊢
  obtain ⟨c, hc, p, hp, e⟩ := hv
  exact ⟨c, h hc, p, hp, e⟩

section
variable (Cl Cn : List (List ℕ)) (N x : ℕ)
  (hN : ∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N)
  (hx : x < N)
  (hlen : Cn.length = Cl.length + 1)
  (hrel : ∀ d : ℕ, d < Cl.length → ((Cn.getD d []).length = (Cl.getD d []).length ∧
     ∀ p : ℕ, p < (Cl.getD d []).length →
       ((Cn.getD d []).getD p 0 = (Cl.getD d []).getD p 0 ∨
        ((Cl.getD d []).getD p 0 / 2 = x ∧ (Cn.getD d []).getD p 0 = 2 * N + (Cl.getD d []).getD p 0 % 2))))
  (hlast : Cn.getD Cl.length [] = [2 * x, 2 * N + 1])
include hN hrel

theorem B1 (X : Finset ℕ) (hX : X ⊆ Finset.range Cl.length) :
    V Cn X ⊆ insert N (V Cl X) ∧ (N ∈ V Cn X → x ∈ V Cl X) := by
  constructor
  · intro v hv
    rw [mem_V] at hv
    obtain ⟨c, hc, p, hp, e⟩ := hv
    have hcl : c < Cl.length := Finset.mem_range.mp (hX hc)
    obtain ⟨hl, hr⟩ := hrel c hcl
    rw [hl] at hp
    rcases hr p hp with h | ⟨_, h⟩
    · rw [Finset.mem_insert, mem_V]
      exact Or.inr ⟨c, hc, p, hp, by rw [← h]; exact e⟩
    · rw [Finset.mem_insert]; left; rw [← e, h]; omega
  · intro hv
    rw [mem_V] at hv
    obtain ⟨c, hc, p, hp, e⟩ := hv
    have hcl : c < Cl.length := Finset.mem_range.mp (hX hc)
    obtain ⟨hl, hr⟩ := hrel c hcl
    rw [hl] at hp
    rcases hr p hp with h | ⟨h1, _⟩
    · have := hN c hcl p hp; rw [← h] at this; omega
    · rw [mem_V]; exact ⟨c, hc, p, hp, h1⟩

omit hrel in
theorem B3 (X : Finset ℕ) (hX : X ⊆ Finset.range Cl.length) : N ∉ V Cl X := by
  intro hv
  rw [mem_V] at hv
  obtain ⟨c, hc, p, hp, e⟩ := hv
  have := hN c (Finset.mem_range.mp (hX hc)) p hp
  omega

theorem A1 (X : Finset ℕ) (hX : X ⊆ Finset.range Cl.length) :
    V Cl X ⊆ (V Cn X).image (fun v => if v = N then x else v) := by
  intro v hv
  rw [mem_V] at hv
  obtain ⟨c, hc, p, hp, e⟩ := hv
  have hcl : c < Cl.length := Finset.mem_range.mp (hX hc)
  obtain ⟨hl, hr⟩ := hrel c hcl
  have hp' : p < (Cn.getD c []).length := by rw [hl]; exact hp
  have hlt := hN c hcl p hp
  rw [Finset.mem_image]
  rcases hr p hp with h | ⟨h1, h2⟩
  · refine ⟨v, ?_, ?_⟩
    · rw [mem_V]; exact ⟨c, hc, p, hp', by rw [h]; exact e⟩
    · have : v ≠ N := by omega
      simp [this]
  · refine ⟨N, ?_, ?_⟩
    · rw [mem_V]; exact ⟨c, hc, p, hp', by rw [h2]; omega⟩
    · simp; omega

end

theorem V_last (Cl Cn : List (List ℕ)) (N x : ℕ)
    (hlast : Cn.getD Cl.length [] = [2 * x, 2 * N + 1]) (X : Finset ℕ) (v : ℕ) :
    v ∈ V Cn (insert Cl.length X) ↔ v ∈ V Cn X ∨ v = x ∨ v = N := by
  rw [mem_V, mem_V]
  constructor
  · rintro ⟨c, hc, p, hp, e⟩
    rcases Finset.mem_insert.mp hc with h | h
    · subst h
      rw [hlast] at hp e
      simp at hp
      interval_cases p <;> simp at e <;> omega
    · exact Or.inl ⟨c, h, p, hp, e⟩
  · rintro (⟨c, hc, p, hp, e⟩ | h | h)
    · exact ⟨c, Finset.mem_insert_of_mem hc, p, hp, e⟩
    · refine ⟨Cl.length, Finset.mem_insert_self _ _, 0, ?_, ?_⟩ <;> rw [hlast] <;> simp; omega
    · refine ⟨Cl.length, Finset.mem_insert_self _ _, 1, ?_, ?_⟩ <;> rw [hlast] <;> simp; omega

theorem lev_fwd (Cl Cn : List (List ℕ)) (N x : ℕ)
  (hN : ∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N)
  (hlen : Cn.length = Cl.length + 1)
  (hrel : ∀ d : ℕ, d < Cl.length → ((Cn.getD d []).length = (Cl.getD d []).length ∧
     ∀ p : ℕ, p < (Cl.getD d []).length →
       ((Cn.getD d []).getD p 0 = (Cl.getD d []).getD p 0 ∨
        ((Cl.getD d []).getD p 0 / 2 = x ∧ (Cn.getD d []).getD p 0 = 2 * N + (Cl.getD d []).getD p 0 % 2))))
  (hlast : Cn.getD Cl.length [] = [2 * x, 2 * N + 1]) (k : ℕ)
  (h : ∀ X : Finset ℕ, X ⊆ Finset.range Cl.length → X.card ≤ (V Cl X).card + k) :
    ∀ Y : Finset ℕ, Y ⊆ Finset.range Cn.length → Y.card ≤ (V Cn Y).card + k := by
  intro Y hY
  have hX : Y.erase Cl.length ⊆ Finset.range Cl.length := by
    intro c hc
    have h1 := Finset.ne_of_mem_erase hc
    have h2 := Finset.mem_range.mp (hY (Finset.mem_of_mem_erase hc))
    rw [Finset.mem_range]; omega
  have hX' := h _ hX
  have hA := A1 Cl Cn N x hN hrel _ hX
  have hB3 := B3 Cl N hN _ hX
  by_cases hL : Cl.length ∈ Y
  · have hcY : Y.card = (Y.erase Cl.length).card + 1 := (Finset.card_erase_add_one hL).symm
    have hNY : N ∈ V Cn Y := by
      rw [← Finset.insert_erase hL, V_last Cl Cn N x hlast]; right; right; rfl
    have hsub : V Cl (Y.erase Cl.length) ⊆ (V Cn Y).erase N := by
      intro v hv
      have hvN : v ≠ N := fun e => hB3 (e ▸ hv)
      obtain ⟨w, hw, e⟩ := Finset.mem_image.mp (hA hv)
      rw [Finset.mem_erase]
      refine ⟨hvN, ?_⟩
      rw [← Finset.insert_erase hL, V_last Cl Cn N x hlast]
      by_cases hwN : w = N
      · simp [hwN] at e; right; left; exact e.symm
      · simp [hwN] at e; left; rw [← e]; exact hw
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_erase_add_one hNY
    omega
  · have hE : Y.erase Cl.length = Y := Finset.erase_eq_of_notMem hL
    rw [hE] at hX' hA
    have c1 := Finset.card_le_card hA
    have c2 := Finset.card_image_le (s := V Cn Y) (f := fun v => if v = N then x else v)
    omega

theorem lev_bwd (Cl Cn : List (List ℕ)) (N x : ℕ)
  (hN : ∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N)
  (hlen : Cn.length = Cl.length + 1)
  (hrel : ∀ d : ℕ, d < Cl.length → ((Cn.getD d []).length = (Cl.getD d []).length ∧
     ∀ p : ℕ, p < (Cl.getD d []).length →
       ((Cn.getD d []).getD p 0 = (Cl.getD d []).getD p 0 ∨
        ((Cl.getD d []).getD p 0 / 2 = x ∧ (Cn.getD d []).getD p 0 = 2 * N + (Cl.getD d []).getD p 0 % 2))))
  (hlast : Cn.getD Cl.length [] = [2 * x, 2 * N + 1]) (k : ℕ)
  (h : ∀ Y : Finset ℕ, Y ⊆ Finset.range Cn.length → Y.card ≤ (V Cn Y).card + k) :
    ∀ X : Finset ℕ, X ⊆ Finset.range Cl.length → X.card ≤ (V Cl X).card + k := by
  intro X hX
  have hXn : X ⊆ Finset.range Cn.length := fun c hc => by
    have := Finset.mem_range.mp (hX hc); rw [Finset.mem_range]; omega
  obtain ⟨hB, hB2⟩ := B1 Cl Cn N x hN hrel X hX
  have hB3 := B3 Cl N hN X hX
  have hnot : Cl.length ∉ X := fun hc => by have := Finset.mem_range.mp (hX hc); omega
  by_cases hNm : N ∈ V Cn X
  · by_cases hxm : x ∈ V Cn X
    · have hY : insert Cl.length X ⊆ Finset.range Cn.length := by
        intro c hc
        rcases Finset.mem_insert.mp hc with e | e
        · rw [e, Finset.mem_range]; omega
        · exact hXn e
      have h1 := h _ hY
      rw [Finset.card_insert_of_notMem hnot] at h1
      have hVe : V Cn (insert Cl.length X) = V Cn X := by
        ext v; rw [V_last Cl Cn N x hlast]
        constructor
        · rintro (e | e | e)
          · exact e
          · exact e ▸ hxm
          · exact e ▸ hNm
        · intro e; exact Or.inl e
      rw [hVe] at h1
      have c1 := Finset.card_le_card hB
      have c2 := Finset.card_insert_of_notMem hB3
      omega
    · have hxl := hB2 hNm
      have hsub : V Cn X ⊆ insert N ((V Cl X).erase x) := by
        intro v hv
        rcases Finset.mem_insert.mp (hB hv) with e | e
        · rw [e]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_erase]
          exact ⟨fun ex => hxm (ex ▸ hv), e⟩
      have c1 := Finset.card_le_card hsub
      have c2 := Finset.card_insert_le N ((V Cl X).erase x)
      have c3 := Finset.card_erase_add_one hxl
      have h1 := h X hXn
      omega
  · have hsub : V Cn X ⊆ V Cl X := by
      intro v hv
      rcases Finset.mem_insert.mp (hB hv) with e | e
      · exact absurd (e ▸ hv) hNm
      · exact e
    have c1 := Finset.card_le_card hsub
    have h1 := h X hXn
    omega

def nae (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

theorem lit_eq (Cl Cn : List (List ℕ)) (N x : ℕ)
  (hrel : ∀ d : ℕ, d < Cl.length → ((Cn.getD d []).length = (Cl.getD d []).length ∧
     ∀ p : ℕ, p < (Cl.getD d []).length →
       ((Cn.getD d []).getD p 0 = (Cl.getD d []).getD p 0 ∨
        ((Cl.getD d []).getD p 0 / 2 = x ∧ (Cn.getD d []).getD p 0 = 2 * N + (Cl.getD d []).getD p 0 % 2))))
  (A : ℕ → Bool) (hA : A x = A N) (c : ℕ) (hc : c < Cl.length) (p : ℕ) (hp : p < (Cl.getD c []).length) :
    (A ((Cn.getD c []).getD p 0 / 2) != ((Cn.getD c []).getD p 0 % 2 == 1)) =
    (A ((Cl.getD c []).getD p 0 / 2) != ((Cl.getD c []).getD p 0 % 2 == 1)) := by
  rcases (hrel c hc).2 p hp with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h2, h1]
    have e1 : (2 * N + (Cl.getD c []).getD p 0 % 2) / 2 = N := by omega
    have e2 : (2 * N + (Cl.getD c []).getD p 0 % 2) % 2 = (Cl.getD c []).getD p 0 % 2 := by omega
    rw [e1, e2, hA]

theorem nae_eq (Cl Cn : List (List ℕ)) (N x : ℕ)
  (hrel : ∀ d : ℕ, d < Cl.length → ((Cn.getD d []).length = (Cl.getD d []).length ∧
     ∀ p : ℕ, p < (Cl.getD d []).length →
       ((Cn.getD d []).getD p 0 = (Cl.getD d []).getD p 0 ∨
        ((Cl.getD d []).getD p 0 / 2 = x ∧ (Cn.getD d []).getD p 0 = 2 * N + (Cl.getD d []).getD p 0 % 2))))
  (A : ℕ → Bool) (hA : A x = A N) (c : ℕ) (hc : c < Cl.length) :
    nae Cn A c ↔ nae Cl A c := by
  unfold nae
  rw [(hrel c hc).1]
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rwa [lit_eq Cl Cn N x hrel A hA c hc p hp, lit_eq Cl Cn N x hrel A hA c hc q hq] at h
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rwa [lit_eq Cl Cn N x hrel A hA c hc p hp, lit_eq Cl Cn N x hrel A hA c hc q hq]

theorem nae_upd (Cl : List (List ℕ)) (N : ℕ)
  (hN : ∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N)
  (A : ℕ → Bool) (b : Bool) (c : ℕ) (hc : c < Cl.length) :
    nae Cl A c ↔ nae Cl (Function.update A N b) c := by
  unfold nae
  have key : ∀ p, p < (Cl.getD c []).length →
      Function.update A N b ((Cl.getD c []).getD p 0 / 2) = A ((Cl.getD c []).getD p 0 / 2) := by
    intro p hp
    have := hN c hc p hp
    rw [Function.update_of_ne (by omega)]
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, hp, q, hq, by rwa [key p hp, key q hq]⟩
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, hp, q, hq, by rwa [key p hp, key q hq] at h⟩

theorem sat_iff (Cl Cn : List (List ℕ)) (N x : ℕ)
  (hN : ∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N)
  (hx : x < N)
  (hlen : Cn.length = Cl.length + 1)
  (hrel : ∀ d : ℕ, d < Cl.length → ((Cn.getD d []).length = (Cl.getD d []).length ∧
     ∀ p : ℕ, p < (Cl.getD d []).length →
       ((Cn.getD d []).getD p 0 = (Cl.getD d []).getD p 0 ∨
        ((Cl.getD d []).getD p 0 / 2 = x ∧ (Cn.getD d []).getD p 0 = 2 * N + (Cl.getD d []).getD p 0 % 2))))
  (hlast : Cn.getD Cl.length [] = [2 * x, 2 * N + 1]) :
    (∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → nae Cl A c) ↔
    (∃ A : ℕ → Bool, ∀ c : ℕ, c < Cn.length → nae Cn A c) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨Function.update A N (A x), ?_⟩
    have hAx : Function.update A N (A x) x = Function.update A N (A x) N := by
      rw [Function.update_of_ne (by omega), Function.update_self]
    intro c hc
    by_cases hcl : c < Cl.length
    · rw [nae_eq Cl Cn N x hrel _ hAx c hcl, ← nae_upd Cl N hN A _ c hcl]
      exact hA c hcl
    · have : c = Cl.length := by omega
      subst this
      unfold nae
      rw [hlast]
      refine ⟨0, by simp, 1, by simp, ?_⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have e1 : 2 * x / 2 = x := by omega
      have e2 : 2 * x % 2 = 0 := by omega
      have e3 : (2 * N + 1) / 2 = N := by omega
      have e4 : (2 * N + 1) % 2 = 1 := by omega
      rw [e1, e2, e3, e4, ← hAx]
      cases Function.update A N (A x) x <;> decide
  · rintro ⟨A, hA⟩
    have hL := hA Cl.length (by omega)
    have hAx : A x = A N := by
      unfold nae at hL
      rw [hlast] at hL
      obtain ⟨p, hp, q, hq, h⟩ := hL
      simp at hp hq
      have e1 : 2 * x / 2 = x := by omega
      have e2 : 2 * x % 2 = 0 := by omega
      have e3 : (2 * N + 1) / 2 = N := by omega
      have e4 : (2 * N + 1) % 2 = 1 := by omega
      interval_cases p <;> interval_cases q <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, e1, e2, e3, e4] at h <;>
        revert h <;> cases A x <;> cases A N <;> decide
    exact ⟨A, fun c hc => (nae_eq Cl Cn N x hrel A hAx c hc).mp (hA c (by omega))⟩

end PEqualNP.Outside.L_lib_26045_aux

theorem PEqualNP.Outside.L_lib_26045 : ∀ (Cl Cn : List (List ℕ)) (N x : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
  let lev : List (List ℕ) → ℕ → Prop := fun F k =>
    ∀ X : Finset ℕ, X ⊆ Finset.range F.length → X.card ≤ (varsL F X).card + k
  (∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N) →
  x < N →
  Cn.length = Cl.length + 1 →
  (∀ d : ℕ, d < Cl.length → ((Cn.getD d []).length = (Cl.getD d []).length ∧
     ∀ p : ℕ, p < (Cl.getD d []).length →
       ((Cn.getD d []).getD p 0 = (Cl.getD d []).getD p 0 ∨
        ((Cl.getD d []).getD p 0 / 2 = x ∧ (Cn.getD d []).getD p 0 = 2 * N + (Cl.getD d []).getD p 0 % 2)))) →
  Cn.getD Cl.length [] = [2 * x, 2 * N + 1] →
  ((∀ k : ℕ, ((lev Cl k) ↔ (lev Cn k))) ∧ ((bad Cl) ↔ (bad Cn))) := by
  intro Cl Cn N x naeL bad varsL lev hN hx hlen hrel hlast
  refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
  · exact PEqualNP.Outside.L_lib_26045_aux.lev_fwd Cl Cn N x hN hlen hrel hlast k
  · exact PEqualNP.Outside.L_lib_26045_aux.lev_bwd Cl Cn N x hN hlen hrel hlast k
  · exact not_congr (PEqualNP.Outside.L_lib_26045_aux.sat_iff Cl Cn N x hN hx hlen hrel hlast)
