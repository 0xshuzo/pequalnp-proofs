import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26047

def len (Cl : List (List ℕ)) (c : ℕ) : ℕ := (Cl.getD c []).length

def lit (Cl : List (List ℕ)) (c p : ℕ) : ℕ := (Cl.getD c []).getD p 0

def nae (Cl : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < len Cl c ∧ ∃ q : ℕ, q < len Cl c ∧
    (A (lit Cl c p / 2) != (lit Cl c p % 2 == 1)) ≠ (A (lit Cl c q / 2) != (lit Cl c q % 2 == 1))

def touch (Cl : List (List ℕ)) (U : ℕ → Bool) (c : ℕ) : Prop := ∃ p : ℕ, p < len Cl c ∧ U (lit Cl c p / 2) = true

def goodOn (Cl : List (List ℕ)) (U A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < len Cl c ∧ ∃ q : ℕ, q < len Cl c ∧ U (lit Cl c p / 2) = true ∧ U (lit Cl c q / 2) = true ∧
    (A (lit Cl c p / 2) != (lit Cl c p % 2 == 1)) ≠ (A (lit Cl c q / 2) != (lit Cl c q % 2 == 1))

def step (Cl : List (List ℕ)) (S : Finset ℕ) : Prop :=
  ∃ (U : ℕ → Bool) (A : ℕ → Bool), (∃ c : ℕ, c ∈ S ∧ touch Cl U c) ∧
    (∀ c : ℕ, c ∈ S → touch Cl U c → goodOn Cl U A c)

def glue (U A B : ℕ → Bool) (v : ℕ) : Bool := if U v = true then A v else B v

theorem glue_pos {U A B : ℕ → Bool} {v : ℕ} (h : U v = true) : glue U A B v = A v := by simp [glue, h]

theorem glue_neg {U A B : ℕ → Bool} {v : ℕ} (h : U v = false) : glue U A B v = B v := by simp [glue, h]

theorem glue_nae (Cl : List (List ℕ)) (U A B : ℕ → Bool) (c : ℕ) (h1 : touch Cl U c → goodOn Cl U A c)
    (h2 : ¬ touch Cl U c → nae Cl B c) : nae Cl (glue U A B) c := by
  by_cases ht : touch Cl U c
  · obtain ⟨p, hp, q, hq, hUp, hUq, hne⟩ := h1 ht
    refine ⟨p, hp, q, hq, ?_⟩
    rw [glue_pos hUp, glue_pos hUq]
    exact hne
  · obtain ⟨p, hp, q, hq, hne⟩ := h2 ht
    have hUp : U (lit Cl c p / 2) = false := by
      cases h : U (lit Cl c p / 2)
      · rfl
      · exact absurd ⟨p, hp, h⟩ ht
    have hUq : U (lit Cl c q / 2) = false := by
      cases h : U (lit Cl c q / 2)
      · rfl
      · exact absurd ⟨q, hq, h⟩ ht
    refine ⟨p, hp, q, hq, ?_⟩
    rw [glue_neg hUp, glue_neg hUq]
    exact hne

theorem sat_of_steps (Cl : List (List ℕ)) : ∀ T : Finset ℕ, (∀ S : Finset ℕ, S ⊆ T → S.Nonempty → step Cl S) →
    ∃ A : ℕ → Bool, ∀ c ∈ T, nae Cl A c := by
  classical
  intro T
  refine Finset.strongInduction (p := fun T => (∀ S : Finset ℕ, S ⊆ T → S.Nonempty → step Cl S) →
    ∃ A : ℕ → Bool, ∀ c ∈ T, nae Cl A c) (fun T ih => ?_) T
  intro hT
  by_cases hne : T.Nonempty
  · obtain ⟨U, A, ⟨c0, hc0, ht0⟩, hall⟩ := hT T (Finset.Subset.refl _) hne
    have hsub : T.filter (fun c => ¬ touch Cl U c) ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have : c0 ∈ T.filter (fun c => ¬ touch Cl U c) := by rw [h]; exact hc0
      exact (Finset.mem_filter.1 this).2 ht0
    obtain ⟨B, hB⟩ := ih _ hsub (fun S hS hSn => hT S (hS.trans hsub.1) hSn)
    exact ⟨glue U A B, fun c hc => glue_nae Cl U A B c (hall c hc)
      (fun hnt => hB c (Finset.mem_filter.2 ⟨hc, hnt⟩))⟩
  · exact ⟨fun _ => false, fun c hc => absurd ⟨c, hc⟩ hne⟩

theorem iff_main (Cl : List (List ℕ)) (hm : 0 < Cl.length) :
    ((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → nae Cl A c) ∧
      (∀ c : ℕ, c < Cl.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cl.length → d ≠ c → nae Cl A d)) ↔
    ((¬ step Cl (Finset.range Cl.length)) ∧
      (∀ S : Finset ℕ, S ⊆ Finset.range Cl.length → S.Nonempty → S ≠ Finset.range Cl.length → step Cl S)) := by
  classical
  constructor
  · rintro ⟨hunsat, hmin⟩
    constructor
    · rintro ⟨U, A, ⟨c0, hc0, ht0⟩, hall⟩
      have hc0' : c0 < Cl.length := Finset.mem_range.1 hc0
      obtain ⟨B, hB⟩ := hmin c0 hc0'
      apply hunsat
      refine ⟨glue U A B, fun c hc => glue_nae Cl U A B c (hall c (Finset.mem_range.2 hc)) (fun hnt => hB c hc ?_)⟩
      intro hcc
      rw [hcc] at hnt
      exact hnt ht0
    · intro S hS hSn hSne
      obtain ⟨c0, hc0r, hc0S⟩ : ∃ c0, c0 ∈ Finset.range Cl.length ∧ c0 ∉ S := by
        by_contra h
        simp only [not_exists, not_and, not_not] at h
        exact hSne (Finset.Subset.antisymm hS (fun x hx => h x hx))
      obtain ⟨A, hA⟩ := hmin c0 (Finset.mem_range.1 hc0r)
      have hgood : ∀ d ∈ S, nae Cl A d := fun d hd =>
        hA d (Finset.mem_range.1 (hS hd)) (fun h => hc0S (by rw [← h]; exact hd))
      obtain ⟨c, hc⟩ := hSn
      obtain ⟨p, hp, _⟩ := hgood c hc
      refine ⟨fun _ => true, A, ⟨c, hc, p, hp, rfl⟩, fun d hd _ => ?_⟩
      obtain ⟨p', hp', q', hq', hne'⟩ := hgood d hd
      exact ⟨p', hp', q', hq', rfl, rfl, hne'⟩
  · rintro ⟨hnostep, hsteps⟩
    constructor
    · rintro ⟨A, hA⟩
      apply hnostep
      obtain ⟨p, hp, _⟩ := hA 0 hm
      refine ⟨fun _ => true, A, ⟨0, Finset.mem_range.2 hm, p, hp, rfl⟩, fun d hd _ => ?_⟩
      obtain ⟨p', hp', q', hq', hne'⟩ := hA d (Finset.mem_range.1 hd)
      exact ⟨p', hp', q', hq', rfl, rfl, hne'⟩
    · intro c hc
      obtain ⟨A, hA⟩ := sat_of_steps Cl ((Finset.range Cl.length).erase c) (fun S hS hSn =>
        hsteps S (hS.trans (Finset.erase_subset _ _)) hSn (fun h => by
          have hcS : c ∈ S := by rw [h]; exact Finset.mem_range.2 hc
          have := hS hcS
          simp at this))
      exact ⟨A, fun d hd hdc => hA d (Finset.mem_erase.2 ⟨hdc, Finset.mem_range.2 hd⟩)⟩

end PEqualNP.Outside.L_lib_26047

theorem PEqualNP.Outside.L_lib_26047 : (
  ∀ (Cl : List (List ℕ)),
    let m : ℕ := Cl.length
    let len : ℕ → ℕ := fun c => (Cl.getD c []).length
    let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
    let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
      ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
        (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
    let step : Finset ℕ → Prop := fun S =>
      ∃ (U : ℕ → Bool) (A : ℕ → Bool),
        (∃ c : ℕ, c ∈ S ∧ ∃ p : ℕ, p < len c ∧ U (lit c p / 2) = true) ∧
        (∀ c : ℕ, c ∈ S → (∃ p : ℕ, p < len c ∧ U (lit c p / 2) = true) →
           ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧ U (lit c p / 2) = true ∧ U (lit c q / 2) = true ∧
             (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1)))
    0 < m →
    (((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
      (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d)) ↔
     ((¬ step (Finset.range m)) ∧
      (∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty → S ≠ Finset.range m → step S)))
  ) := by
  intro Cl m len lit nae step hm
  exact PEqualNP.Outside.L_lib_26047.iff_main Cl hm
