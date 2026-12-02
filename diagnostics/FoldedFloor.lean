import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_189_aux

open PEqualNP.ProofComplexity

theorem and_intro_sound {V : Type} [DecidableEq V] {C D R : KLine V}
    (h : IsResKAndIntro C D R) (a : V → Bool) (hC : KLineSat a C) (hD : KLineSat a D) :
    KLineSat a R := by
  obtain ⟨T, U, _, _, rfl⟩ := h
  obtain ⟨P, hP, hp⟩ := hC
  obtain ⟨Q, hQ, hq⟩ := hD
  by_cases e : P = T
  · subst P
    by_cases f : Q = U
    · subst Q
      refine ⟨T ∪ U, by simp, ?_⟩
      intro l hl
      rcases Finset.mem_union.mp hl with h | h
      · exact hp l h
      · exact hq l h
    · exact ⟨Q, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨f,hQ⟩)), hq⟩
  · exact ⟨P, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hP⟩)), hp⟩

theorem and_elim_sound {V : Type} [DecidableEq V] {C R : KLine V}
    (h : IsResKAndElim C R) (a : V → Bool) (hC : KLineSat a C) : KLineSat a R := by
  obtain ⟨T, U, _, hUT, _, rfl⟩ := h
  obtain ⟨P, hP, hp⟩ := hC
  by_cases e : P = T
  · subst P
    exact ⟨U, by simp, fun l hl => hp l (hUT hl)⟩
  · exact ⟨P, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hP⟩), hp⟩

theorem cut_sound {V : Type} [DecidableEq V] {C D R : KLine V}
    (h : IsResKCut C D R) (a : V → Bool) (hC : KLineSat a C) (hD : KLineSat a D) : KLineSat a R := by
  obtain ⟨T, _, _, _, rfl⟩ := h
  obtain ⟨P, hP, hp⟩ := hC
  obtain ⟨Q, hQ, hq⟩ := hD
  by_cases e : P = T
  · subst P
    refine ⟨Q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hQ,?_⟩), hq⟩
    intro hz
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
    have h1 := hp l hl
    have h2 := hq (l.1, !l.2) (Finset.mem_singleton_self _)
    simp only at h2
    rw [h1] at h2
    revert h2
    cases l.2 <;> decide
  · exact ⟨P, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hP⟩), hp⟩

def Good {V : Type} (F : Set (KLine V)) : List (KLine V) → Prop
  | [] => True
  | R :: π => Good F π ∧ (R ∈ F ∨ ∃ C ∈ π, ∃ D ∈ π, ∀ a, ¬ KLineSat a R → ¬ KLineSat a C ∨ ¬ KLineSat a D)

theorem good {V : Type} [DecidableEq V] {F : Set (KLine V)} {π : List (KLine V)}
    (h : IsResKDerivation 2 F π) : Good F π := by
  induction h with
  | nil => trivial
  | ax _ hC _ ih => exact ⟨ih, .inl hC⟩
  | weak _ hm hw _ ih =>
    refine ⟨ih, .inr ⟨_, hm, _, hm, ?_⟩⟩
    intro a hD
    exact .inl (fun ⟨T,hT,hs⟩ => hD ⟨T,hw hT,hs⟩)
  | @andIntro π C D R _ hC hD hr _ ih =>
    refine ⟨ih, .inr ⟨_,hC,_,hD,?_⟩⟩
    intro a hR
    by_cases h : KLineSat a C
    · exact .inr (fun h' => hR (and_intro_sound hr a h h'))
    · exact .inl h
  | andElim _ hC hr ih =>
    exact ⟨ih, .inr ⟨_,hC,_,hC,fun a hR => .inl (fun h => hR (and_elim_sound hr a h))⟩⟩
  | @cut π C D R _ hC hD hr ih =>
    refine ⟨ih, .inr ⟨_,hC,_,hD,?_⟩⟩
    intro a hR
    by_cases h : KLineSat a C
    · exact .inr (fun h' => hR (cut_sound hr a h h'))
    · exact .inl h

theorem resK_lines_card {V : Type} [DecidableEq V] {k : ℕ} {F : Set (KLine V)} {π : List (KLine V)}
    (h : IsResKDerivation k F π) : ∀ L ∈ π, ∀ T ∈ L, T.card ≤ k := by
  induction h with
  | nil => intro L hL; simp at hL
  | ax _ _ hk ih =>
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact hk
    · exact ih L hL
  | weak _ _ _ hk ih =>
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact hk
    · exact ih L hL
  | andIntro _ _ _ _ hk ih =>
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact hk
    · exact ih L hL
  | @andElim π C R _ hC hel ih =>
    intro L hL
    rcases List.mem_cons.mp hL with hLR | hL
    · obtain ⟨T, T', hT, hsub, -, hR⟩ := hel
      rw [hLR, hR]
      intro S hS
      rcases Finset.mem_union.mp hS with hS | hS
      · exact ih C hC S (Finset.mem_of_mem_erase hS)
      · rw [Finset.mem_singleton.mp hS]
        exact (Finset.card_le_card hsub).trans (ih C hC T hT)
    · exact ih L hL
  | @cut π C D R _ hC hD hcut ih =>
    intro L hL
    rcases List.mem_cons.mp hL with hLR | hL
    · obtain ⟨T, -, -, -, hR⟩ := hcut
      rw [hLR, hR]
      intro S hS
      rcases Finset.mem_union.mp hS with hS | hS
      · exact ih C hC S (Finset.mem_of_mem_erase hS)
      · exact ih D hD S (Finset.mem_sdiff.mp hS).1
    · exact ih L hL

section gen
variable {V : Type} [DecidableEq V] {ι : Type} [DecidableEq ι] (F : Set (KLine V)) (Pt : ι → (V → Bool) → Prop)
  (H : ∀ R ∈ F, ∃ k0 : ι, ∀ k, k ≠ k0 → ∀ a, Pt k a → KLineSat a R)

def Hit (K : Finset ι) (N : Finset (KLine V)) : Prop := ∀ k ∈ K, ∃ a, Pt k a ∧ ∃ R ∈ N, ¬ KLineSat a R

theorem hit_step {K : Finset ι} {N Q : Finset (KLine V)} {R : KLine V} (h : Hit Pt K N)
    (hq : ∀ a, ¬ KLineSat a R → ∃ D ∈ Q, ¬ KLineSat a D) : Hit Pt K (N.erase R ∪ Q) := by
  intro k hk
  obtain ⟨a, ha, M, hM, hs⟩ := h k hk
  by_cases e : M = R
  · subst e
    obtain ⟨D, hD, hd⟩ := hq a hs
    exact ⟨a, ha, D, Finset.mem_union_right _ hD, hd⟩
  · exact ⟨a, ha, M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e, hM⟩), hs⟩

theorem hit_ax {K : Finset ι} {N : Finset (KLine V)} {R : KLine V} (h : Hit Pt K N) (k0 : ι)
    (hk0 : ∀ k, k ≠ k0 → ∀ a, Pt k a → KLineSat a R) : Hit Pt (K.erase k0) (N.erase R) := by
  intro k hk
  obtain ⟨hne, hk⟩ := Finset.mem_erase.1 hk
  obtain ⟨a, ha, M, hM, hs⟩ := h k hk
  refine ⟨a, ha, M, Finset.mem_erase.2 ⟨?_, hM⟩, hs⟩
  rintro rfl
  exact hs (hk0 k hne a ha)

theorem card_step (N Q : Finset (KLine V)) (R : KLine V) (hR : R ∈ N) : (N.erase R ∪ Q).card + 1 ≤ N.card + Q.card := by
  have h1 := Finset.card_union_le (N.erase R) Q
  have h2 := Finset.card_erase_of_mem hR
  have h3 := Finset.card_pos.2 ⟨R, hR⟩
  omega

theorem tl {N : Finset (KLine V)} {R : KLine V} {π : List (KLine V)} (h : ∀ M ∈ N, M ∈ R :: π) : ∀ M ∈ N.erase R, M ∈ π := by
  intro M hM
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hM
  rcases List.mem_cons.1 (h M h2) with e | e
  · exact absurd e h1
  · exact e

theorem tln {N : Finset (KLine V)} {R : KLine V} {π : List (KLine V)} (h : ∀ M ∈ N, M ∈ R :: π) (hR : R ∉ N) : ∀ M ∈ N, M ∈ π := by
  intro M hM
  rcases List.mem_cons.1 (h M hM) with e | e
  · subst e; exact absurd hM hR
  · exact e

include H in
theorem plain {π : List (KLine V)} (hπ : Good F π) : ∀ (N : Finset (KLine V)) (K : Finset ι),
    (∀ M ∈ N, M ∈ π) → Hit Pt K N → 2 * K.card ≤ π.length + N.card := by
  induction π with
  | nil =>
    intro N K hN hK
    have : K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      obtain ⟨_, _, M, hM, _⟩ := hK k hk
      have := hN M hM
      simp at this
    simp [this]
  | cons R π ih =>
    obtain ⟨hπ, hrule⟩ := hπ
    have ih := ih hπ
    rcases hrule with hC | ⟨C,hC,D,hD,hr⟩
    · intro N K hN hK
      by_cases hR : R ∈ N
      · obtain ⟨k0, hk0⟩ := H R hC
        have := ih (N.erase R) (K.erase k0) (tl hN) (hit_ax Pt hK k0 hk0)
        have h2 := Finset.card_erase_of_mem hR
        have h3 := Finset.card_pos.2 ⟨R, hR⟩
        have h4 := Finset.pred_card_le_card_erase (s := K) (a := k0)
        rw [List.length_cons]
        omega
      · have := ih N K (tln hN hR) hK
        rw [List.length_cons]; omega
    · intro N K hN hK
      by_cases hR : R ∈ N
      · have hh := hit_step Pt (Q := {C, D}) hK (R := R) (fun a ha => by
          rcases hr a ha with h | h
          · exact ⟨C, by simp, h⟩
          · exact ⟨D, by simp, h⟩)
        have := ih _ K (fun M hM => by
          rcases Finset.mem_union.1 hM with h | h
          · exact tl hN M h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl <;> assumption) hh
        have h2 := card_step N {C, D} R hR
        have h3 : ({C, D} : Finset (KLine V)).card ≤ 2 := Finset.card_le_two
        rw [List.length_cons]; omega
      · have := ih N K (tln hN hR) hK
        rw [List.length_cons]; omega

end gen

abbrev W := Fin 4 × Fin 3
def bank : List (KLine W) := [{{((0,1),true)}, {((0,2),true)}, {((3,1),true)}, {((3,2),true)}},
{{((0,0),true)}, {((0,2),true)}, {((3,0),true)}, {((3,2),true)}},
{{((0,0),true)}, {((0,1),true)}, {((3,0),true)}, {((3,1),true)}},
{{((1,1),true)}, {((1,2),true)}, {((2,1),true)}, {((2,2),true)}},
{{((1,0),true)}, {((1,2),true)}, {((2,0),true)}, {((2,2),true)}},
{{((1,0),true)}, {((1,1),true)}, {((2,0),true)}, {((2,1),true)}},
{{((1,0),false), ((2,0),false)}, {((0,0),false), ((3,0),false)}},
{{((1,1),false), ((2,1),false)}, {((0,1),false), ((3,1),false)}},
{{((1,2),false), ((2,2),false)}, {((0,2),false), ((3,2),false)}}]
def faults : List ℕ := [49, 42, 28, 14, 21, 35, 29, 30, 46]
def board (j : Fin 9) (v : W) : Bool := (faults.getD j.val 0).testBit (3*v.1.val+v.2.val)
def sat (j : Fin 9) (R : KLine W) : Bool :=
  decide (∃ T ∈ R, ∀ l ∈ T, board j l.1 = l.2)
theorem sat_iff (j : Fin 9) (R : KLine W) : sat j R = true ↔ KLineSat (board j) R := by
  simp [sat, KLineSat]
def gates (j : Fin 9) : KLine W := bank.getD j.val ∅
theorem goodFaults : ∀ i j : Fin 9, i ≠ j → sat i (gates j) = true := by decide +kernel
def BK : Set (KLine W) := Set.range gates
theorem foldedLower {π : List (KLine W)} (hd : IsResKDerivation 2 BK π) (he : (∅ : KLine W) ∈ π) :
    17 ≤ π.length := by
  let pt : Fin 9 → (W → Bool) → Prop := fun i a => a = board i
  have HH : ∀ R ∈ BK, ∃ j : Fin 9, ∀ i, i ≠ j → ∀ a, pt i a → KLineSat a R := by
    rintro R ⟨j,rfl⟩
    refine ⟨j, ?_⟩
    intro i hij a ha
    change a = board i at ha
    subst a
    exact (sat_iff _ _).1 (goodFaults _ _ hij)
  have h := plain BK pt HH (good hd) ({∅} : Finset (KLine W)) Finset.univ (by
    simpa using he) (by
    intro i _
    exact ⟨board i, rfl, ∅, Finset.mem_singleton_self _, by simp [KLineSat]⟩)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h
  omega

theorem separatedFloor {π : List (KLine W)} (hd : IsResKDerivation 2 BK π)
    (he : (∅ : KLine W) ∈ π) (n : ℕ) (paid : 34 + π.length ≤ n) : 51 ≤ n := by
  have := foldedLower hd he
  omega

end PEqualNP.Outside.L_pcx_189_aux
