import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_189_aux.Guard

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


abbrev W := Fin 4 × Fin 3
def rowAx (i : Fin 4) : Clause W := Finset.univ.image (fun j : Fin 3 => ((i,j),true))
def collision (i j : Fin 4) (h : Fin 3) : Clause W := {((i,h),false), ((j,h),false)}
def guards : List (KLine W) := [{{((2, 1), true)}, {((2, 2), true)}, {((0, 0), false), ((3, 0), false)}}, {{((1, 1), true)}, {((1, 2), true)}, {((0, 0), false), ((3, 0), false)}}, {{((0, 0), true)}, {((0, 1), true)}, {((1, 2), false), ((2, 2), false)}}, {{((1, 2), false), ((2, 2), false)}, {((3, 0), true)}, {((3, 1), true)}}]
def witness (i : Fin 4) (v : W) : Bool :=
  (([2128, 1092, 1036, 84] : List ℕ).getD i.val 0).testBit (3*v.1.val+v.2.val)
def satB (a : W → Bool) (R : KLine W) : Bool := decide (∃ T ∈ R, ∀ l ∈ T, a l.1 = l.2)
theorem satB_iff (a : W → Bool) (R : KLine W) : satB a R = true ↔ KLineSat a R := by
  simp [satB,KLineSat]
theorem finiteCheck : ∀ i : Fin 4,
    (∀ R ∈ guards, satB (witness i) R = true) ∧
    (∀ j : Fin 4, i ≠ j → satB (witness i) (kLineOfClause (rowAx j)) = true) ∧
    (∀ j k : Fin 4, ∀ h : Fin 3, j ≠ k → satB (witness i) (kLineOfClause (collision j k h)) = true) := by
  decide +kernel

def premises (p : Fin 4) : Set (KLine W) :=
  {R | R ∈ guards ∨ ∃ C ∈ PHP 4 3, C ≠ rowAx p ∧ kLineOfClause C = R}

theorem preserves (i : Fin 4) : ∀ R ∈ premises i, KLineSat (witness i) R := by
  intro R h
  obtain ⟨hg,hp,hc⟩ := finiteCheck i
  rcases h with h | ⟨C,hC,hm,rfl⟩
  · exact (satB_iff _ _).mp (hg _ h)
  · rcases hC with ⟨j,h⟩ | ⟨j,k,t,hn,h⟩
    · change C = rowAx j at h
      subst C
      exact (satB_iff _ _).mp (hp j (fun e => hm (congrArg rowAx e.symm)))
    · change C = collision j k t at h
      subst C
      exact (satB_iff _ _).mp (hc _ _ _ hn)

theorem allGood {V : Type} {F : Set (KLine V)} (a : V → Bool)
    (base : ∀ R ∈ F, KLineSat a R) {π : List (KLine V)} (hπ : Good F π) :
    ∀ R ∈ π, KLineSat a R := by
  induction π with
  | nil => simp
  | cons R π ih =>
    obtain ⟨hπ,ht⟩ := hπ
    have rest := ih hπ
    intro M hm
    rcases List.mem_cons.mp hm with rfl | later
    · rcases ht with ha | ⟨B,hB,C,hC,r⟩
      · exact base _ ha
      · by_contra bad
        rcases r a bad with b | c
        · exact b (rest _ hB)
        · exact c (rest _ hC)
    · exact rest _ later

theorem indispensable (p : Fin 4) {π : List (KLine W)} (h : IsResKDerivation 2 (premises p) π) :
    (∅ : KLine W) ∉ π := by
  intro he
  have := allGood (witness p) (preserves p) (good h) ∅ he
  simpa [KLineSat] using this

end PEqualNP.Outside.L_pcx_189_aux.Guard
