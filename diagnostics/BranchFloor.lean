import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_189_aux.Branch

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

end gen

def Free {V : Type} (F : Set (KLine V)) : List (KLine V) → Prop
 | [] => True
 | R :: π => Free F π ∧ (R ∈ F ∨
   ∃ C D : KLine V, (C ∈ π ∨ C ∈ F) ∧ (D ∈ π ∨ D ∈ F) ∧
   ∀ a, ¬ KLineSat a R → ¬ KLineSat a C ∨ ¬ KLineSat a D)

theorem frontier {V ι : Type} [DecidableEq V] [DecidableEq ι] {F : Set (KLine V)}
    (pt : ι → (V → Bool) → Prop) (owner : KLine V → ι)
    (iso : ∀ R ∈ F, ∀ k, k ≠ owner R → ∀ a, pt k a → KLineSat a R)
    {π : List (KLine V)} (hπ : Free F π) :
    ∀ (N : Finset (KLine V)) (K : Finset ι), (∀ M ∈ N, M ∈ π ∨ M ∈ F) →
      Hit pt K N → K.card ≤ π.length + N.card := by
  classical
  induction π with
  | nil =>
    intro N K av hit
    have sub : K ⊆ N.image owner := by
      intro k hk
      obtain ⟨a, hpt, R, hRN, ho⟩ := hit k hk
      have hr : R ∈ F := by simpa using av R hRN
      have e : k = owner R := by
        by_contra h
        exact ho (iso R hr k h a hpt)
      exact Finset.mem_image.mpr ⟨R,hRN,e.symm⟩
    simpa using (Finset.card_le_card sub).trans Finset.card_image_le
  | cons R π ih =>
    obtain ⟨hπ, src⟩ := hπ
    intro N K av hit
    have tail : ∀ M ∈ N.erase R, M ∈ π ∨ M ∈ F := by
      intro M hm
      obtain ⟨hne, hn⟩ := Finset.mem_erase.mp hm
      rcases av M hn with member | ax
      · rcases List.mem_cons.mp member with e | old
        · exact False.elim (hne e)
        · exact Or.inl old
      · exact Or.inr ax
    by_cases hn : R ∈ N
    · rcases src with ax | ⟨C,D,hC,hD,rule⟩
      · have opt : ∀ M ∈ N, M ∈ π ∨ M ∈ F := by
          intro M hm
          by_cases e : M = R
          · subst M
            exact .inr ax
          · exact tail M (Finset.mem_erase.mpr ⟨e,hm⟩)
        have := ih hπ N K opt hit
        simp only [List.length_cons]
        omega
      · let Q : Finset (KLine V) := {C,D}
        have hrule : ∀ a, ¬ KLineSat a R → ∃ M ∈ Q, ¬ KLineSat a M := by
          intro a ha
          rcases rule a ha with c | d
          · exact ⟨C,by simp [Q],c⟩
          · exact ⟨D,by simp [Q],d⟩
        have next : ∀ M ∈ N.erase R ∪ Q, M ∈ π ∨ M ∈ F := by
          intro M hm
          rcases Finset.mem_union.mp hm with h | h
          · exact tail M h
          · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl <;> assumption
        have h1 := ih hπ _ K next (hit_step pt hit hrule)
        have h2 := card_step N Q R hn
        have h3 : Q.card ≤ 2 := Finset.card_le_two
        simp only [List.length_cons]
        omega
    · have opt : ∀ M ∈ N, M ∈ π ∨ M ∈ F := by
        intro M hm
        exact tail M (Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hm),hm⟩)
      have := ih hπ N K opt hit
      simp only [List.length_cons]
      omega

abbrev W := Fin 4 × Fin 3
def source : Fin 22 → KLine W := fun i => ([{{((0,0),false)},{((1,0),false)}},{{((0,0),false)},{((2,0),false)}},{{((0,0),false)},{((3,0),false)}},{{((0,0),true)},{((0,1),true)},{((0,2),true)}},{{((0,1),false)},{((1,1),false)}},{{((0,1),false)},{((2,1),false)}},{{((0,1),false)},{((3,1),false)}},{{((0,2),false)},{((1,2),false)}},{{((0,2),false)},{((2,2),false)}},{{((0,2),false)},{((3,2),false)}},{{((1,0),false)},{((2,0),false)}},{{((1,0),false)},{((3,0),false)}},{{((1,0),true)},{((1,1),true)},{((1,2),true)}},{{((1,1),false)},{((2,1),false)}},{{((1,1),false)},{((3,1),false)}},{{((1,2),false)},{((2,2),false)}},{{((1,2),false)},{((3,2),false)}},{{((2,0),false)},{((3,0),false)}},{{((2,0),true)},{((2,1),true)},{((2,2),true)}},{{((2,1),false)},{((3,1),false)}},{{((2,2),false)},{((3,2),false)}},{{((3,0),true)},{((3,1),true)},{((3,2),true)}}] : List (KLine W)).getD i.val ∅
def testBoards : Fin 22 → List ℕ := fun i => ([[1289, 2185], [1121, 2129], [673, 785], [672, 784, 1120, 1288, 2128, 2184], [786, 2130], [674, 2186], [1122, 1290], [676, 1124], [788, 1292], [2132, 2188], [1100, 2122], [652, 778], [644, 770, 1092, 1281, 2114, 2177], [660, 2193], [1108, 1297], [802, 1313], [2146, 2209], [596, 610], [532, 546, 1036, 1057, 2058, 2065], [1164, 1185], [2314, 2321], [84, 98, 140, 161, 266, 273]] : List (List ℕ)).getD i.val []
def asg (m : ℕ) : W → Bool := fun v => m.testBit (3*v.1.val+v.2.val)
def pt (i : Fin 22) (a : W → Bool) : Prop := ∃ m ∈ testBoards i, a = asg m
def BK : Set (KLine W) := Set.range source
noncomputable def owner (R : KLine W) : Fin 22 := by
  classical
  exact if h : R ∈ BK then Classical.choose h else 0
theorem owner_good {R : KLine W} (h : R ∈ BK) : source (owner R) = R := by
  classical
  simp only [owner,dif_pos h]
  exact Classical.choose_spec h
def isSat (m : ℕ) (R : KLine W) : Bool := decide (∃ T ∈ R, ∀ l ∈ T, asg m l.1 = l.2)
set_option maxRecDepth 8000 in
theorem privateRows : ∀ j k : Fin 22, k ≠ j → ∀ m ∈ testBoards k, isSat m (source j) = true := by decide +kernel
theorem iso : ∀ R ∈ BK, ∀ k, k ≠ owner R → ∀ a, pt k a → KLineSat a R := by
  rintro R hR k hne a ⟨m,hm,rfl⟩
  have h := privateRows (owner R) k hne m hm
  rw [owner_good hR] at h
  simpa [isSat,KLineSat] using h

def side (q : (W → Bool) → Bool) (b : Bool) : Finset (Fin 22) :=
  Finset.univ.filter (fun k => (testBoards k).any (fun m => q (asg m) == b))
theorem branchFloor {π : List (KLine W)} {R : KLine W} (hπ : Free BK π)
    (hr : R ∈ π ∨ R ∈ BK) (q : (W → Bool) → Bool) (b : Bool)
    (hfail : ∀ a, q a = b → ¬ KLineSat a R) :
    (side q b).card ≤ π.length + 1 := by
  have hit : Hit pt (side q b) ({R} : Finset (KLine W)) := by
    intro k hk
    obtain ⟨m,hm,hmq⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hk).2
    exact ⟨asg m,⟨m,hm,rfl⟩,R,Finset.mem_singleton_self R,hfail _ (beq_iff_eq.mp hmq)⟩
  have av : ∀ M ∈ ({R} : Finset (KLine W)), M ∈ π ∨ M ∈ BK := by simpa using hr
  simpa using frontier pt owner iso hπ _ _ av hit

def negPair (u v : W) (a : W → Bool) : Bool := !a u && !a v
def unitGuard (u : W) (a : W → Bool) := a u
set_option maxRecDepth 8000 in
theorem twoNeg : ∀ u v : W, 31 ≤ (side (negPair u v) false).card + (side (negPair u v) true).card := by decide +kernel
theorem single : ∀ u : W, 31 ≤ (side (unitGuard u) false).card + (side (unitGuard u) true).card := by decide +kernel

theorem independentBranches {π σ : List (KLine W)} {R S : KLine W}
    (hp : Free BK π) (hs : Free BK σ)
    (hr : R ∈ π ∨ R ∈ BK) (hd : S ∈ σ ∨ S ∈ BK)
    (q : (W → Bool) → Bool)
    (cover : 31 ≤ (side q false).card + (side q true).card)
    (hR : ∀ a, q a = false → ¬ KLineSat a R) (hS : ∀ a, q a = true → ¬ KLineSat a S) :
    52 ≤ 22 + π.length + σ.length + 1 := by
  have a := branchFloor hp hr q false hR
  have b := branchFloor hs hd q true hS
  omega

end PEqualNP.Outside.L_pcx_189_aux.Branch
