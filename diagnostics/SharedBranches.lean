import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_197_aux.Branch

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

abbrev W := Fin 5 × Fin 4
def source : Fin 45 → KLine W := fun i => ([{{((0,0),true)},{((0,1),true)},{((0,2),true)},{((0,3),true)}},{{((1,0),true)},{((1,1),true)},{((1,2),true)},{((1,3),true)}},{{((2,0),true)},{((2,1),true)},{((2,2),true)},{((2,3),true)}},{{((3,0),true)},{((3,1),true)},{((3,2),true)},{((3,3),true)}},{{((4,0),true)},{((4,1),true)},{((4,2),true)},{((4,3),true)}},{{((0,0),false)},{((1,0),false)}},{{((0,1),false)},{((1,1),false)}},{{((0,2),false)},{((1,2),false)}},{{((0,3),false)},{((1,3),false)}},{{((0,0),false)},{((2,0),false)}},{{((0,1),false)},{((2,1),false)}},{{((0,2),false)},{((2,2),false)}},{{((0,3),false)},{((2,3),false)}},{{((0,0),false)},{((3,0),false)}},{{((0,1),false)},{((3,1),false)}},{{((0,2),false)},{((3,2),false)}},{{((0,3),false)},{((3,3),false)}},{{((0,0),false)},{((4,0),false)}},{{((0,1),false)},{((4,1),false)}},{{((0,2),false)},{((4,2),false)}},{{((0,3),false)},{((4,3),false)}},{{((1,0),false)},{((2,0),false)}},{{((1,1),false)},{((2,1),false)}},{{((1,2),false)},{((2,2),false)}},{{((1,3),false)},{((2,3),false)}},{{((1,0),false)},{((3,0),false)}},{{((1,1),false)},{((3,1),false)}},{{((1,2),false)},{((3,2),false)}},{{((1,3),false)},{((3,3),false)}},{{((1,0),false)},{((4,0),false)}},{{((1,1),false)},{((4,1),false)}},{{((1,2),false)},{((4,2),false)}},{{((1,3),false)},{((4,3),false)}},{{((2,0),false)},{((3,0),false)}},{{((2,1),false)},{((3,1),false)}},{{((2,2),false)},{((3,2),false)}},{{((2,3),false)},{((3,3),false)}},{{((2,0),false)},{((4,0),false)}},{{((2,1),false)},{((4,1),false)}},{{((2,2),false)},{((4,2),false)}},{{((2,3),false)},{((4,3),false)}},{{((3,0),false)},{((4,0),false)}},{{((3,1),false)},{((4,1),false)}},{{((3,2),false)},{((4,2),false)}},{{((3,3),false)},{((4,3),false)}}] : List (KLine W)).getD i.val ∅
def testBoards : Fin 45 → List ℕ := fun i => ([[541200,295440,533520,164880,272400,149520,540960,295200,529440,99360,268320,84000,532800,164160,528960,98880,137280,75840,270720,147840,266880,82560,136320,74880],[541185,295425,533505,164865,272385,149505,540930,295170,529410,99330,268290,83970,532740,164100,528900,98820,137220,75780,270600,147720,266760,82440,136200,74760],[540705,294945,532545,163905,270465,147585,540690,294930,528450,98370,266370,82050,532500,163860,528420,98340,135300,73860,270360,147480,266280,81960,135240,73800],[525345,264225,524865,133185,262785,132225,525330,264210,524610,67650,262530,66690,524820,133140,524580,67620,131460,66180,262680,132120,262440,66600,131400,66120],[33825,18465,33345,10305,17025,9345,33810,18450,33090,6210,16770,5250,33300,10260,33060,6180,8580,4740,16920,9240,16680,5160,8520,4680],[541201,295441,533521,164881,272401,149521],[540962,295202,529442,99362,268322,84002],[532804,164164,528964,98884,137284,75844],[270728,147848,266888,82568,136328,74888],[540961,295201,532801,164161,270721,147841],[541202,295442,528962,98882,266882,82562],[533524,164884,529444,99364,136324,74884],[272408,149528,268328,84008,137288,75848],[529441,268321,528961,137281,266881,136321],[533522,272402,532802,75842,270722,74882],[541204,149524,540964,84004,147844,82564],[295448,164888,295208,99368,164168,98888],[99361,84001,98881,75841,82561,74881],[164882,149522,164162,137282,147842,136322],[295444,272404,295204,268324,270724,266884],[541208,533528,540968,529448,532808,528968],[540946,295186,532756,164116,270616,147736],[541217,295457,528932,98852,266792,82472],[533569,164929,529474,99394,136264,74824],[272513,149633,268418,84098,137348,75908],[529426,268306,528916,137236,266776,136216],[533537,272417,532772,75812,270632,74792],[541249,149569,540994,84034,147784,82504],[295553,164993,295298,99458,164228,98948],[99346,83986,98836,75796,82456,74776],[164897,149537,164132,137252,147752,136232],[295489,272449,295234,268354,270664,266824],[541313,533633,541058,529538,532868,529028],[528706,266626,528676,135556,266536,135496],[533057,270977,533012,74372,270872,74312],[541729,148609,541714,83074,148504,82984],[296993,165953,296978,100418,165908,100388],[98626,82306,98596,74116,82216,74056],[164417,148097,164372,135812,147992,135752],[295969,271489,295954,267394,271384,267304],[542753,534593,542738,530498,534548,530468],[71746,70786,71716,70276,70696,70216],[141377,140417,141332,139652,140312,139592],[280609,279169,280594,278914,279064,278824],[558113,557633,558098,557378,557588,557348]] : List (List ℕ)).getD i.val []
def asg (m : ℕ) : W → Bool := fun v => m.testBit (4*v.1.val+v.2.val)
def pt (i : Fin 45) (a : W → Bool) : Prop := ∃ m ∈ testBoards i, a = asg m
def BK : Set (KLine W) := Set.range source
noncomputable def owner (R : KLine W) : Fin 45 := by
  classical
  exact if h : R ∈ BK then Classical.choose h else 0
theorem owner_good {R : KLine W} (h : R ∈ BK) : source (owner R) = R := by
  classical
  simp only [owner,dif_pos h]
  exact Classical.choose_spec h
def isSat (m : ℕ) (R : KLine W) : Bool := decide (∃ T ∈ R, ∀ l ∈ T, asg m l.1 = l.2)
set_option maxRecDepth 8000 in
theorem privateRows : ∀ j k : Fin 45, k ≠ j → ∀ m ∈ testBoards k, isSat m (source j) = true := by decide +kernel
theorem iso : ∀ R ∈ BK, ∀ k, k ≠ owner R → ∀ a, pt k a → KLineSat a R := by
  rintro R hR k hne a ⟨m,hm,rfl⟩
  have h := privateRows (owner R) k hne m hm
  rw [owner_good hR] at h
  simpa [isSat,KLineSat] using h

def side (q : (W → Bool) → Bool) (b : Bool) : Finset (Fin 45) :=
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
def negPrice (u v : W) : ℕ :=
  if u=v then 67 else if u.1=v.1 then 73 else if u.2=v.2 then 77 else 74
set_option maxRecDepth 8000 in
theorem allNeg : ∀ u v : W, negPrice u v ≤ (side (negPair u v) false).card + (side (negPair u v) true).card := by decide +kernel
set_option maxRecDepth 8000 in
theorem allSingle : ∀ u : W, 67 ≤ (side (unitGuard u) false).card + (side (unitGuard u) true).card := by decide +kernel

theorem overlapCharge {π σ : List (KLine W)} {R S : KLine W}
    (hp : Free BK π) (hs : Free BK σ)
    (hr : R ∈ π ∨ R ∈ BK) (hd : S ∈ σ ∨ S ∈ BK)
    (q : (W → Bool) → Bool) (price overlap physical : ℕ)
    (cover : price ≤ (side q false).card + (side q true).card)
    (hR : ∀ a, q a = false → ¬ KLineSat a R) (hS : ∀ a, q a = true → ¬ KLineSat a S)
    (paid : 45 + π.length + σ.length + 1 ≤ physical + overlap) :
    44 + price ≤ physical + overlap := by
  have lo := branchFloor hp hr q false hR
  have hi := branchFloor hs hd q true hS
  omega

end PEqualNP.Outside.L_pcx_197_aux.Branch
