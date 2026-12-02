import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_169.GuardPacking

open PEqualNP.ProofComplexity

theorem memD {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

-- resolution lines, newest first; a hint (i, j, v): the premises are entries i and j of the tail, pivot v
def chkR {V : Type} [DecidableEq V] (ax : Clause V → Bool) :
    List (Clause V × Option (ℕ × ℕ × V)) → Bool
  | [] => true
  | (R, none) :: t => ax R && chkR ax t
  | (R, some (i, j, v)) :: t =>
      decide (i < t.length) && decide (j < t.length) &&
      decide ((v, true) ∈ (t.map Prod.fst).getD i ∅ ∧ (v, false) ∈ (t.map Prod.fst).getD j ∅ ∧
        R = ((t.map Prod.fst).getD i ∅).erase (v, true) ∪ ((t.map Prod.fst).getD j ∅).erase (v, false)) &&
      chkR ax t

theorem chkR_sound {V : Type} [DecidableEq V] (F : Set (Clause V)) (ax : Clause V → Bool)
    (hax : ∀ C, ax C = true → C ∈ F) :
    ∀ l, chkR ax l = true → IsDerivation F (l.map Prod.fst)
  | [], _ => IsDerivation.nil
  | (R, none) :: t, h => by
    simp only [chkR, Bool.and_eq_true] at h
    exact IsDerivation.ax (chkR_sound F ax hax t h.2) (hax R h.1)
  | (R, some (i, j, v)) :: t, h => by
    simp only [chkR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hj⟩, h1, h2, h3⟩, ht⟩ := h
    exact IsDerivation.res (chkR_sound F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨v, h1, h2, h3⟩

-- Res(lin): the assignment check of a weakening runs over the variables vs only
def axPHP (m n : ℕ) (C : Clause (Fin m × Fin n)) : Bool :=
  decide (∃ i : Fin m, C = Finset.univ.image (fun j : Fin n => ((i, j), true))) ||
  decide (∃ i : Fin m, ∃ i' : Fin m, ∃ j : Fin n, i ≠ i' ∧ C = {((i, j), false), ((i', j), false)})

theorem axPHP_sound (m n : ℕ) : ∀ C, axPHP m n C = true → C ∈ PHP m n := by
  intro C h
  simp only [axPHP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨i, hi⟩ | ⟨i, i', j, hne, hC⟩
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inr ⟨i, i', j, hne, hC⟩


variable {V : Type} [DecidableEq V]
theorem sat_res {C D R : Clause V} (r : IsResolvent C D R) (a : V → Bool)
    (hc : ClauseSat a C) (hd : ClauseSat a D) : ClauseSat a R := by
  obtain ⟨v,_,_,rfl⟩ := r
  cases hv : a v with
  | false =>
    obtain ⟨l,hl,ev⟩ := hc
    have ne : l ≠ (v,true) := by
      intro e
      subst l
      simp [hv] at ev
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩
  | true =>
    obtain ⟨l,hl,ev⟩ := hd
    have ne : l ≠ (v,false) := by
      intro e
      subst l
      simp [hv] at ev
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩

-- Walk the requested clauses backwards. A requested axiom is discharged.
-- Replacing a requested conclusion by its two inputs adds at most one
-- request, including when either input is already requested.
theorem support {F : Set (Clause V)} {π : List (Clause V)} (der : IsDerivation F π)
    (G : Finset (Clause V)) (mem : ∀ c ∈ G, c ∈ π) :
    ∃ S : Finset (Clause V), (∀ c ∈ S, c ∈ F) ∧
      (∀ a, (∀ c ∈ S, ClauseSat a c) → ∀ c ∈ G, ClauseSat a c) ∧
      2 * S.card ≤ π.length + G.card := by
  classical
  induction der generalizing G with
  | nil =>
    refine ⟨∅, by simp, ?_, by simp⟩
    intro a _ c hc
    exact False.elim (by simpa using mem c hc)
  | @ax p c _ ax ih =>
    by_cases hc : c ∈ G
    · have rest : ∀ g ∈ G.erase c, g ∈ p := by
        intro g hg
        exact (List.mem_cons.mp (mem g (Finset.mem_of_mem_erase hg))).resolve_left
          (Finset.mem_erase.mp hg).1
      obtain ⟨S,hs,pre,sz⟩ := ih (G.erase c) rest
      refine ⟨insert c S, ?_, ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact ax
        · exact hs _ hg
      · intro a h g hg
        by_cases eq : g = c
        · subst g
          exact h _ (Finset.mem_insert_self _ _)
        · exact pre a (fun k hk => h k (Finset.mem_insert_of_mem hk)) g
            (Finset.mem_erase.mpr ⟨eq,hg⟩)
      · have hi := Finset.card_insert_le c S
        have he := Finset.card_erase_add_one hc
        simp only [List.length_cons]
        omega
    · have rest : ∀ g ∈ G, g ∈ p := fun g hg =>
        (List.mem_cons.mp (mem g hg)).resolve_left (fun e => hc (e ▸ hg))
      obtain ⟨S,hs,pre,sz⟩ := ih G rest
      exact ⟨S,hs,pre,by simp only [List.length_cons]; omega⟩
  | @res p c d r _ cp dp rule ih =>
    by_cases hr : r ∈ G
    · let H := insert c (insert d (G.erase r))
      have rest : ∀ g ∈ H, g ∈ p := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact cp
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact dp
        exact (List.mem_cons.mp (mem g (Finset.mem_of_mem_erase hg))).resolve_left
          (Finset.mem_erase.mp hg).1
      obtain ⟨S,hs,pre,sz⟩ := ih H rest
      refine ⟨S,hs,?_,?_⟩
      · intro a h g hg
        by_cases eq : g = r
        · subst g
          apply sat_res rule a
          · exact pre a h c (Finset.mem_insert_self _ _)
          · exact pre a h d (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact pre a h g (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨eq,hg⟩)))
      · have hi := Finset.card_insert_le c (insert d (G.erase r))
        have hj := Finset.card_insert_le d (G.erase r)
        have he := Finset.card_erase_add_one hr
        dsimp [H] at sz
        simp only [List.length_cons]
        omega
    · have rest : ∀ g ∈ G, g ∈ p := fun g hg =>
        (List.mem_cons.mp (mem g hg)).resolve_left (fun e => hr (e ▸ hg))
      obtain ⟨S,hs,pre,sz⟩ := ih G rest
      exact ⟨S,hs,pre,by simp only [List.length_cons]; omega⟩

abbrev Site := Fin 5 × Fin 4
abbrev C := Clause Site
def trueAt (b : Nat) (i : Site) := b.testBit (4*i.1.val+i.2.val)
def good (b : Nat) (q : C) : Bool := decide (∃ l ∈ q, trueAt b l.1 = l.2)
theorem good_eq (b : Nat) (q : C) : good b q = true ↔ ClauseSat (trueAt b) q := by
  simp [good,ClauseSat]
def allRaw : List C := [{((0, 0), false), ((1, 0), false)},
{((0, 1), false), ((1, 1), false)},
{((0, 2), false), ((1, 2), false)},
{((0, 3), false), ((1, 3), false)},
{((0, 0), false), ((2, 0), false)},
{((1, 0), false), ((2, 0), false)},
{((0, 1), false), ((2, 1), false)},
{((1, 1), false), ((2, 1), false)},
{((0, 2), false), ((2, 2), false)},
{((1, 2), false), ((2, 2), false)},
{((0, 3), false), ((2, 3), false)},
{((1, 3), false), ((2, 3), false)},
{((0, 0), false), ((3, 0), false)},
{((1, 0), false), ((3, 0), false)},
{((2, 0), false), ((3, 0), false)},
{((0, 1), false), ((3, 1), false)},
{((1, 1), false), ((3, 1), false)},
{((2, 1), false), ((3, 1), false)},
{((0, 2), false), ((3, 2), false)},
{((1, 2), false), ((3, 2), false)},
{((2, 2), false), ((3, 2), false)},
{((0, 3), false), ((3, 3), false)},
{((1, 3), false), ((3, 3), false)},
{((2, 3), false), ((3, 3), false)},
{((0, 0), false), ((4, 0), false)},
{((1, 0), false), ((4, 0), false)},
{((2, 0), false), ((4, 0), false)},
{((3, 0), false), ((4, 0), false)},
{((0, 1), false), ((4, 1), false)},
{((1, 1), false), ((4, 1), false)},
{((2, 1), false), ((4, 1), false)},
{((3, 1), false), ((4, 1), false)},
{((0, 2), false), ((4, 2), false)},
{((1, 2), false), ((4, 2), false)},
{((2, 2), false), ((4, 2), false)},
{((3, 2), false), ((4, 2), false)},
{((0, 3), false), ((4, 3), false)},
{((1, 3), false), ((4, 3), false)},
{((2, 3), false), ((4, 3), false)},
{((3, 3), false), ((4, 3), false)},
{((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)},
{((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)},
{((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)},
{((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)},
{((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)}]
theorem inRaw {q : C} (h : q ∈ PHP 5 4) : q ∈ allRaw := by
  rcases h with ⟨i,rfl⟩ | ⟨i,j,k,hne,rfl⟩
  · exact (by decide +kernel : ∀ i : Fin 5,
      (Finset.univ.image (fun j : Fin 4 => ((i,j),true))) ∈ allRaw) i
  · exact (by decide +kernel : ∀ (i j : Fin 5) (k : Fin 4), i≠j →
      ({((i,k),false),((j,k),false)} : C) ∈ allRaw) i j k hne

abbrev J := Fin 45
def ax (i : J) : C := allRaw.getD i ∅
theorem axInj : Function.Injective ax := by decide +kernel
theorem complete {c : C} (h : c∈PHP 5 4) : ∃i : J, ax i=c := by
  have t : allRaw.all (fun a => (List.finRange 45).any (fun i => decide (ax i=a))) = true := by decide +kernel
  obtain ⟨i,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp t c (inRaw h))
  exact ⟨i,of_decide_eq_true e⟩
def bad (w : Nat) : Finset J := Finset.univ.filter (fun i => !(good w (ax i)))
inductive Tree where
  | pack (boards : List Nat)
  | split (i : J) (yes no : Tree)

def packOK (g : C) (ban : Finset J) : List Nat → Finset J → Bool
  | [],_ => true
  | w::ws,p => !(good w g) && decide (Disjoint (bad w \ ban) p) &&
      packOK g ban ws (p ∪ (bad w \ ban))
def check (g : C) (k : Nat) : Tree → Finset J → Finset J → Bool
  | .pack bs,p,n => decide (k≤p.card+bs.length) && packOK g n bs p
  | .split i a b,p,n => check g k a (insert i p) n && check g k b p (insert i n)

theorem packSound {S : Finset J} {g : C}
    (hit : ∀ w, good w g=false → ∃ j∈S,j∈bad w)
    (n : Finset J) (exclude : Disjoint S n) (bs : List Nat) (p : Finset J)
    (ok : packOK g n bs p=true) : (S∩p).card+bs.length ≤ S.card := by
  induction bs generalizing p with
  | nil => simpa using Finset.card_le_card (show S∩p⊆S from Finset.inter_subset_left)
  | cons w ws ih =>
    simp only [packOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨fail,dis⟩,next⟩ := ok
    obtain ⟨j,hj,bj⟩ := hit w fail
    have nd : j∉n := fun z=>Finset.disjoint_left.mp exclude hj z
    have sub : j∈bad w \ n := Finset.mem_sdiff.mpr ⟨bj,nd⟩
    have np : j∉p := fun z=>Finset.disjoint_left.mp dis sub z
    have grow : insert j (S∩p) ⊆ S∩(p∪(bad w \ n)) := by
      intro i mi
      rcases Finset.mem_insert.mp mi with rfl|old
      · exact Finset.mem_inter.mpr ⟨hj,Finset.mem_union_right _ sub⟩
      · obtain ⟨hs,hp⟩:=Finset.mem_inter.mp old
        exact Finset.mem_inter.mpr ⟨hs,Finset.mem_union_left _ hp⟩
    have free : j∉S∩p := fun z=>np (Finset.mem_inter.mp z).2
    have more := Finset.card_le_card grow
    rw [Finset.card_insert_of_notMem free] at more
    have tail := ih _ next
    simp only [List.length_cons]
    omega

theorem checkSound {S : Finset J} {g : C} {k : Nat}
    (hit : ∀ w,good w g=false → ∃ j∈S,j∈bad w)
    (t : Tree) (p n : Finset J) (inc : p⊆S) (exc : Disjoint S n)
    (ok : check g k t p n=true) : k≤S.card := by
  induction t generalizing p n with
  | pack bs =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have b := packSound hit n exc bs p ok.2
    have e : S∩p=p := Finset.inter_eq_right.mpr inc
    rw [e] at b
    exact ok.1.trans b
  | split i yes no y n' =>
    simp only [check,Bool.and_eq_true] at ok
    by_cases h : i∈S
    · exact y _ _ (Finset.insert_subset h inc) exc ok.1
    · apply n' _ _ inc _ ok.2
      apply Finset.disjoint_left.mpr
      intro j hj hn
      rcases Finset.mem_insert.mp hn with rfl|old
      · exact h hj
      · exact Finset.disjoint_left.mp exc hj old

theorem physical (g : C) (k : Nat) (t : Tree) (test : check g k t ∅ ∅=true)
    (π : List C) (drv : IsDerivation (PHP 5 4) π) (hg : g∈π) : 2*k ≤ π.length+1 := by
  classical
  obtain ⟨S,hs,entails,size⟩:=support drv {g} (by intro c hc; exact Finset.mem_singleton.mp hc ▸ hg)
  let Q : Finset J := Finset.univ.filter (fun i=>ax i∈S)
  have hits (w : Nat) (fail : good w g=false) : ∃j∈Q,j∈bad w := by
    by_contra no
    push_neg at no
    have mdl : ∀ c∈S,ClauseSat (trueAt w) c := by
      intro c hc
      obtain ⟨i,rfl⟩:=complete (hs c hc)
      have hi : i∈Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
      have nb := no i hi
      apply (good_eq _ _).mp
      simpa [bad] using nb
    have yes := (good_eq _ _).mpr (entails _ mdl g (Finset.mem_singleton_self _))
    simp [fail] at yes
  have lower := checkSound hits t ∅ ∅ (by simp) (by simp) test
  have incl : Q.image ax ⊆ S := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hi).2
  have card := Finset.card_le_card incl
  rw [Finset.card_image_of_injective Q axInj] at card
  simp only [Finset.card_singleton] at size
  omega

def G0 : C := {((0, 0), false), ((0, 1), false)}
def T0 : Tree := (Tree.split 41 (Tree.split 0 (Tree.split 1 (Tree.split 42 (Tree.split 4 (Tree.split 6 (Tree.split 9 (Tree.split 43 (Tree.pack [17539, 272451, 542787, 267395, 99459, 165955, 280707]) (Tree.pack [66691, 1155, 526403, 264259, 263299, 264323, 132227, 525443])) (Tree.pack [99395, 164931, 533571, 558147, 296003, 541827, 529475, 280707, 525379])) (Tree.pack [82563, 266883, 541251, 262787, 148099, 17027, 295491, 557635, 533571, 279171])) (Tree.pack [541059, 295235, 270723, 147843, 557379, 82563, 262531, 295299, 540995, 16771, 278915])) (Tree.pack [294979, 540803, 266371, 270467, 147587, 295043, 278659, 262275, 16515, 540739, 557123, 82051])) (Tree.pack [295203, 280611, 296995, 295971, 558115, 268323, 542755, 164931, 295555, 541731, 294947, 84003, 18467])) (Tree.pack [295443, 264211, 295955, 296979, 541715, 294931, 540995, 18451, 280595, 558099, 83987, 268355, 149523, 542739])) (Tree.pack [268291, 295171, 83971, 541699, 296963, 295427, 264195, 295939, 542723, 294915, 280579, 149507, 558083, 18435, 272387]))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound0 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G0∈π) : 29 ≤ π.length := by
  have z := physical G0 15 T0 (by decide +kernel) π h m
  omega

def G1 : C := {((0, 0), false), ((1, 1), false)}
def T1 : Tree := (Tree.pack [294945, 542753, 558113, 84001, 295457, 18465, 272417, 295201, 541729, 295969, 296993, 149537, 264225, 280609, 268321])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound1 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G1∈π) : 29 ≤ π.length := by
  have z := physical G1 15 T1 (by decide +kernel) π h m
  omega

def G2 : C := {((0, 0), false), ((0, 1), false), ((0, 2), false)}
def T2 : Tree := (Tree.split 41 (Tree.split 0 (Tree.split 1 (Tree.pack [10375, 266887, 131207, 99463, 541063, 559175]) (Tree.pack [529447, 98343, 33063, 542759, 296999, 524935, 141447])) (Tree.split 42 (Tree.pack [534551, 18455, 133143, 296983, 557383, 529031, 99367]) (Tree.pack [294935, 32791, 532503, 163863, 557079, 98375, 524311, 540695]))) (Tree.split 42 (Tree.split 4 (Tree.split 6 (Tree.pack [137223, 558087, 75783, 526343, 296967, 18439]) (Tree.pack [524807, 98823, 33287, 295431, 528903, 165895, 532999])) (Tree.pack [540935, 524551, 557319, 33031, 528903, 99335, 295175, 532743])) (Tree.pack [557063, 528391, 32775, 540679, 294919, 532487, 163847, 524295, 98311])))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound2 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G2∈π) : 17 ≤ π.length := by
  have z := physical G2 9 T2 (by decide +kernel) π h m
  omega

def G3 : C := {((0, 0), false), ((0, 1), false), ((1, 2), false)}
def T3 : Tree := (Tree.split 42 (Tree.split 4 (Tree.split 6 (Tree.pack [264259, 6211, 75843, 542787, 558147, 165955]) (Tree.pack [98883, 557635, 33347, 541251, 524867, 528963, 533059])) (Tree.pack [557379, 540995, 532803, 295235, 33091, 524611, 529475, 164163])) (Tree.pack [294979, 98371, 540739, 163907, 524355, 532547, 528451, 32835, 557123]))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound3 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G3∈π) : 17 ≤ π.length := by
  have z := physical G3 9 T3 (by decide +kernel) π h m
  omega

def G4 : C := {((0, 0), false), ((1, 1), false), ((2, 2), false)}
def T4 : Tree := (Tree.pack [525345, 558113, 533537, 295969, 99361, 529441, 164897, 541729, 33825])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound4 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G4∈π) : 17 ≤ π.length := by
  have z := physical G4 9 T4 (by decide +kernel) π h m
  omega

def G5 : C := {((0, 0), false), ((0, 1), false), ((0, 2), false), ((0, 3), false)}
def T5 : Tree := (Tree.pack [540943, 262799, 10271, 98383, 136239])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound5 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G5∈π) : 9 ≤ π.length := by
  have z := physical G5 5 T5 (by decide +kernel) π h m
  omega

def G6 : C := {((0, 0), false), ((0, 1), false), ((0, 2), false), ((1, 3), false)}
def T6 : Tree := (Tree.pack [541063, 135, 99463, 272519, 135815])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound6 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G6∈π) : 9 ≤ π.length := by
  have z := physical G6 5 T6 (by decide +kernel) π h m
  omega

def G7 : C := {((0, 0), false), ((0, 1), false), ((1, 2), false), ((1, 3), false)}
def T7 : Tree := (Tree.pack [541123, 195, 99523, 272579, 135875])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound7 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G7∈π) : 9 ≤ π.length := by
  have z := physical G7 5 T7 (by decide +kernel) π h m
  omega

def G8 : C := {((0, 0), false), ((0, 1), false), ((1, 2), false), ((2, 3), false)}
def T8 : Tree := (Tree.pack [2115, 542787, 100419, 272451, 137283])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound8 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G8∈π) : 9 ≤ π.length := by
  have z := physical G8 5 T8 (by decide +kernel) π h m
  omega

def G9 : C := {((0, 0), false), ((1, 1), false), ((2, 2), false), ((3, 3), false)}
def T9 : Tree := (Tree.pack [33825, 164897, 99361, 295969, 558113])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bound9 (π : List C) (h : IsDerivation (PHP 5 4) π) (m : G9∈π) : 9 ≤ π.length := by
  have z := physical G9 5 T9 (by decide +kernel) π h m
  omega
end PEqualNP.Outside.L_pcx_169.GuardPacking
