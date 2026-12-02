import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_169.Matching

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

theorem private_floor (goal : C) (need : List C) (boards : List Nat)
    (test : need.all (fun c => boards.any (fun b =>
      !(good b goal) && allRaw.all (fun d => decide (d = c) || good b d))) = true)
    (π : List C) (drv : IsDerivation (PHP 5 4) π) (hg : goal ∈ π) :
    2 * need.toFinset.card ≤ π.length + 1 := by
  classical
  obtain ⟨S,hs,entails,size⟩ := support drv {goal}
    (by intro c hc; exact Finset.mem_singleton.mp hc ▸ hg)
  have incl : need.toFinset ⊆ S := by
    intro c h
    obtain ⟨b,_,hboard⟩ := List.any_eq_true.mp (List.all_eq_true.mp test c (List.mem_toFinset.mp h))
    simp only [Bool.and_eq_true] at hboard
    obtain ⟨ng,allok⟩ := hboard
    by_contra absent
    have model : ∀ d ∈ S, ClauseSat (trueAt b) d := by
      intro d hd
      have z := List.all_eq_true.mp allok d (inRaw (hs d hd))
      have neq : d ≠ c := fun eq => absent (eq ▸ hd)
      exact (good_eq _ _).mp (by simpa [neq] using z)
    have yes := (good_eq _ _).mpr (entails _ model goal (Finset.mem_singleton_self _))
    simp [yes] at ng
  have ct := Finset.card_le_card incl
  simp only [Finset.card_singleton] at size
  omega
namespace T2
def cert : List (Clause (Fin 5 × Fin 4) × Option (Nat × Nat × (Fin 5 × Fin 4))) := [
  ({((0, 0), false), ((1, 1), false)}, some (7, 0, (2, 3))),
  ({((0, 0), false), ((1, 1), false), ((2, 3), false)}, some (1, 0, (4, 3))),
  ({((2, 3), false), ((4, 3), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((2, 3), false), ((4, 3), true)}, some (1, 0, (3, 3))),
  ({((2, 3), false), ((3, 3), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((3, 3), true), ((4, 3), true)}, some (8, 0, (4, 2))),
  ({((0, 0), false), ((1, 1), false), ((3, 3), true), ((4, 2), false)}, some (14, 0, (3, 2))),
  ({((3, 2), false), ((4, 2), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((2, 3), true)}, some (17, 0, (2, 2))),
  ({((0, 0), false), ((1, 1), false), ((2, 2), false)}, some (1, 0, (4, 2))),
  ({((2, 2), false), ((4, 2), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((2, 2), false), ((4, 2), true)}, some (1, 0, (3, 2))),
  ({((2, 2), false), ((3, 2), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((3, 2), true), ((4, 2), true)}, some (0, 5, (4, 3))),
  ({((0, 0), false), ((1, 1), false), ((4, 2), true), ((4, 3), true)}, some (1, 0, (4, 1))),
  ({((1, 1), false), ((4, 1), false)}, none),
  ({((0, 0), false), ((4, 1), true), ((4, 2), true), ((4, 3), true)}, some (1, 0, (4, 0))),
  ({((0, 0), false), ((4, 0), false)}, none),
  ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)}, none),
  ({((0, 0), false), ((1, 1), false), ((3, 2), true), ((4, 3), false)}, some (1, 0, (3, 3))),
  ({((3, 3), false), ((4, 3), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((3, 2), true), ((3, 3), true)}, some (1, 0, (3, 1))),
  ({((1, 1), false), ((3, 1), false)}, none),
  ({((0, 0), false), ((3, 1), true), ((3, 2), true), ((3, 3), true)}, some (1, 0, (3, 0))),
  ({((0, 0), false), ((3, 0), false)}, none),
  ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)}, none),
  ({((0, 0), false), ((1, 1), false), ((2, 2), true), ((2, 3), true)}, some (1, 0, (2, 1))),
  ({((1, 1), false), ((2, 1), false)}, none),
  ({((0, 0), false), ((2, 1), true), ((2, 2), true), ((2, 3), true)}, some (1, 0, (2, 0))),
  ({((0, 0), false), ((2, 0), false)}, none),
  ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)}, none)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem guard : ∃ π : List (Clause (Fin 5 × Fin 4)), IsDerivation (PHP 5 4) π ∧
    {((0, 0), false), ((1, 1), false)} ∈ π ∧ π.length = 31 := by
  refine ⟨cert.map Prod.fst, chkR_sound _ _ (axPHP_sound 5 4) _ (by decide +kernel), ?_, by decide⟩
  exact List.mem_cons_self
def basis : List C := [{((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)},
{((0, 0), false), ((2, 0), false)},
{((1, 1), false), ((2, 1), false)},
{((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)},
{((0, 0), false), ((3, 0), false)},
{((1, 1), false), ((3, 1), false)},
{((3, 3), false), ((4, 3), false)},
{((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)},
{((0, 0), false), ((4, 0), false)},
{((1, 1), false), ((4, 1), false)},
{((2, 2), false), ((3, 2), false)},
{((2, 2), false), ((4, 2), false)},
{((3, 2), false), ((4, 2), false)},
{((2, 3), false), ((3, 3), false)},
{((2, 3), false), ((4, 3), false)}]
def boards : List Nat := [294945, 295201, 295457, 264225, 268321, 272417, 558113, 18465, 84001, 149537, 541729, 295969, 280609, 296993, 542753]
theorem lower (π : List C) (drv : IsDerivation (PHP 5 4) π) (hg : {((0, 0), false), ((1, 1), false)} ∈ π) : 29 ≤ π.length := by
  have z := private_floor {((0, 0), false), ((1, 1), false)} basis boards (by decide +kernel) π drv hg
  have n : basis.toFinset.card = 15 := by decide
  omega
end T2
namespace T3
def cert : List (Clause (Fin 5 × Fin 4) × Option (Nat × Nat × (Fin 5 × Fin 4))) := [
  ({((0, 0), false), ((1, 1), false), ((2, 2), false)}, some (2, 0, (4, 3))),
  ({((0, 0), false), ((1, 1), false), ((2, 2), false), ((4, 3), false)}, some (8, 0, (3, 3))),
  ({((3, 3), false), ((4, 3), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((2, 2), false), ((4, 3), true)}, some (1, 0, (4, 2))),
  ({((2, 2), false), ((4, 2), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((4, 2), true), ((4, 3), true)}, some (1, 0, (4, 1))),
  ({((1, 1), false), ((4, 1), false)}, none),
  ({((0, 0), false), ((4, 1), true), ((4, 2), true), ((4, 3), true)}, some (1, 0, (4, 0))),
  ({((0, 0), false), ((4, 0), false)}, none),
  ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)}, none),
  ({((0, 0), false), ((1, 1), false), ((2, 2), false), ((3, 3), true)}, some (1, 0, (3, 2))),
  ({((2, 2), false), ((3, 2), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((3, 2), true), ((3, 3), true)}, some (1, 0, (3, 1))),
  ({((1, 1), false), ((3, 1), false)}, none),
  ({((0, 0), false), ((3, 1), true), ((3, 2), true), ((3, 3), true)}, some (1, 0, (3, 0))),
  ({((0, 0), false), ((3, 0), false)}, none),
  ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)}, none)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem guard : ∃ π : List (Clause (Fin 5 × Fin 4)), IsDerivation (PHP 5 4) π ∧
    {((0, 0), false), ((1, 1), false), ((2, 2), false)} ∈ π ∧ π.length = 17 := by
  refine ⟨cert.map Prod.fst, chkR_sound _ _ (axPHP_sound 5 4) _ (by decide +kernel), ?_, by decide⟩
  exact List.mem_cons_self
def basis : List C := [{((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)},
{((0, 0), false), ((3, 0), false)},
{((1, 1), false), ((3, 1), false)},
{((2, 2), false), ((3, 2), false)},
{((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)},
{((0, 0), false), ((4, 0), false)},
{((1, 1), false), ((4, 1), false)},
{((2, 2), false), ((4, 2), false)},
{((3, 3), false), ((4, 3), false)}]
def boards : List Nat := [525345, 529441, 533537, 541729, 33825, 99361, 164897, 295969, 558113]
theorem lower (π : List C) (drv : IsDerivation (PHP 5 4) π) (hg : {((0, 0), false), ((1, 1), false), ((2, 2), false)} ∈ π) : 17 ≤ π.length := by
  have z := private_floor {((0, 0), false), ((1, 1), false), ((2, 2), false)} basis boards (by decide +kernel) π drv hg
  have n : basis.toFinset.card = 9 := by decide
  omega
end T3
namespace T4
def cert : List (Clause (Fin 5 × Fin 4) × Option (Nat × Nat × (Fin 5 × Fin 4))) := [
  ({((0, 0), false), ((1, 1), false), ((2, 2), false), ((3, 3), false)}, some (1, 0, (4, 3))),
  ({((3, 3), false), ((4, 3), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((2, 2), false), ((4, 3), true)}, some (1, 0, (4, 2))),
  ({((2, 2), false), ((4, 2), false)}, none),
  ({((0, 0), false), ((1, 1), false), ((4, 2), true), ((4, 3), true)}, some (1, 0, (4, 1))),
  ({((1, 1), false), ((4, 1), false)}, none),
  ({((0, 0), false), ((4, 1), true), ((4, 2), true), ((4, 3), true)}, some (1, 0, (4, 0))),
  ({((0, 0), false), ((4, 0), false)}, none),
  ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)}, none)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem guard : ∃ π : List (Clause (Fin 5 × Fin 4)), IsDerivation (PHP 5 4) π ∧
    {((0, 0), false), ((1, 1), false), ((2, 2), false), ((3, 3), false)} ∈ π ∧ π.length = 9 := by
  refine ⟨cert.map Prod.fst, chkR_sound _ _ (axPHP_sound 5 4) _ (by decide +kernel), ?_, by decide⟩
  exact List.mem_cons_self
def basis : List C := [{((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)},
{((0, 0), false), ((4, 0), false)},
{((1, 1), false), ((4, 1), false)},
{((2, 2), false), ((4, 2), false)},
{((3, 3), false), ((4, 3), false)}]
def boards : List Nat := [33825, 99361, 164897, 295969, 558113]
theorem lower (π : List C) (drv : IsDerivation (PHP 5 4) π) (hg : {((0, 0), false), ((1, 1), false), ((2, 2), false), ((3, 3), false)} ∈ π) : 9 ≤ π.length := by
  have z := private_floor {((0, 0), false), ((1, 1), false), ((2, 2), false), ((3, 3), false)} basis boards (by decide +kernel) π drv hg
  have n : basis.toFinset.card = 5 := by decide
  omega
end T4
end PEqualNP.Outside.L_pcx_169.Matching
