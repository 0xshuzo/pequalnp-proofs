import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_27564_aux

namespace Wind27564

open scoped BigOperators

def step (a b : Fin 3) : Int :=
  if a = b then 0 else if b = a+1 then 1 else -1

theorem skew : ∀ a b : Fin 3, step a b = -step b a := by decide

theorem paths : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    step a b + step b c = step a d + step d c := by decide

def direction (a b : Fin 3) : Int := if b = a+1 then 1 else 0

theorem stepParity : ∀ a b : Fin 3, a ≠ b → step a b = 2 * direction a b - 1 := by decide

section Winding
variable {n : Nat} [NeZero n]
abbrev Row (n : Nat) := Fin n → Fin 3

theorem shiftSum (f : Fin n → Int) : (∑ i, f (i+1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f

def winding (l : Row n) : Int := ∑ i, step (l i) (l (i+1))

def flux (l m : Row n) : Int := (∑ i, step (l i) (m (i+1))) + (∑ i, step (m i) (l (i+1)))

def crosses (l m : Row n) : Prop :=
  (∀ i, l i ≠ m (i+1)) ∧ (∀ i, m i ≠ l (i+1))

theorem windingNonzero (odd : n % 2 = 1) (l : Row n)
    (h : ∀ i, l i ≠ l (i+1)) : winding l ≠ 0 := by
  have eq : winding l = 2 * (∑ i, direction (l i) (l (i+1))) - (n : Int) := by
    unfold winding
    simp_rw [stepParity _ _ (h _)]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  intro zero
  have odd' : (n : Int) % 2 = 1 := by exact_mod_cast odd
  omega

theorem baseFlux (l m : Row n) (cyc : ∀ i, l i ≠ l (i+1)) (adj : crosses l m) :
    flux l m = 2 * winding l := by
  have square (i : Fin n) :
      step (l i) (m (i+1)) + step (m (i+1)) (l ((i+1)+1)) =
        step (l i) (l (i+1)) + step (l (i+1)) (l ((i+1)+1)) :=
    paths _ _ _ _ (adj.1 i) (adj.2 (i+1)) (cyc i) (cyc (i+1))
  have sum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => square i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    shiftSum (fun j => step (m j) (l (j+1))),shiftSum (fun j => step (l j) (l (j+1)))] at sum
  unfold flux winding
  omega

theorem backwards (l m : Row n) :
    (∑ i, step (l i) (m (i-1))) = -(∑ i, step (m i) (l (i+1))) := by
  calc
    (∑ i, step (l i) (m (i-1))) =
        ∑ i, step (l (i+1)) (m i) := by
      rw [← shiftSum (fun i => step (l i) (m (i-1)))]
      simp
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => skew _ _)

theorem fluxStep (l m r : Row n) (lm : crosses l m) (mr : crosses m r) :
    flux l m = flux m r := by
  have square (i : Fin n) :
      step (l i) (m (i+1)) + step (m (i+1)) (r i) =
        step (l i) (m (i-1)) + step (m (i-1)) (r i) := by
    apply paths
    · exact lm.1 i
    · exact (mr.2 i).symm
    · exact (by simpa using lm.2 (i-1) : m (i-1) ≠ l i).symm
    · simpa using mr.1 (i-1)
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => square i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,backwards l m] at eq
  have left : (∑ i, step (m (i+1)) (r i)) = -(∑ i, step (r i) (m (i+1))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => skew _ _)
  have right : (∑ i, step (m (i-1)) (r i)) = ∑ i, step (m i) (r (i+1)) := by
    rw [← shiftSum (fun i => step (m (i-1)) (r i))]
    simp
  rw [left,right] at eq
  unfold flux
  omega

theorem apexFlux (l : Row n) (a : Fin 3) : flux l (fun _ => a) = 0 := by
  unfold flux
  change (∑ i, step (l i) a) + (∑ i, step a (l (i+1))) = 0
  rw [shiftSum (fun i => step a (l i))]
  have eq : (∑ i, step (l i) a) = -(∑ i, step a (l i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => skew _ _)
  rw [eq,neg_add_cancel]

theorem toApex (l : Row n) (a : Fin 3) (h : ∀ i, l i ≠ a) : crosses l (fun _ => a) :=
  ⟨h,fun i => (h (i+1)).symm⟩

theorem impossibleTwo (odd : n % 2 = 1) (l m : Row n) (a : Fin 3)
    (cyc : ∀ i, l i ≠ l (i+1)) (lm : crosses l m) (apex : ∀ i, m i ≠ a) : False := by
  have eq := (baseFlux l m cyc lm).symm.trans (fluxStep l m _ lm (toApex m a apex))
  rw [apexFlux] at eq
  exact windingNonzero odd l cyc (by omega)

theorem impossibleFour (odd : n % 2 = 1) (l m r s : Row n) (a : Fin 3)
    (cyc : ∀ i, l i ≠ l (i+1)) (lm : crosses l m) (mr : crosses m r) (rs : crosses r s)
    (apex : ∀ i, s i ≠ a) : False := by
  have eq := (baseFlux l m cyc lm).symm.trans ((fluxStep l m r lm mr).trans ((fluxStep m r s mr rs).trans
    ((fluxStep r s _ rs (toApex s a apex)).trans (apexFlux s a))))
  exact windingNonzero odd l cyc (by omega)

end Winding

end Wind27564

namespace Graph27564

open Wind27564

def edges : List (Nat × Nat) := [(0, 26), (0, 37), (0, 43), (1, 15), (1, 21),
       (1, 39), (1, 45), (2, 24), (2, 31), (2, 44),
       (2, 46), (3, 11), (3, 27), (3, 29), (3, 40),
       (4, 18), (4, 27), (4, 40), (4, 42), (5, 16),
       (5, 17), (5, 28), (5, 30), (6, 13), (6, 37),
       (6, 43), (7, 10), (7, 12), (7, 20), (7, 32),
       (8, 9), (8, 13), (8, 37), (9, 15), (9, 21),
       (9, 38), (10, 33), (10, 37), (11, 18), (11, 35),
       (11, 42), (12, 26), (12, 39), (12, 41), (13, 15),
       (13, 34), (14, 19), (14, 23), (14, 37), (15, 16),
       (16, 34), (16, 45), (17, 19), (17, 23), (17, 45),
       (18, 29), (18, 33), (19, 22), (19, 30), (20, 26),
       (20, 37), (21, 31), (21, 44), (22, 37), (22, 46),
       (23, 27), (23, 29), (23, 32), (23, 35), (23, 42),
       (24, 28), (24, 30), (24, 41), (25, 31), (25, 37),
       (25, 46), (26, 36), (28, 34), (28, 36), (30, 46),
       (31, 38), (32, 39), (32, 45), (33, 40), (34, 43),
       (35, 40), (36, 41), (36, 43), (37, 38), (39, 44),
       (41, 44)]

def linked (extra : Nat × Nat) (u v : Nat) : Bool :=
  (extra :: edges).contains (u,v) || (extra :: edges).contains (v,u)

def proper (col : Nat → Fin 3) : Prop := ∀ e ∈ edges, col e.1 ≠ col e.2

theorem linkedDiff (col : Nat → Fin 3) (good : proper col) (extra : Nat × Nat)
    (different : col extra.1 ≠ col extra.2) {u v : Nat} (h : linked extra u v = true) :
    col u ≠ col v := by
  have ordered {p q : Nat} (mem : (p,q) ∈ extra :: edges) : col p ≠ col q := by
    rcases List.mem_cons.mp mem with eq | mem
    · rw [show p = extra.1 from congrArg Prod.fst eq,show q = extra.2 from congrArg Prod.snd eq]
      exact different
    · exact good (p,q) mem
  unfold linked at h
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h
  exact h.elim ordered (fun mem => (ordered mem).symm)

def left0 (i : Fin 5) : Nat := ([3, 11, 18, 4, 40] : List Nat).getD i.val 0
def left1 (i : Fin 5) : Nat := ([35, 29, 42, 33, 27] : List Nat).getD i.val 0

theorem leftChecks (i : Fin 5) :
    linked (23,33) (left0 i) (left0 (i+1)) = true ∧
    linked (23,33) (left0 i) (left1 (i+1)) = true ∧
    linked (23,33) (left1 i) (left0 (i+1)) = true ∧
    linked (23,33) (left1 i) 23 = true := by
  revert i
  decide

theorem leftEqual (col : Nat → Fin 3) (good : proper col) : col 23 = col 33 := by
  by_contra ne
  have edge {u v : Nat} (h : linked (23,33) u v = true) := linkedDiff col good (23,33) ne h
  have bottom (i : Fin 5) := edge (leftChecks i).1
  have between0 : crosses (fun i => col (left0 i)) (fun i => col (left1 i)) :=
    ⟨fun i => edge (leftChecks i).2.1,
      fun i => edge (leftChecks i).2.2.1⟩
  have top (i : Fin 5) := edge (leftChecks i).2.2.2
  exact impossibleTwo (n := 5) (by decide) (fun i => col (left0 i)) (fun i => col (left1 i)) (col 23) bottom between0 top

def right0 (i : Fin 9) : Nat := ([1, 39, 44, 41, 24, 28, 5, 16, 45] : List Nat).getD i.val 0
def right1 (i : Fin 9) : Nat := ([32, 21, 12, 2, 36, 30, 34, 17, 15] : List Nat).getD i.val 0
def right2 (i : Fin 9) : Nat := ([9, 7, 31, 26, 46, 43, 19, 13, 23] : List Nat).getD i.val 0
def right3 (i : Fin 9) : Nat := ([10, 38, 20, 25, 0, 22, 6, 14, 8] : List Nat).getD i.val 0

theorem rightChecks (i : Fin 9) :
    linked (23,10) (right0 i) (right0 (i+1)) = true ∧
    linked (23,10) (right0 i) (right1 (i+1)) = true ∧
    linked (23,10) (right1 i) (right0 (i+1)) = true ∧
    linked (23,10) (right1 i) (right2 (i+1)) = true ∧
    linked (23,10) (right2 i) (right1 (i+1)) = true ∧
    linked (23,10) (right2 i) (right3 (i+1)) = true ∧
    linked (23,10) (right3 i) (right2 (i+1)) = true ∧
    linked (23,10) (right3 i) 37 = true := by
  revert i
  decide

theorem rightEqual (col : Nat → Fin 3) (good : proper col) : col 23 = col 10 := by
  by_contra ne
  have edge {u v : Nat} (h : linked (23,10) u v = true) := linkedDiff col good (23,10) ne h
  have bottom (i : Fin 9) := edge (rightChecks i).1
  have between0 : crosses (fun i => col (right0 i)) (fun i => col (right1 i)) :=
    ⟨fun i => edge (rightChecks i).2.1,
      fun i => edge (rightChecks i).2.2.1⟩
  have between1 : crosses (fun i => col (right1 i)) (fun i => col (right2 i)) :=
    ⟨fun i => edge (rightChecks i).2.2.2.1,
      fun i => edge (rightChecks i).2.2.2.2.1⟩
  have between2 : crosses (fun i => col (right2 i)) (fun i => col (right3 i)) :=
    ⟨fun i => edge (rightChecks i).2.2.2.2.2.1,
      fun i => edge (rightChecks i).2.2.2.2.2.2.1⟩
  have top (i : Fin 9) := edge (rightChecks i).2.2.2.2.2.2.2
  exact impossibleFour (n := 9) (by decide) (fun i => col (right0 i)) (fun i => col (right1 i)) (fun i => col (right2 i)) (fun i => col (right3 i)) (col 37) bottom between0 between1 between2 top

theorem contradiction (col : Nat → Fin 3) (good : proper col) : False :=
  good (10,33) (by decide) ((rightEqual col good).symm.trans (leftEqual col good))

end Graph27564

end PEqualNP.Outside.L_lib_27564_aux

open PEqualNP.Outside.L_lib_27564_aux

theorem PEqualNP.Outside.L_lib_27564 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 26), (0, 37), (0, 43), (1, 15), (1, 21),
       (1, 39), (1, 45), (2, 24), (2, 31), (2, 44),
       (2, 46), (3, 11), (3, 27), (3, 29), (3, 40),
       (4, 18), (4, 27), (4, 40), (4, 42), (5, 16),
       (5, 17), (5, 28), (5, 30), (6, 13), (6, 37),
       (6, 43), (7, 10), (7, 12), (7, 20), (7, 32),
       (8, 9), (8, 13), (8, 37), (9, 15), (9, 21),
       (9, 38), (10, 33), (10, 37), (11, 18), (11, 35),
       (11, 42), (12, 26), (12, 39), (12, 41), (13, 15),
       (13, 34), (14, 19), (14, 23), (14, 37), (15, 16),
       (16, 34), (16, 45), (17, 19), (17, 23), (17, 45),
       (18, 29), (18, 33), (19, 22), (19, 30), (20, 26),
       (20, 37), (21, 31), (21, 44), (22, 37), (22, 46),
       (23, 27), (23, 29), (23, 32), (23, 35), (23, 42),
       (24, 28), (24, 30), (24, 41), (25, 31), (25, 37),
       (25, 46), (26, 36), (28, 34), (28, 36), (30, 46),
       (31, 38), (32, 39), (32, 45), (33, 40), (34, 43),
       (35, 40), (36, 41), (36, 43), (37, 38), (39, 44),
       (41, 44)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E h
  subst E
  rintro ⟨col,good⟩
  exact Graph27564.contradiction col good
