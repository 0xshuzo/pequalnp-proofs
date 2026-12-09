import Mathlib

namespace MatchingRectangleFloor.OrbitLaw
open Finset

/-- Two marked configurations with the same histogram differ by a relabeling
of their ground set.  A pair of subset indicators uses four marks. -/
theorem relabel {I K : Type} [Fintype I] [DecidableEq K] (a b : I → K)
    (same : ∀ k, Fintype.card {i // a i = k} = Fintype.card {i // b i = k}) :
    ∃ e : Equiv.Perm I, ∀ i, b (e i) = a i := by
  classical
  let f (k : K) : {i // a i = k} ≃ {i // b i = k} := Fintype.equivOfCardEq (same k)
  let e : Equiv.Perm I :=
    ((Equiv.sigmaFiberEquiv a).symm.trans (Equiv.sigmaCongrRight f)).trans
      (Equiv.sigmaFiberEquiv b)
  exact ⟨e,fun i => (f (a i) ⟨i,rfl⟩).property⟩

/-- Uniformly permuting a marked configuration gives the same law whenever
its mark histogram agrees. Test functions may depend on the whole board. -/
theorem orbit_law {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
    (a b : I → K) (test : (I → K) → ℚ)
    (same : ∀ k, Fintype.card {i // a i = k} = Fintype.card {i // b i = k}) :
    (∑ p : Equiv.Perm I, test (fun i => a (p i))) =
      ∑ p : Equiv.Perm I, test (fun i => b (p i)) := by
  classical
  obtain ⟨e,he⟩ := relabel a b same
  let rotate : Equiv.Perm (Equiv.Perm I) :=
    { toFun := fun p => p.trans e
      invFun := fun p => p.trans e.symm
      left_inv := by intro p; ext i; simp
      right_inv := by intro p; ext i; simp }
  let g : Equiv.Perm I → ℚ := fun p => test (fun i => b (p i))
  calc
    _ = ∑ p : Equiv.Perm I, g (rotate p) := by
      apply sum_congr rfl
      intro p _
      change test (fun i => a (p i)) = test (fun i => b (e (p i)))
      simp only [he]
    _ = _ := Equiv.sum_comp rotate g

/-- The four cardinalities of the joint binary labeling are fixed by the
two individual counts, their overlap, and the total size. -/
theorem marginals {total ar br both : ℕ} (a b : Bool → Bool → ℕ)
    (atot : a false false+a false true+a true false+a true true = total)
    (btot : b false false+b false true+b true false+b true true = total)
    (arow : a true false+a true true = ar) (brow : b true false+b true true = ar)
    (acol : a false true+a true true = br) (bcol : b false true+b true true = br)
    (aint : a true true = both) (bint : b true true = both) :
    ∀ x y, a x y = b x y := by
  intro x y
  cases x <;> cases y <;> omega

end MatchingRectangleFloor.OrbitLaw

namespace MatchingRectangleFloor.PairHistogram
open Finset
variable {I : Type} [Fintype I]

def cell (a b : I → Bool) (x y : Bool) : Finset I := univ.filter (fun i => a i = x ∧ b i = y)

theorem split (s : Finset I) (a : I → Bool) :
    (s.filter (fun i => a i = false)).card + (s.filter (fun i => a i = true)).card = s.card := by
  have hsplit : s.filter (fun i => ¬ a i = false) = s.filter (fun i => a i = true) := by
    ext i
    cases h : a i <;> simp [h]
  rw [← hsplit]
  exact card_filter_add_card_filter_not _

theorem row (a b : I → Bool) (x : Bool) :
    (cell a b x false).card + (cell a b x true).card = (univ.filter (fun i => a i = x)).card := by
  simpa only [cell,filter_filter] using split (univ.filter (fun i => a i = x)) b

theorem col (a b : I → Bool) (y : Bool) :
    (cell a b false y).card + (cell a b true y).card = (univ.filter (fun i => b i = y)).card := by
  simpa only [cell,filter_filter, and_comm] using split (univ.filter (fun i => b i = y)) a

theorem total (a b : I → Bool) :
    (cell a b false false).card+(cell a b false true).card+
      (cell a b true false).card+(cell a b true true).card = Fintype.card I := by
  have r := row a b false
  have s := row a b true
  have t := split (univ : Finset I) a
  rw [card_univ] at t
  omega

theorem fiber (a b : I → Bool) (x y : Bool) :
    Fintype.card {i // (a i,b i) = (x,y)} = (cell a b x y).card := by
  classical
  let e : {i // (a i,b i) = (x,y)} ≃ {i // i ∈ cell a b x y} :=
    Equiv.subtypeEquivRight (by intro i; simp [cell, Prod.mk.injEq])
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- On an actual pair of bit strings, three statistics determine its entire
orbit under simultaneous ground relabeling: both weights, plus overlap. -/
theorem equal_fibers (a b c d : I → Bool)
    (r : (univ.filter (fun i => a i = true)).card = (univ.filter (fun i => c i = true)).card)
    (s : (univ.filter (fun i => b i = true)).card = (univ.filter (fun i => d i = true)).card)
    (k : (cell a b true true).card = (cell c d true true).card) :
    ∀ z : Bool × Bool, Fintype.card {i // (a i,b i) = z} = Fintype.card {i // (c i,d i) = z} := by
  have x := row a b true
  have y := row c d true
  have u := col a b true
  have v := col c d true
  have w := total a b
  have t := total c d
  rintro ⟨i,j⟩
  rw [fiber,fiber]
  cases i <;> cases j <;> omega

end MatchingRectangleFloor.PairHistogram

namespace MatchingRectangleFloor.SharedPoint
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
abbrev G (J : Type) := Option (J ⊕ J)

def leftEmb : J ↪ G J := ⟨fun j => some (.inl j), by intro _ _ h; simpa using h⟩
def rightEmb : J ↪ G J := ⟨fun j => some (.inr j), by intro _ _ h; simpa using h⟩
@[simp] theorem left_value (j : J) : leftEmb j = some (Sum.inl j) := rfl
@[simp] theorem right_value (j : J) : rightEmb j = some (Sum.inr j) := rfl
def localSet (e : J ↪ G J) (s : Finset J) (v : Bool) : Finset (G J) :=
  if v then insert none (sᶜ.map e) else s.map e

theorem local_card (e : J ↪ G J) (ne : ∀ i, e i ≠ none) (s : Finset J) (l : ℕ)
    (hj : Fintype.card J+1=2*l) (hs : s.card=l) (v : Bool) :
    (localSet e s v).card = l := by
  have n : none ∉ sᶜ.map e := by
    intro hi
    obtain ⟨i,_,he⟩ := mem_map.mp hi
    exact ne i he
  cases v <;> simp [localSet, n, card_compl,hs] <;> omega

theorem overlap (a b : Finset J) (x y : Bool) :
    localSet leftEmb a x ∩ localSet rightEmb b y =
      if x && y then {none} else ∅ := by
  ext i
  cases i with
  | none => cases x <;> cases y <;> simp [localSet,mem_map]
  | some i =>
    cases i <;> cases x <;> cases y <;> simp [localSet,mem_map]

noncomputable def testOrbit (f : (G J → Bool × Bool) → ℚ) (a b : Finset (G J)) : ℚ :=
  ∑ p : Equiv.Perm (G J), f (fun i => (decide (p i ∈ a),decide (p i ∈ b)))

/-- Every independently selected pair of local sets has the same orbit
average for any fixed intersection status. This gives the three disjoint
cross terms and the unique-intersection term without a protocol tree. -/
theorem common_law (l : ℕ) (hj : Fintype.card J+1=2*l)
    (a b c d : Finset J) (ha : a.card=l) (hb : b.card=l) (hc : c.card=l) (hd : d.card=l)
    (x y x' y' : Bool) (xy : (x && y) = (x' && y'))
    (f : (G J → Bool × Bool) → ℚ) :
    testOrbit f (localSet leftEmb a x) (localSet rightEmb b y) =
      testOrbit f (localSet leftEmb c x') (localSet rightEmb d y') := by
  classical
  have filt (s : Finset (G J)) : (univ.filter (fun i => decide (i∈s) = true)) = s := by
    ext i; simp
  let indicator (s : Finset (G J)) (i : G J) := decide (i∈s)
  let A := localSet leftEmb a x
  let B := localSet rightEmb b y
  let C := localSet leftEmb c x'
  let D := localSet rightEmb d y'
  refine OrbitLaw.orbit_law (fun i => (indicator A i, indicator B i)) (fun i => (indicator C i, indicator D i)) f
    (PairHistogram.equal_fibers (indicator A) (indicator B) (indicator C) (indicator D) ?_ ?_ ?_)
  all_goals dsimp only [indicator,A,B,C,D]
  · simp only [filt]
    exact (local_card leftEmb (by intro j; simp [leftEmb]) a l hj ha x).trans
      (local_card leftEmb (by intro j; simp [leftEmb]) c l hj hc x').symm
  · simp only [filt]
    exact (local_card rightEmb (by intro j; simp [rightEmb]) b l hj hb y).trans
      (local_card rightEmb (by intro j; simp [rightEmb]) d l hj hd y').symm
  · have eq (s t : Finset (G J)) : PairHistogram.cell (fun i => decide (i∈s))
        (fun i => decide (i∈t)) true true = s ∩ t := by
      ext i
      simp [PairHistogram.cell]
    rw [eq,eq,overlap,overlap,xy]

end MatchingRectangleFloor.SharedPoint

namespace MatchingRectangleFloor.RectangleMixture
open Finset SharedPoint

/-- Average row-choice and column-choice independently, then average the
single shared public permutation. This uses all four test distributions. -/
theorem mixture {P A B : Type} [Fintype P] (S : Finset A) (T : Finset B)
    (u : P → A → ℚ) (v : P → B → ℚ) (k : ℚ)
    (fiber : ∀ a∈S, ∀ b∈T, (∑ p,u p a*v p b) = k) :
    (∑ p, (∑ a∈S,u p a)*(∑ b∈T,v p b)) = (S.card:ℚ)*T.card*k := by
  calc
    _ = ∑ p, ∑ a∈S, ∑ b∈T, u p a*v p b := by
      apply sum_congr rfl
      intro p _
      simp only [sum_mul,mul_sum]
      rw [sum_comm]
    _ = ∑ a∈S, ∑ b∈T, ∑ p, u p a*v p b := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = ∑ a∈S, ∑ _b∈T, k := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      exact fiber a ha b hb
    _ = _ := by simp; ring

variable {J : Type} [Fintype J] [DecidableEq J]
noncomputable def density (e : J ↪ G J) (S : Finset (Finset J)) (v : Bool)
    (U : (G J → Bool) → ℚ) (p : Equiv.Perm (G J)) : ℚ :=
  (∑ s∈S,U (fun i => decide (p i ∈ localSet e s v)))/S.card

theorem physical_mix (l : ℕ) (hj : Fintype.card J+1=2*l)
    (S : Finset (Finset J)) (nonempty : S.Nonempty) (weights : ∀ s∈S,s.card=l)
    (a b : Finset J) (ha : a.card=l) (hb : b.card=l)
    (x y x' y' : Bool) (xy : (x && y)=(x' && y'))
    (U W : (G J → Bool) → ℚ) :
    (∑ p, density leftEmb S x U p * density rightEmb S y W p) =
      testOrbit (fun w => U (fun i => (w i).1)*W (fun i => (w i).2))
        (localSet leftEmb a x') (localSet rightEmb b y') := by
  let k := testOrbit (fun w => U (fun i => (w i).1)*W (fun i => (w i).2))
        (localSet leftEmb a x') (localSet rightEmb b y')
  let u := fun (p : Equiv.Perm (G J)) (s : Finset J) =>
    U (fun i => decide (p i ∈ localSet leftEmb s x))
  let v := fun (p : Equiv.Perm (G J)) (s : Finset J) =>
    W (fun i => decide (p i ∈ localSet rightEmb s y))
  have mass := mixture S S u v k (fun s hs t ht => common_law l hj
    s t a b (weights s hs) (weights t ht) ha hb x y x' y' xy (fun w => U (fun i => (w i).1)*W (fun i => (w i).2)))
  have hc : (S.card:ℚ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
  change (∑ p,(∑ a∈S,u p a)/S.card*((∑ b∈S,v p b)/S.card)) = k
  simp only [div_mul_div_comm,← sum_div,mass]
  field_simp
  <;> ring

end MatchingRectangleFloor.RectangleMixture
