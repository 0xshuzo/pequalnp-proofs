import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18808.Expansion

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable def degree {n : ℕ} (i : Fin n) (F : DMFormula n) : ℕ :=
  DMFormula.rec (motive := fun _ => ℕ) (fun j _ => if j = i then 1 else 0)
    (fun _ _ a b => a + b) (fun _ _ a b => max a b) F

def valid {n : ℕ} (f : DMFormula n) := DMFormula.rec (motive := fun _ => Prop)
  (fun _ b => b = true)
  (fun a b p q => p ∧ q ∧ ¬∃ j, a = DMFormula.lit j true ∧ b = DMFormula.lit j true)
  (fun a b p q => p ∧ q ∧ ¬∃ j, a = DMFormula.lit j true ∧ b = DMFormula.lit j true) f
def atWire {n} (i : ℕ) (F : DMFormula n) := valid F ∧ ∀ j, F = DMFormula.lit j true → i = j.val
def shaped (n : ℕ) (gs : List Gate) : Prop :=
  ∀ j g, gs[j]? = some g →
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    ∃ a b, g.inputs = [a,b] ∧ a ≠ b ∧ a < n+j ∧ b < n+j

private def leafAt {n : ℕ} (T : List (DMFormula n)) (i : ℕ) : ℕ :=
  (T[i]?.map DMFormula.leaves).getD 0

private def leafSum {n : ℕ} (T : List (DMFormula n)) (R : List ℕ) : ℕ :=
  (R.map (leafAt T)).sum

private theorem leafSum_append {n : ℕ} (T : List (DMFormula n)) (R S : List ℕ) :
    leafSum T (R ++ S) = leafSum T R + leafSum T S := by
  simp [leafSum]

private theorem leafSum_old {n : ℕ} (T : List (DMFormula n)) (F : DMFormula n)
    (R : List ℕ) (h : ∀ i ∈ R, i < T.length) :
    leafSum (T ++ [F]) R = leafSum T R := by
  unfold leafSum
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [leafAt, List.getElem?_append_left (h i hi)]

private theorem leafAt_last {n : ℕ} (T : List (DMFormula n)) (F : DMFormula n) :
    leafAt (T ++ [F]) T.length = F.leaves := by
  simp [leafAt]

private theorem getMap {n : ℕ} {α : Type} {T : List (DMFormula n)} {i : ℕ} {F : DMFormula n}
    (h : T[i]? = some F) (f : DMFormula n → α) (base : α) :
    (T.map f).getD i base = f F := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]

-- For several queried wires, count the leaves of their expansions together.
-- A final gate may be expanded at most once because its wire has one use.
private theorem snocBudget {n : ℕ} (gs : List Gate) (g : Gate)
    (T : List (DMFormula n)) (F : DMFormula n) (a b : ℕ)
    (len : T.length = n + gs.length) (inputs : g.inputs = [a,b])
    (oldA : a < T.length) (oldB : b < T.length)
    (newLeaves : F.leaves = leafAt T a + leafAt T b)
    (earlier : ∀ R : List ℕ,
      ((R ++ gs.flatMap Gate.inputs).filter (fun i => decide (n ≤ i))).Nodup →
      (∀ r ∈ R, r < T.length) → leafSum T R ≤ R.length + gs.length) :
    ∀ R : List ℕ,
      ((R ++ (gs ++ [g]).flatMap Gate.inputs).filter (fun i => decide (n ≤ i))).Nodup →
      (∀ r ∈ R, r < (T ++ [F]).length) →
      leafSum (T ++ [F]) R ≤ R.length + (gs ++ [g]).length := by
  intro R unique valid
  let p := fun i : ℕ => decide (n ≤ i)
  let prev := (gs.flatMap Gate.inputs).filter p
  let pair := ([a,b] : List ℕ).filter p
  have packed : (R.filter p ++ (prev ++ pair)).Nodup := by
    simpa only [p, prev, pair, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, inputs, List.filter_append] using unique
  by_cases hR : T.length ∈ R
  · obtain ⟨L, S, rfl⟩ := List.append_of_mem hR
    have pop : p T.length = true := by simp [p, len]
    have packSplit : (L.filter p ++ T.length :: (S.filter p ++ (prev ++ pair))).Nodup := by
      simpa only [List.filter_append, List.filter_cons, pop, ite_true, List.append_assoc, List.cons_append] using packed
    have htail := (List.nodup_append.mp packSplit).2.1
    have noLeft : T.length ∉ L := by
      intro h
      have disjoint := (List.nodup_append.mp packSplit).2.2
      exact disjoint _ (List.mem_filter.mpr ⟨h,pop⟩) _ (by simp) rfl
    have noRight : T.length ∉ S := by
      intro h
      have miss := (List.nodup_cons.mp htail).1
      exact miss (List.mem_append_left _ (List.mem_filter.mpr ⟨h,pop⟩))
    have validL : ∀ i ∈ L, i < T.length := by
      intro i hi
      have inR : i ∈ L ++ T.length :: S := List.mem_append_left _ hi
      have bound := valid i inR
      have different : i ≠ T.length := fun he => noLeft (he ▸ hi)
      simp at bound
      omega
    have validS : ∀ i ∈ S, i < T.length := by
      intro i hi
      have inR : i ∈ L ++ T.length :: S := List.mem_append_right _
        (List.mem_cons_of_mem _ hi)
      have bound := valid i inR
      have different : i ≠ T.length := fun he => noRight (he ▸ hi)
      simp at bound
      omega
    let R' := (L ++ S) ++ [a,b]
    have deleted : ((L.filter p ++ S.filter p) ++ (prev ++ pair)).Nodup := by
      rw [List.append_assoc]
      exact ((List.sublist_cons_self _ _).append_left _).nodup packSplit
    have swapped : ((L.filter p ++ S.filter p) ++ (pair ++ prev)).Nodup :=
      (List.Perm.append_left _ List.perm_append_comm).nodup_iff.mp deleted
    have earlierNodup : ((R' ++ gs.flatMap Gate.inputs).filter p).Nodup := by
      simpa only [R', prev, pair, List.filter_append, List.append_assoc] using swapped
    have earlierValid : ∀ i ∈ R', i < T.length := by
      intro i hi
      simp only [R', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with (h | h) | rfl | rfl
      · exact validL i h
      · exact validS i h
      · exact oldA
      · exact oldB
    have earlierBound := earlier R' earlierNodup earlierValid
    have comparison : leafSum (T ++ [F]) (L ++ T.length :: S) = leafSum T R' := by
      rw [leafSum_append, leafSum_old _ _ _ validL]
      have one : (T.length :: S) = [T.length] ++ S := rfl
      rw [one, leafSum_append, leafSum_old _ _ _ validS]
      simp only [R', leafSum_append]
      have hsingle : leafSum (T ++ [F]) [T.length] = F.leaves := by
        simpa [leafSum] using leafAt_last T F
      rw [hsingle, newLeaves]
      simp [leafSum]
      omega
    rw [comparison]
    simp only [R', List.length_append, List.length_cons, List.length_nil] at earlierBound ⊢
    omega
  · have validOld : ∀ i ∈ R, i < T.length := by
      intro i hi
      have bound := valid i hi
      have different : i ≠ T.length := fun he => hR (he ▸ hi)
      simp at bound
      omega
    have simpler : ((R ++ gs.flatMap Gate.inputs).filter p).Nodup := by
      have initialPart : ((R.filter p ++ prev) ++ pair).Nodup := by
        simpa only [List.append_assoc] using packed
      simpa only [prev, List.filter_append] using (List.nodup_append.mp initialPart).1
    rw [leafSum_old _ _ _ validOld]
    have bound := earlier R simpler validOld
    simp
    omega

theorem expandAll (n : ℕ) (gs : List Gate) (ok : shaped n gs) :
    ∃ T : List (DMFormula n), T.length = n + gs.length ∧
      (∀ (i : ℕ) (F : DMFormula n), T[i]? = some F → atWire i F) ∧
      (∀ x, T.map (fun F => F.eval x) = (Circuit.mk gs 0).wires (List.ofFn x)) ∧
      (∀ i : Fin n, T.map (degree i) = (Circuit.mk gs 0).lineDegrees n {i.val}) ∧
      (((gs.flatMap Gate.inputs).filter (fun j => decide (n ≤ j))).Nodup →
        ∀ (i : ℕ) (F : DMFormula n), T[i]? = some F → F.leaves ≤ gs.length+1) ∧
      ∀ R : List ℕ, ((R ++ gs.flatMap Gate.inputs).filter (fun i => decide (n ≤ i))).Nodup →
        (∀ r ∈ R, r < T.length) → leafSum T R ≤ R.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil =>
    let T := List.ofFn (fun i : Fin n => DMFormula.lit i true)
    refine ⟨T, by simp [T], ?_, ?_, ?_, ?_, ?_⟩
    · intro i F hi
      obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      have payload : T[i] = DMFormula.lit ⟨i, by simpa [T] using bound⟩ true := by simp [T]
      rw [payload]
      refine ⟨rfl, ?_⟩
      intro j eq
      cases eq
      rfl
    · intro x
      simp [T, Circuit.wires, Function.comp_def, DMFormula.eval]
    · intro i
      apply List.ext_getElem
      · simp [Circuit.lineDegrees, T]
      · intro j hj hj'
        simp only [Circuit.lineDegrees, List.foldl_nil]
        rw [List.getElem_map, List.getElem_map]
        have jT : j < T.length := by simpa using hj
        have eqn : T[j]'jT = DMFormula.lit ⟨j, by simpa [T] using jT⟩ true := by simp [T]
        rw [eqn]
        simp [degree, List.getElem_range, Fin.ext_iff]
    · intro _ i F hi
      obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hi
      have eqn : T[i] = DMFormula.lit ⟨i, by simpa [T] using bound⟩ true := by simp [T]
      simp [eqn,DMFormula.leaves]
    · intro R _ valid
      have single (r : ℕ) (hr : r ∈ R) : leafAt T r = 1 := by
        have br := valid r hr
        have eqn : T[r] = DMFormula.lit ⟨r, by simpa [T] using br⟩ true := by simp [T]
        simp [leafAt, List.getElem?_eq_getElem br, eqn, DMFormula.leaves]
      have eqn : R.map (leafAt T) = R.map (fun _ => 1) := List.map_congr_left single
      simp [leafSum, eqn]
  | append_singleton gs g ih =>
    have early : shaped n gs := by
      intro j h atj
      have bound := (List.getElem?_eq_some_iff.mp atj).choose
      apply ok j h
      rwa [List.getElem?_append_left bound]
    obtain ⟨T, len, pos, evals, degs, point, budget⟩ := ih early
    have gateAt : (gs ++ [g])[gs.length]? = some g := by simp
    obtain ⟨operator, a, b, inputs, hn, ha, hb⟩ := ok gs.length g gateAt
    have ba : a < T.length := len.symm ▸ ha
    have bb : b < T.length := len.symm ▸ hb
    let A := T[a]
    let B := T[b]
    have aAt : T[a]? = some A := List.getElem?_eq_getElem ba
    have bAt : T[b]? = some B := List.getElem?_eq_getElem bb
    let F := match g.op with
      | GateOp.and => DMFormula.and A B
      | _ => DMFormula.or A B
    have both : ¬∃ j, A = DMFormula.lit j true ∧ B = DMFormula.lit j true := by
      rintro ⟨j,e,f⟩
      exact hn (((pos a A aAt).2 j e).trans ((pos b B bAt).2 j f).symm)
    have posF : atWire T.length F := by
      rcases operator with op | op
      · refine ⟨?_, ?_⟩
        · simpa only [F, op, valid] using And.intro (pos a A aAt).1 (And.intro (pos b B bAt).1 both)
        · intro j e; simp [F, op] at e
      · refine ⟨?_, ?_⟩
        · simpa only [F, op, valid] using And.intro (pos a A aAt).1 (And.intro (pos b B bAt).1 both)
        · intro j e; simp [F, op] at e
    have leafF : F.leaves = leafAt T a + leafAt T b := by
      rcases operator with op | op <;> simp [F, op, DMFormula.leaves, leafAt, aAt, bAt]
    refine ⟨T ++ [F], by simp [len, Nat.add_assoc], ?_, ?_, ?_, ?_,
      snocBudget gs g T F a b len inputs ba bb leafF budget⟩
    · intro j H h
      by_cases before : j < T.length
      · rw [List.getElem?_append_left before] at h
        exact pos j H h
      · have inside := (List.getElem?_eq_some_iff.mp h).choose
        have equality : j = T.length := by simp at inside; omega
        subst j
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at h
        exact h ▸ posF
    · intro x
      simp only [List.map_append, List.map_cons, List.map_nil]
      have unfoldStep :
          (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
            (Circuit.mk gs 0).wires (List.ofFn x) ++
              [g.op.eval (g.inputs.map fun j => ((Circuit.mk gs 0).wires (List.ofFn x)).getD j false)] := by
        simp [Circuit.wires, List.foldl_append]
      rw [unfoldStep, ← evals x, inputs]
      simp only [List.map_cons, List.map_nil, getMap aAt, getMap bAt]
      rcases operator with op | op <;> simp [F, op, DMFormula.eval, GateOp.eval]
    · intro i
      simp only [List.map_append, List.map_cons, List.map_nil]
      have unfoldStep :
          (Circuit.mk (gs ++ [g]) 0).lineDegrees n {i.val} =
            (Circuit.mk gs 0).lineDegrees n {i.val} ++
              [g.lineDegree ((Circuit.mk gs 0).lineDegrees n {i.val})] := by
        simp [Circuit.lineDegrees, List.foldl_append]
      rw [unfoldStep, ← degs i]
      rcases operator with op | op <;>
        simp [F, op, degree, Gate.lineDegree, inputs, List.getD_eq_getElem?_getD, aAt, bAt]

    · intro single i H hi
      let pred := fun w : ℕ => decide (n ≤ w)
      have hp : (((gs.flatMap Gate.inputs).filter pred) ++ ([a,b].filter pred)).Nodup := by
        simpa only [pred,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,inputs,List.filter_append] using single
      by_cases before : i < T.length
      · rw [List.getElem?_append_left before] at hi
        have bound := point (List.nodup_append.mp hp).1 i H hi
        simp only [List.length_append,List.length_cons,List.length_nil] at *
        omega
      · have inside := (List.getElem?_eq_some_iff.mp hi).choose
        have eq : i = T.length := by simp at inside; omega
        subst i
        simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hi
        subst H
        have full : (([a,b] ++ gs.flatMap Gate.inputs).filter pred).Nodup := by
          rw [List.filter_append]
          exact List.perm_append_comm.nodup_iff.mp hp
        have bb' : ∀ r ∈ [a,b], r < T.length := by simp [ba,bb]
        have bound := budget [a,b] full bb'
        simp only [leafSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
          List.length_append,List.length_cons,List.length_nil] at bound ⊢
        rw [leafF]
        omega

theorem unfoldTree (n : ℕ) (C : Circuit) (shape : shaped n C.gates)
    (single : ((C.gates.flatMap Gate.inputs).filter (fun i => decide (n ≤ i))).Nodup)
    (accepts : C.eval (List.ofFn (fun _ : Fin n => true)) = true ∨ ∃ i : Fin n, 0 < C.lineDeg n {i.val}) :
    ∃ F : DMFormula n, valid F ∧ F.leaves ≤ C.size + 1 ∧
      (∀ x, F.eval x = C.eval (List.ofFn x)) ∧
      (∀ i : Fin n, degree i F = C.lineDeg n {i.val}) := by
  obtain ⟨T, len, pos, evals, degs, point, budget⟩ := expandAll n C.gates shape
  have bound : C.output < T.length := by
    by_contra hn
    rcases accepts with yes | ⟨i, hi⟩
    · change (C.wires (List.ofFn (fun _ : Fin n => true))).getD C.output false = true at yes
      change ((Circuit.mk C.gates 0).wires (List.ofFn (fun _ : Fin n => true))).getD C.output false = true at yes
      rw [← evals, List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hn)] at yes
      cases yes
    · change 0 < ((Circuit.mk C.gates 0).lineDegrees n {i.val}).getD C.output 0 at hi
      rw [← degs i, List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hn)] at hi
      omega
  let F := T[C.output]
  have found : T[C.output]? = some F := List.getElem?_eq_getElem bound
  refine ⟨F, (pos _ _ found).1, point single C.output F found, ?_, ?_⟩
  · intro x
    change F.eval x = ((Circuit.mk C.gates 0).wires (List.ofFn x)).getD C.output false
    rw [← evals, getMap found]
  · intro i
    change degree i F = ((Circuit.mk C.gates 0).lineDegrees n {i.val}).getD C.output 0
    rw [← degs, getMap found]


end PEqualNP.Outside.L_meta_18808.Expansion

namespace PEqualNP.Outside.L_meta_18808.NoShare
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover
theorem shape (C : Circuit) (ao : IsAO2 14 C)
    (nd : ∀ g ∈ C.gates, g.inputs.Nodup) : Expansion.shaped 14 C.gates := by
  intro j g hit
  have mem := List.mem_of_getElem? hit
  have early (i : ℕ) (hi : i ∈ g.inputs) : i < 14+j := by
    have bound := (List.getElem?_eq_some_iff.mp hit).1
    have e : gateAt C j = g := by
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, hit]
      rfl
    exact ao.2.1 j bound i (e.symm ▸ hi)
  obtain ⟨a,b,args⟩ := List.length_eq_two.mp (ao.2.2 g mem)
  have ne : a ≠ b := by simpa [args] using nd g mem
  exact ⟨ao.1 g mem, a,b,args,ne,early a (by simp [args]),early b (by simp [args])⟩


theorem filteredNodup (n : ℕ) (xs : List ℕ)
    (once : ∀ w ∈ xs, n ≤ w → xs.count w ≤ 1) :
    (xs.filter (fun w => decide (n ≤ w))).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hxs : ∀ w ∈ xs, n ≤ w → xs.count w ≤ 1 := by
      intro w hw hn
      have u := once w (List.mem_cons_of_mem a hw) hn
      by_cases eq : w = a
      · subst w
        simp [List.count_cons] at u
        omega
      · simpa [List.count_cons,eq,Ne.symm eq] using u
    have ht := ih hxs
    by_cases hn : n ≤ a
    · simp only [List.filter_cons,decide_eq_true hn,if_true,List.nodup_cons]
      refine ⟨?_,ht⟩
      intro hm
      have zero : xs.count a = 0 := by
        have u := once a (by simp) hn
        simp [List.count_cons] at u
        omega
      exact List.count_eq_zero.mp zero (List.mem_filter.mp hm).1
    · simpa [List.filter_cons,hn] using ht

noncomputable def natDegree (k : ℕ) (F : DMFormula 14) : ℕ := DMFormula.rec (motive := fun _ => ℕ)
  (fun j _ => if j.val = k then 1 else 0)
  (fun _ _ a b => a+b) (fun _ _ a b => max a b) F
theorem degNat (F : DMFormula 14) (i : Fin 14) : Expansion.degree i F = natDegree i.val F := by
  induction F with
  | lit j b => simp [Expansion.degree,natDegree,Fin.ext_iff]
  | and A B ia ib => exact congrArg₂ Nat.add ia ib
  | or A B ia ib => exact congrArg₂ Nat.max ia ib
theorem postedNoShare : let x1 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → Prop → Prop → Prop :=
        fun (x1 x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x3 x4 : Prop) =>
          x3 ∧ x4 ∧ ¬∃ (x5 : Fin (14 : ℕ)), x1 = PEqualNP.MetaComplexity.DMFormula.lit x5 Bool.true ∧ x2 = PEqualNP.MetaComplexity.DMFormula.lit x5 Bool.true;
      let x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → Prop :=
        fun (x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) =>
          PEqualNP.MetaComplexity.DMFormula.rec (fun (_ : Fin (14 : ℕ)) (x4 : Bool) => x4 = Bool.true) x1 x1 x2;
      let x3 : ℕ → PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → ℕ :=
        fun (x3 : ℕ) (x4 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) =>
          PEqualNP.MetaComplexity.DMFormula.rec
            (fun (x5 : Fin (14 : ℕ)) (_ : Bool) => if ↑x5 = x3 then (1 : ℕ) else (0 : ℕ))
            (fun (_ _ : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x7 x8 : ℕ) => x7 + x8)
            (fun (_ _ : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x7 x8 : ℕ) => Max.max x7 x8) x4;
      ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit),
        (x4.size ≤ (27 : ℕ) ∧
         PEqualNP.TopForm.IsAO2 (14 : ℕ) x4 ∧
         (∀ x7 ∈ x4.gates, x7.inputs.Nodup) ∧
         (2 : ℕ) ≤ x4.lineDeg (14 : ℕ) {(0 : ℕ)} ∧
         (2 : ℕ) ≤ x4.lineDeg (14 : ℕ) {(7 : ℕ)} ∧
         (∀ (k : ℕ), k < x4.gates.length →
           (x4.gates.flatMap fun (g : PEqualNP.CircuitLowerBounds.Gate) => g.inputs).count ((14 : ℕ) + k) ≤ (1 : ℕ))) →
        ∃ (x11 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)),
          x2 x11 ∧ x11.leaves ≤ (28 : ℕ) ∧
          (∀ (x12 : Fin (14 : ℕ) → Bool), x11.eval x12 = x4.eval (List.ofFn x12)) ∧
          (2 : ℕ) ≤ x3 (0 : ℕ) x11 ∧ (2 : ℕ) ≤ x3 (7 : ℕ) x11 := by
  intro clean valid deg C hs
  obtain ⟨sz,ao,nd,h0,h7,once⟩ := hs
  have nodup : ((C.gates.flatMap Gate.inputs).filter (fun w => decide (14 ≤ w))).Nodup := by
    apply filteredNodup
    intro w hw hn
    obtain ⟨g,hg,hwg⟩ := List.mem_flatMap.mp hw
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hg
    obtain ⟨_,a,b,e,_,ha,hb⟩ := shape C ao nd j g hj
    have bound := (List.getElem?_eq_some_iff.mp hj).1
    have inpair : w=a ∨ w=b := by simpa [e] using hwg
    have ix : w-14<C.gates.length := by rcases inpair with rfl|rfl <;> omega
    have eq : 14+(w-14)=w := by omega
    simpa only [eq] using once (w-14) ix
  have live : ∃ i : Fin 14, 0 < C.lineDeg 14 {i.val} := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) h0⟩
  obtain ⟨F,good,leaves,ev,marks⟩ := Expansion.unfoldTree 14 C (shape C ao nd) nodup (Or.inr live)
  refine ⟨F,good,by omega,ev,?_,?_⟩
  · change 2 ≤ natDegree 0 F
    have he := (degNat F (0 : Fin 14)).symm.trans (marks 0)
    exact h0.trans he.ge
  · change 2 ≤ natDegree 7 F
    have he := (degNat F (7 : Fin 14)).symm.trans (marks 7)
    exact h7.trans he.ge

end PEqualNP.Outside.L_meta_18808.NoShare
