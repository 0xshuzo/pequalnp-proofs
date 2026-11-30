import Mathlib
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

namespace PEqualNP.Outside.L_meta_6192
open PEqualNP.MetaComplexity
noncomputable section

end
noncomputable section
open Classical

variable {n s : ℕ}

def vec (A : Fin s → Prop) (lab : Fin s → Fin n) (h : Fin n) : Fin s → ℚ :=
  fun i => if A i ∧ lab i = h then 1 else 0

def fn (B : Fin s → Prop) (lab : Fin s → Fin n) (h : Fin n) : (Fin s → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i, (if B i ∧ lab i = h then (1 : ℚ) else 0) • LinearMap.proj i

theorem fn_vec (A B : Fin s → Prop) (lab : Fin s → Fin n) (h h' : Fin n) (i0 : Fin s)
    (h0 : A i0 ∧ B i0) (hu : ∀ i, A i → B i → i = i0) :
    fn B lab h' (vec A lab h) = if lab i0 = h ∧ lab i0 = h' then 1 else 0 := by
  have e : fn B lab h' (vec A lab h) =
      ∑ i, (if B i ∧ lab i = h' then (1 : ℚ) else 0) * vec A lab h i := by
    simp only [fn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [e, Finset.sum_eq_single i0]
  · simp only [vec, h0.1, h0.2, true_and]
    by_cases h1 : lab i0 = h <;> by_cases h2 : lab i0 = h' <;> simp [h1, h2]
  · intro i _ hi
    by_cases hA : A i
    · have hB : ¬ B i := fun hB => hi (hu i hA hB)
      simp [hB]
    · simp [vec, hA]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem core {E : Type} [Fintype E] (hd tl : E → Fin n) (hne : ∀ e, hd e ≠ tl e)
    (A : E → Fin s → Prop) (V : Fin n → Fin s → Prop) (B : E → Fin s → Prop)
    (lab : Fin s → Fin n)
    (hV : ∀ e w, (w = hd e ∨ w = tl e) → ∃ i0, (A e i0 ∧ V w i0) ∧
      (∀ i, A e i → V w i → i = i0) ∧ lab i0 = w)
    (hS : ∀ e, ∃ i0, (A e i0 ∧ B e i0) ∧ (∀ i, A e i → B e i → i = i0) ∧ lab i0 = hd e)
    (hB : ∀ e e' u, e ≠ e' → (u = hd e ∨ u = tl e) → (u = tl e') → ∃ i0, (A e i0 ∧ B e' i0) ∧
      (∀ i, A e i → B e' i → i = i0) ∧ lab i0 = u) :
    Fintype.card E + (Finset.univ.image hd).card ≤ s := by
  have hf : ∀ u : (Finset.univ.image hd : Finset (Fin n)), ∃ e, hd e = u.1 := fun u => by
    obtain ⟨e, _, he⟩ := Finset.mem_image.1 u.2
    exact ⟨e, he⟩
  choose f hf using hf
  let w : E ⊕ (Finset.univ.image hd : Finset (Fin n)) → (Fin s → ℚ) :=
    Sum.elim (fun e => vec (A e) lab (tl e)) (fun u => vec (A (f u)) lab u.1)
  have pV : ∀ e h w', (h = hd e ∨ h = tl e) →
      fn (V w') lab w' (vec (A e) lab h) = if h = w' then 1 else 0 := by
    intro e h w' hh
    by_cases hw : h = w'
    · subst hw
      obtain ⟨i0, h1, h2, h3⟩ := hV e h hh
      rw [fn_vec _ _ _ _ _ i0 h1 h2]
      simp [h3]
    · rw [if_neg hw]
      simp only [fn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, vec,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : lab i = h
      · have : ¬ lab i = w' := fun h2 => hw (h1.symm.trans h2)
        simp [this]
      · simp [h1]
  have pB : ∀ e h e0, (h = hd e ∨ h = tl e) → fn (B e0) lab (tl e0) (vec (A e) lab h) =
      if h = tl e0 ∧ e ≠ e0 then 1 else 0 := by
    intro e h e0 hh
    by_cases hw : h = tl e0
    · by_cases he : e = e0
      · subst he
        obtain ⟨i0, h1, h2, h3⟩ := hS e
        rw [fn_vec _ _ _ _ _ i0 h1 h2, h3]
        simp [hne e]
      · obtain ⟨i0, h1, h2, h3⟩ := hB e e0 h he hh hw
        rw [fn_vec _ _ _ _ _ i0 h1 h2, h3]
        simp [hw, he]
    · rw [if_neg (fun h => hw h.1)]
      simp only [fn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, vec,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : lab i = h
      · have : ¬ lab i = tl e0 := fun h2 => hw (h1.symm.trans h2)
        simp [this]
      · simp [h1]
  have hli : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hE : ∀ e0, g (Sum.inl e0) = 0 := by
      intro e0
      have h := congrArg (fun v => fn (V (tl e0)) lab (tl e0) v - fn (B e0) lab (tl e0) v) hg
      simp only [map_add, map_sum, map_smul, map_zero, sub_zero, w, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul] at h
      have r1 : ∀ e, fn (V (tl e0)) lab (tl e0) (vec (A e) lab (tl e)) =
          if tl e = tl e0 then 1 else 0 := fun e => pV e _ _ (Or.inr rfl)
      have r2 : ∀ e, fn (B e0) lab (tl e0) (vec (A e) lab (tl e)) =
          if tl e = tl e0 ∧ e ≠ e0 then 1 else 0 := fun e => pB e _ _ (Or.inr rfl)
      have r3 : ∀ u, fn (V (tl e0)) lab (tl e0) (vec (A (f u)) lab u.1) =
          if u.1 = tl e0 then 1 else 0 := fun u => pV (f u) _ _ (Or.inl (hf u).symm)
      have r4 : ∀ u, fn (B e0) lab (tl e0) (vec (A (f u)) lab u.1) =
          if u.1 = tl e0 then 1 else 0 := fun u => by
        rw [pB (f u) _ _ (Or.inl (hf u).symm)]
        by_cases hu : u.1 = tl e0
        · have : f u ≠ e0 := fun h => hne e0 (by rw [← hu, ← hf u, h])
          simp [hu, this]
        · simp [hu]
      simp only [r1, r2, r3, r4] at h
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single e0] at h
      · simpa using h
      · intro e _ he
        simp [he]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro i
    rcases i with e | u0
    · exact hE e
    · have h := congrArg (fun v => fn (V u0.1) lab u0.1 v) hg
      simp only [map_add, map_sum, map_smul, map_zero, w, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul, hE, zero_mul, Finset.sum_const_zero, zero_add] at h
      have r3 : ∀ u, fn (V u0.1) lab u0.1 (vec (A (f u)) lab u.1) =
          if u.1 = u0.1 then 1 else 0 := fun u => pV (f u) _ _ (Or.inl (hf u).symm)
      simp only [r3] at h
      rw [Finset.sum_eq_single u0] at h
      · simpa using h
      · intro u _ hu
        have hn : ¬ u.1 = u0.1 := fun h => hu (Subtype.ext h)
        rw [if_neg hn, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Module.finrank_fin_fun] at hc
  exact hc

end

end PEqualNP.Outside.L_meta_6192

open PEqualNP.Outside.L_meta_6192 in
theorem PEqualNP.Outside.L_meta_6192.lower : ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 x5 : Fin x2 → Fin x1 → Fin x1 → Prop) (x6 : Fin x2 → Fin x1), (∀ (x7 x8 x9 x10 : Fin x1), x3.Adj x7 x8 → x9 = x10 ∨ x3.Adj x9 x10 → (∃! x13 : Fin x2, x4 x13 x7 x8 ∧ x5 x13 x9 x10) ∧ ∀ (x13 : Fin x2), x4 x13 x7 x8 → x5 x13 x9 x10 → (x6 x13 = x7 ∨ x6 x13 = x8) ∧ ¬((x3.Adj x9 (x6 x13) ∨ x3.Adj x10 (x6 x13)) ∧ x6 x13 ≠ x9 ∧ x6 x13 ≠ x10)) → ∃ (x8 : Finset (Fin x1)), (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∈ x8 ∨ x10 ∈ x8) ∧ x3.edgeSet.ncard + x8.card ≤ x2 := by
  classical
  intro n s G A B lab H
  have hout : ∀ e : G.edgeSet, ∃ a b, e.1 = s(a, b) ∧ G.Adj a b := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl, he⟩
  choose a b hab hadj using hout
  have hI : ∀ (e : G.edgeSet) (x y : Fin n), x = y ∨ G.Adj x y → ∃ i0,
      (A i0 (a e) (b e) ∧ B i0 x y) ∧ (∀ i, A i (a e) (b e) → B i x y → i = i0) ∧
      (lab i0 = a e ∨ lab i0 = b e) ∧
      ¬((G.Adj x (lab i0) ∨ G.Adj y (lab i0)) ∧ lab i0 ≠ x ∧ lab i0 ≠ y) := by
    intro e x y hxy
    obtain ⟨⟨i0, h1, h2⟩, h3⟩ := H (a e) (b e) x y (hadj e) hxy
    obtain ⟨h4, h5⟩ := h3 i0 h1.1 h1.2
    exact ⟨i0, h1, fun i hA hB => h2 i ⟨hA, hB⟩, h4, h5⟩
  have hhd : ∀ e : G.edgeSet, ∃ h t : Fin n, e.1 = s(h, t) ∧ G.Adj h t ∧
      ∃ i0, (A i0 (a e) (b e) ∧ B i0 (a e) (b e)) ∧
      (∀ i, A i (a e) (b e) → B i (a e) (b e) → i = i0) ∧ lab i0 = h := by
    intro e
    obtain ⟨i0, h1, h2, h3, _⟩ := hI e (a e) (b e) (Or.inr (hadj e))
    rcases h3 with h3 | h3
    · exact ⟨a e, b e, hab e, hadj e, i0, h1, h2, h3⟩
    · exact ⟨b e, a e, (hab e).trans Sym2.eq_swap, (hadj e).symm, i0, h1, h2, h3⟩
  choose hd tl hdt hadj2 hdi using hhd
  have hmem : ∀ (e : G.edgeSet) (u : Fin n), (u = hd e ∨ u = tl e) ↔ u ∈ e.1 := fun e u => by
    rw [hdt e, Sym2.mem_iff]
  have hmem2 : ∀ (e : G.edgeSet) (u : Fin n), (u = a e ∨ u = b e) ↔ u ∈ e.1 := fun e u => by
    rw [hab e, Sym2.mem_iff]
  have hadjm : ∀ (e : G.edgeSet) (u v : Fin n), u ∈ e.1 → v ∈ e.1 → u ≠ v →
      G.Adj u v ∧ e.1 = s(u, v) := by
    intro e u v hu hv huv
    have := (Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩
    exact ⟨(SimpleGraph.mem_edgeSet G).1 (this ▸ e.2), this⟩
  have hfin := core (s := s) hd tl (fun e => (hadj2 e).ne) (fun e i => A i (a e) (b e))
    (fun w i => B i w w) (fun e i => B i (a e) (b e)) lab ?_ ?_ ?_
  · refine ⟨Finset.univ.image hd, fun u v huv => ?_, ?_⟩
    · let e : G.edgeSet := ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩
      have h1 : hd e ∈ Finset.univ.image hd := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : hd e ∈ s(u, v) := (hmem e (hd e)).1 (Or.inl rfl)
      rcases Sym2.mem_iff.1 h2 with h | h
      · left; rw [← h]; exact h1
      · right; rw [← h]; exact h1
    · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact hfin
  · intro e w hw
    obtain ⟨i0, h1, h2, h3, h4⟩ := hI e w w (Or.inl rfl)
    refine ⟨i0, h1, h2, ?_⟩
    by_contra hne
    exact h4 ⟨Or.inl (hadjm e w (lab i0) ((hmem e w).1 hw) ((hmem2 e _).1 h3) (Ne.symm hne)).1,
      hne, hne⟩
  · intro e
    exact hdi e
  · intro e e' u hee hu hu'
    obtain ⟨i0, h1, h2, h3, h4⟩ := hI e (a e') (b e') (Or.inr (hadj e'))
    refine ⟨i0, h1, h2, ?_⟩
    by_contra hne
    have hue : u ∈ e.1 := (hmem e u).1 hu
    have hue' : u ∈ e'.1 := (hmem e' u).1 (Or.inr hu')
    have hl := (hmem2 e _).1 h3
    obtain ⟨k1, k2⟩ := hadjm e u (lab i0) hue hl (Ne.symm hne)
    have hn : lab i0 ∉ e'.1 := fun hm => by
      obtain ⟨_, k3⟩ := hadjm e' u (lab i0) hue' hm (Ne.symm hne)
      exact hee (Subtype.ext (k2.trans k3.symm))
    refine h4 ⟨?_, fun h => hn ((hmem2 e' _).1 (Or.inl h)), fun h => hn ((hmem2 e' _).1 (Or.inr h))⟩
    rcases (hmem2 e' u).2 hue' with h | h
    · left; rw [← h]; exact k1
    · right; rw [← h]; exact k1

namespace PEqualNP.Outside.L_meta_6192
open PEqualNP.MetaComplexity
noncomputable section

theorem geometry {n : Nat} (H : SimpleGraph (Fin n))
    (girth : ∀ u (w : H.Walk u u), w.IsCycle → 5 ≤ w.length)
    (D : Finset (Fin n))
    (apart : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∀ w : H.Walk u v, 3 < w.length) :
    let bad (v w i : Fin n) := (H.Adj v i ∨ H.Adj w i) ∧ i ≠ v ∧ i ≠ w
    (∀ a b v w, H.Adj a b → v = w ∨ H.Adj v w → ¬(bad v w a ∧ bad v w b)) ∧
    (∀ v w, v = w ∨ H.Adj v w → ∀ u∈D, ∀ t∈D, bad v w u → bad v w t → u=t) := by
  dsimp only
  have legal {a b v w : Fin n} (ab : H.Adj a b) (vw : v = w ∨ H.Adj v w) :
      ¬ ((H.Adj v a ∨ H.Adj w a) ∧ a ≠ v ∧ a ≠ w) ∨
      ¬ ((H.Adj v b ∨ H.Adj w b) ∧ b ≠ v ∧ b ≠ w) := by
    have triangle {p z u : Fin n} (pz : H.Adj p z) (pu : H.Adj p u) (zu : H.Adj z u) : False := by
      let t : H.Walk p p := .cons pz (.cons zu (.cons pu.symm .nil))
      have cycle : t.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        constructor
        · rw [SimpleGraph.Walk.isPath_def]
          simp [t, zu.ne, pz.ne.symm, pu.ne.symm]
        · simp [t]
      have h := girth p t cycle
      simp [t] at h
    have square {p z i j : Fin n} (pz : p ≠ z) (ij : i ≠ j)
        (pi : H.Adj p i) (zi : H.Adj z i) (pj : H.Adj p j) (zj : H.Adj z j) : False := by
      let t : H.Walk p p := .cons pi (.cons zi.symm (.cons zj (.cons pj.symm .nil)))
      have cycle : t.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        constructor
        · rw [SimpleGraph.Walk.isPath_def]
          simp [t, pz.symm, ij, zi.ne.symm, pi.ne.symm, zj.ne, pj.ne.symm]
        · simp [t]
      have h := girth p t cycle
      simp [t] at h
    by_cases badA : (H.Adj v a ∨ H.Adj w a) ∧ a ≠ v ∧ a ≠ w
    · right
      obtain ⟨ha,av,aw⟩ := badA
      rintro ⟨hb,bv,bw⟩
      rcases vw with rfl | vw
      · exact triangle ((ha.elim id id)) ((hb.elim id id)) ab
      · rcases ha with va | wa <;> rcases hb with vb | wb
        · exact triangle va vb ab
        · exact square bv.symm aw va ab.symm vw wb.symm
        · exact square bw.symm av wa ab.symm vw.symm vb.symm
        · exact triangle wa wb ab
    · exact Or.inl badA

  refine ⟨?_,?_⟩
  · intro a b v w ab vw h
    exact (legal ab vw).elim (fun q => q h.1) (fun q => q h.2)
  · rintro v w vw u hu t ht ⟨ua, _⟩ ⟨ta, _⟩
    by_contra ne
    have bad (p : H.Walk u t) (l : p.length ≤ 3) : False := (Nat.not_lt_of_ge l) (apart u hu t ht ne p)
    rcases vw with rfl | vw
    · have vu := ua.elim id id
      have vt := ta.elim id id
      exact bad (.cons vu.symm (.cons vt .nil)) (by simp)
    · rcases ua with vu|wu <;> rcases ta with vt|wt
      · exact bad (.cons vu.symm (.cons vt .nil)) (by simp)
      · exact bad (.cons vu.symm (.cons vw (.cons wt .nil))) (by simp)
      · exact bad (.cons wu.symm (.cons vw.symm (.cons vt .nil))) (by simp)
      · exact bad (.cons wu.symm (.cons wt .nil)) (by simp)

end
end PEqualNP.Outside.L_meta_6192
namespace PEqualNP.Outside.L_meta_6192
open PEqualNP.MetaComplexity
noncomputable section

private theorem cover531_splitUnique {m n : ℕ} {P : Fin (m + n) → Prop}
    (h : ((∃! i : Fin m, P (Fin.castAdd n i)) ∧ (∀ j : Fin n, ¬ P (Fin.natAdd m j))) ∨
      ((∀ i : Fin m, ¬ P (Fin.castAdd n i)) ∧ (∃! j : Fin n, P (Fin.natAdd m j)))) :
    ∃! i, P i := by
  rcases h with ⟨⟨i, hi, hunique⟩, hnone⟩ | ⟨hnone, ⟨j, hj, hunique⟩⟩
  · refine ⟨Fin.castAdd n i, hi, ?_⟩
    intro k
    refine Fin.addCases (motive := fun k => P k → k = Fin.castAdd n i) ?_ ?_ k
    · intro k hk
      exact congrArg (Fin.castAdd n) (hunique k hk)
    · intro k hk
      exact (hnone k hk).elim
  · refine ⟨Fin.natAdd m j, hj, ?_⟩
    intro k
    refine Fin.addCases (motive := fun k => P k → k = Fin.natAdd m j) ?_ ?_ k
    · intro k hk
      exact (hnone k hk).elim
    · intro k hk
      exact congrArg (Fin.natAdd m) (hunique k hk)

private theorem cover531_formulaRectanglesStrong {n : ℕ}
    (φ : PEqualNP.MetaComplexity.DMFormula n)
    (mono : PEqualNP.MetaComplexity.DMFormula.rec
      (motive := fun _ : PEqualNP.MetaComplexity.DMFormula n => Prop)
      (fun (_ : Fin n) (c : Bool) => c = true) (fun _ _ p q => p ∧ q) (fun _ _ p q => p ∧ q) φ) :
    ∃ (X Y : Fin φ.leaves → (Fin n → Bool) → Prop) (label : Fin φ.leaves → Fin n),
      (∀ x y, φ.eval x = true → φ.eval y = false → ∃! i, X i x ∧ Y i y) ∧
        (∀ i x, X i x → φ.eval x = true ∧ x (label i) = true) ∧
        (∀ i y, Y i y → φ.eval y = false ∧ y (label i) = false) := by
  induction φ with
  | lit v c =>
      change c = true at mono
      subst c
      refine ⟨fun _ x => x v = true, fun _ y => y v = false, fun _ => v, ?_, ?_, ?_⟩
      · intro x y hx hy
        change ∃! _i : Fin 1, x v = true ∧ y v = false
        exact ⟨0, ⟨by simpa [PEqualNP.MetaComplexity.DMFormula.eval] using hx,
          by simpa [PEqualNP.MetaComplexity.DMFormula.eval] using hy⟩,
          fun i _ => Subsingleton.elim i 0⟩
      · intro i x hx
        exact ⟨by simpa [PEqualNP.MetaComplexity.DMFormula.eval] using hx, hx⟩
      · intro i y hy
        exact ⟨by simpa [PEqualNP.MetaComplexity.DMFormula.eval] using hy, hy⟩
  | and a b ihA ihB =>
      obtain ⟨XA, YA, LA, totalA, xA, yA⟩ := ihA mono.1
      obtain ⟨XB, YB, LB, totalB, xB, yB⟩ := ihB mono.2
      let X : Fin (a.leaves + b.leaves) → (Fin n → Bool) → Prop :=
        Fin.addCases (fun i x => XA i x ∧ b.eval x = true) (fun i x => XB i x ∧ a.eval x = true)
      let Y : Fin (a.leaves + b.leaves) → (Fin n → Bool) → Prop :=
        Fin.addCases YA (fun i y => YB i y ∧ a.eval y = true)
      let label : Fin (a.leaves + b.leaves) → Fin n := Fin.addCases LA LB
      refine ⟨X, Y, label, ?_, ?_, ?_⟩
      · intro x y hx hy
        have hx' : a.eval x = true ∧ b.eval x = true := by
          simpa only [PEqualNP.MetaComplexity.DMFormula.eval, Bool.and_eq_true_iff] using hx
        apply cover531_splitUnique
        cases ha : a.eval y with
        | false =>
            left
            constructor
            · simpa [X, Y, hx'.2] using totalA x y hx'.1 ha
            · intro i
              simp [X, Y, ha, Fin.addCases_right]
        | true =>
            right
            have hb : b.eval y = false := by
              simpa [PEqualNP.MetaComplexity.DMFormula.eval, ha] using hy
            constructor
            · intro i hi
              have hLeft : YA i y := by simpa [Y] using hi.2
              have hFalse := (yA i y hLeft).1
              simp [ha] at hFalse
            · simpa [X, Y, hx'.1, ha, Fin.addCases_right] using totalB x y hx'.2 hb
      · intro i
        induction i using Fin.addCases with
        | left i =>
            intro x hx
            have h : XA i x ∧ b.eval x = true := by simpa [X] using hx
            obtain ⟨ha, hv⟩ := xA i x h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, ha, h.2],
              by simpa [label] using hv⟩
        | right i =>
            intro x hx
            have h : XB i x ∧ a.eval x = true := by simpa [X, Fin.addCases_right] using hx
            obtain ⟨hb, hv⟩ := xB i x h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, hb, h.2],
              by simpa [label, Fin.addCases_right] using hv⟩
      · intro i
        induction i using Fin.addCases with
        | left i =>
            intro y hy
            have h : YA i y := by simpa [Y] using hy
            obtain ⟨ha, hv⟩ := yA i y h
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, ha],
              by simpa [label] using hv⟩
        | right i =>
            intro y hy
            have h : YB i y ∧ a.eval y = true := by simpa [Y, Fin.addCases_right] using hy
            obtain ⟨hb, hv⟩ := yB i y h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, hb],
              by simpa [label, Fin.addCases_right] using hv⟩
  | or a b ihA ihB =>
      obtain ⟨XA, YA, LA, totalA, xA, yA⟩ := ihA mono.1
      obtain ⟨XB, YB, LB, totalB, xB, yB⟩ := ihB mono.2
      let X : Fin (a.leaves + b.leaves) → (Fin n → Bool) → Prop :=
        Fin.addCases XA (fun i x => XB i x ∧ a.eval x = false)
      let Y : Fin (a.leaves + b.leaves) → (Fin n → Bool) → Prop :=
        Fin.addCases (fun i y => YA i y ∧ b.eval y = false) (fun i y => YB i y ∧ a.eval y = false)
      let label : Fin (a.leaves + b.leaves) → Fin n := Fin.addCases LA LB
      refine ⟨X, Y, label, ?_, ?_, ?_⟩
      · intro x y hx hy
        have hy' : a.eval y = false ∧ b.eval y = false := by
          simpa only [PEqualNP.MetaComplexity.DMFormula.eval, Bool.or_eq_false_iff] using hy
        apply cover531_splitUnique
        cases ha : a.eval x with
        | false =>
            right
            have hb : b.eval x = true := by
              simpa [PEqualNP.MetaComplexity.DMFormula.eval, ha] using hx
            constructor
            · intro i hi
              have hLeft : XA i x := by simpa [X] using hi.1
              have hTrue := (xA i x hLeft).1
              simp [ha] at hTrue
            · simpa [X, Y, hy'.1, ha, Fin.addCases_right] using totalB x y hb hy'.2
        | true =>
            left
            constructor
            · simpa [X, Y, hy'.2] using totalA x y ha hy'.1
            · intro i
              simp [X, Y, ha, Fin.addCases_right]
      · intro i
        induction i using Fin.addCases with
        | left i =>
            intro x hx
            have h : XA i x := by simpa [X] using hx
            obtain ⟨ha, hv⟩ := xA i x h
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, ha],
              by simpa [label] using hv⟩
        | right i =>
            intro x hx
            have h : XB i x ∧ a.eval x = false := by simpa [X, Fin.addCases_right] using hx
            obtain ⟨hb, hv⟩ := xB i x h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, hb],
              by simpa [label, Fin.addCases_right] using hv⟩
      · intro i
        induction i using Fin.addCases with
        | left i =>
            intro y hy
            have h : YA i y ∧ b.eval y = false := by simpa [Y] using hy
            obtain ⟨ha, hv⟩ := yA i y h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, ha, h.2],
              by simpa [label] using hv⟩
        | right i =>
            intro y hy
            have h : YB i y ∧ a.eval y = false := by simpa [Y, Fin.addCases_right] using hy
            obtain ⟨hb, hv⟩ := yB i y h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, hb, h.2],
              by simpa [label, Fin.addCases_right] using hv⟩


theorem formulaFloor {n:Nat} (G:SimpleGraph (Fin n))
    (girth:∀a (w:G.Walk a a),w.IsCycle→5≤w.length)
    (φ:DMFormula n)
    (mono : DMFormula.rec (motive:=fun _:DMFormula n=>Prop) (fun _ b=>b=true)
      (fun _ _ p q=>p∧q) (fun _ _ p q=>p∧q) φ)
    (hit : ∀ x,φ.eval x=true ↔ ∃ a b,G.Adj a b ∧ x a=true ∧ x b=true) :
    ∃ T:Finset (Fin n), (∀ a b,G.Adj a b→a∈T∨b∈T) ∧ G.edgeSet.ncard+T.card≤φ.leaves := by
  classical
  let good (a b i:Fin n) := decide (i=a ∨ i=b)
  let bad (v w i:Fin n) := decide ((G.Adj v i ∨ G.Adj w i) ∧ i≠v ∧ i≠w)
  have well := (geometry G girth ∅ (by simp)).1
  obtain ⟨X,Y,L,unique,rows,cols⟩ := cover531_formulaRectanglesStrong φ mono
  apply lower n φ.leaves G (fun i a b=>X i (good a b)) (fun i v w=>Y i (bad v w)) L
  intro a b v w ab vw
  have t : φ.eval (good a b)=true := (hit _).mpr ⟨a,b,ab,decide_eq_true (Or.inl rfl),decide_eq_true (Or.inr rfl)⟩
  have f : φ.eval (bad v w)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨q,r,qr,hq,hr⟩:=(hit _).mp h
    exact well q r v w qr vw ⟨of_decide_eq_true hq,of_decide_eq_true hr⟩
  refine ⟨unique _ _ t f,?_⟩
  intro i hx hy
  exact ⟨of_decide_eq_true ((rows _ _ hx).2),of_decide_eq_false ((cols _ _ hy).2)⟩
end
end PEqualNP.Outside.L_meta_6192

namespace Tariff6192
open scoped BigOperators
private lemma degree_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]

private lemma edge_cover_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hcover : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    G.edgeFinset.card ≤ ∑ v ∈ S, G.degree v := by
  classical
  calc
    G.edgeFinset.card ≤ (S.biUnion (fun v => G.incidenceFinset v)).card := by
      apply Finset.card_le_card
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        apply Finset.mem_biUnion.mpr
        rcases hcover u v hadj with hu | hv
        · exact ⟨u, hu, SimpleGraph.mem_incidenceFinset.mpr
            (G.mk'_mem_incidenceSet_left_iff.mpr hadj)⟩
        · exact ⟨v, hv, SimpleGraph.mem_incidenceFinset.mpr
            (G.mk'_mem_incidenceSet_right_iff.mpr hadj)⟩
    _ ≤ ∑ v ∈ S, G.degree v := by
      simpa only [SimpleGraph.card_incidenceFinset_eq_degree] using
        (Finset.card_biUnion_le (s := S) (t := fun v => G.incidenceFinset v))

variable {n:Nat} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (z:Fin n) (D:Finset (Fin n))
def degreeRule := ∀ i,G.degree i=if i=z then 0 else if i∈D then 2 else 3
theorem edges (d3:D.card=3) (zd:z∉D) (deg:degreeRule G z D) :
   2*G.edgeSet.ncard+6=3*n := by
  classical
  have per (i:Fin n) : G.degree i+(if i∈D then 1 else 0)+(if i=z then 3 else 0)=3 := by
    by_cases h:i=z
    · subst i; simp [deg z,zd]
    · by_cases mem:i∈D <;> simp [deg i,h,mem]
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>per i)
  have count : (∑i:Fin n,if i∈D then 1 else 0)=3 := by
    rw [←Finset.sum_filter]
    simpa using d3
  simp only [Finset.sum_add_distrib,count,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have twice := G.sum_degrees_eq_twice_card_edges
  have co : G.edgeSet.ncard=G.edgeFinset.card := by rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
  omega

theorem coverFloor (d3:D.card=3) (zd:z∉D) (deg:degreeRule G z D)
    (S:Finset (Fin n)) (cover:∀a b,G.Adj a b→a∈S∨b∈S) :
    2*n ≤ G.edgeSet.ncard+S.card+4 := by
  have bound := edge_cover_bound G S cover
  have dmax (i) : G.degree i≤3 := by rw [deg i]; split_ifs <;> decide
  have cap := Finset.sum_le_sum (s:=S) (fun i _=>dmax i)
  simp only [Finset.sum_const,smul_eq_mul] at cap
  have sum := edges G z D d3 zd deg
  have co : G.edgeSet.ncard=G.edgeFinset.card := by rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
  omega
end Tariff6192
namespace PEqualNP.Outside.L_meta_6192
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_18808.Expansion
lemma positive {n} (φ:DMFormula n) (h:valid φ) : DMFormula.rec (motive:=fun _:DMFormula n=>Prop)
      (fun _ b=>b=true) (fun _ _ p q=>p∧q) (fun _ _ p q=>p∧q) φ := by
  induction φ with
  | lit _ _ => exact h
  | and a b ia ib => exact ⟨ia h.1,ib h.2.1⟩
  | or a b ia ib => exact ⟨ia h.1,ib h.2.1⟩
theorem physicalTree {n} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z:Fin n) (D:Finset (Fin n)) (d3:D.card=3) (zd:z∉D)
    (dg:Tariff6192.degreeRule G z D) (edge:∃a b,G.Adj a b)
    (girth:∀a (w:G.Walk a a),w.IsCycle→7≤w.length)
    (C:Circuit) (shape:shaped n C.gates)
    (single : ((C.gates.flatMap Gate.inputs).filter (fun i => decide (n ≤ i))).Nodup)
    (sem:∀x,C.eval (List.ofFn x)=true ↔ ∃ a b,G.Adj a b ∧ x a=true ∧ x b=true) :
    2*n ≤ C.size+5 := by
  obtain ⟨e,f,ef⟩:=edge
  obtain ⟨φ,p,cheap,eval,_⟩:=unfoldTree n C shape single (Or.inl ((sem _).mpr ⟨e,f,ef,rfl,rfl⟩))
  obtain ⟨S,cv,price⟩:=formulaFloor G (fun a w h=>Nat.le_trans (by decide) (girth a w h)) φ (positive φ p)
    (fun x=>by rw [eval x];exact sem x)
  have low := Tariff6192.coverFloor G z D d3 zd dg S cv
  omega
end PEqualNP.Outside.L_meta_6192
