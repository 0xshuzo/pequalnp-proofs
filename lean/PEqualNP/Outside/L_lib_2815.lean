import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2815

open CircuitLowerBounds MetaComplexity.NestedCover

def step (v : List Bool) (g : Gate) :=
  v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]

lemma prefixFold (gs : List Gate) (v : List Bool) :
    ∃ t, gs.foldl step v = v ++ t := by
  induction gs generalizing v with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨t, h⟩ := ih (step v g)
    exact ⟨_, by simpa [step, List.append_assoc] using h⟩

lemma lengthFold (gs : List Gate) (v : List Bool) :
    (gs.foldl step v).length = v.length + gs.length := by
  induction gs generalizing v with
  | nil => simp
  | cons g gs ih => simp [ih, step]; omega

def val {d} (C : Circuit) (a : Fin d → Bool) (w : ℕ) :=
  (C.wires (List.ofFn a)).getD w false

lemma inputVal {d} (C : Circuit) (a : Fin d → Bool) (u : Fin d) :
    val C a u = a u := by
  obtain ⟨t, h⟩ := prefixFold C.gates (List.ofFn a)
  change (C.gates.foldl step (List.ofFn a)).getD u false = _
  rw [h, List.getD_append _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simp)]
  simp

lemma gateVal {d} (C : Circuit) (hb : ReadsBack d C) (a : Fin d → Bool)
    (j : ℕ) (hj : j < C.size) :
    val C a (d+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (val C a)) := by
  have hj' : j < C.gates.length := hj
  let v := (C.gates.take j).foldl step (List.ofFn a)
  let g := gateAt C j
  let b := g.op.eval (g.inputs.map fun i => v.getD i false)
  have split : C.gates = C.gates.take j ++ g :: C.gates.drop (j+1) := by
    calc
      _ = C.gates.take j ++ C.gates.drop j := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hj', show g = C.gates[j] from
                    List.getD_eq_getElem _ _ hj']
  obtain ⟨t, ht⟩ := prefixFold (C.gates.drop (j+1)) (v ++ [b])
  have h : C.wires (List.ofFn a) = (v ++ [b]) ++ t := by
    change C.gates.foldl step (List.ofFn a) = _
    rw [split, List.foldl_append, List.foldl_cons]
    exact ht
  have hv : v.length = d+j := by simp [v, lengthFold, Nat.min_eq_left hj'.le]
  have hw : val C a (d+j) = b := by
    unfold val
    rw [h, List.append_assoc, ← hv, List.getD_append_right _ _ _ _ le_rfl]
    simp
  rw [hw]
  unfold b
  congr 1
  apply List.map_congr_left
  intro i hi
  have lt : i < v.length := hv ▸ hb j hj i hi
  unfold val
  rw [h, List.append_assoc, List.getD_append _ _ _ _ lt]

def lock {d} (R : Finset ℕ) (j : Fin d) : Option (Fin d) :=
  if j.val ∈ R then some j else none

def choices {d} (R : Finset ℕ) (T : Finset (Fin d)) := T.image (lock R)

lemma choices_subset {d} (R : Finset ℕ) (T : Finset (Fin d)) :
    choices R T ⊆ insert none ((T.filter (fun j => j.val ∈ R)).image some) := by
  intro k hk
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
  by_cases hm : j.val ∈ R
  · rw [lock, ite_eq_left hm]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hm⟩,rfl⟩
  · rw [lock, ite_eq_right hm]
    exact Finset.mem_insert_self _ _

lemma option_bound {α : Type} [DecidableEq α] (T : Finset α) :
    (insert none (T.image some)).card ≤ 1+T.card := by
  rw [Nat.add_comm]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)

lemma choices_bound {d} (R : Finset ℕ) (T : Finset (Fin d)) :
    (choices R T).card ≤ min T.card (1+(T.filter (fun j => j.val ∈ R)).card) := by
  apply le_min (Finset.card_image_le (s := T) (f := lock R))
  exact (Finset.card_le_card (choices_subset R T)).trans (option_bound _)

lemma lock_test {d} {R : Finset ℕ} {u a b : Fin d} (hu : u.val ∈ R)
    (h : lock R a = lock R b) : u = a ↔ u = b := by
  have aux (z : Fin d) : lock R z = some u ↔ u = z := by
    by_cases he : u = z
    · subst z; simp [lock,hu]
    · by_cases hz : z.val ∈ R <;> simp [lock,hz,he,Ne.symm he]
  rw [← aux a, h, aux b]

lemma cone {d} (C : Circuit) (side : ℕ → Bool) (hb : ReadsBack d C)
    (a b : Fin d → Bool) (w : ℕ) (hw : w < d+C.size)
    (base : ∀ u : Fin d, side u = true → a u = b u)
    (cross : ∀ j < C.size, d+j ≤ w → side (d+j) = true →
      ∀ r ∈ (gateAt C j).inputs, side r = false → val C a r = val C b r) :
    side w = true → val C a w = val C b w := by
  suffices ∀ u ≤ w, side u = true → val C a u = val C b u by exact this w le_rfl
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro huw hs
    by_cases h : u < d
    · let k : Fin d := ⟨u,h⟩
      exact (inputVal C a k).trans ((base k hs).trans (inputVal C b k).symm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hj : j < C.size := by omega
    rw [gateVal C hb a j hj, gateVal C hb b j hj]
    congr 1
    apply List.map_congr_left
    intro r hr
    have lt := hb j hj r hr
    cases e : side r with
    | false => exact cross j hj huw hs r hr e
    | true => exact ih r lt (by omega) e

end PEqualNP.Outside.L_lib_2815

open PEqualNP.Outside.L_lib_2815 PEqualNP.MetaComplexity.NestedCover

theorem PEqualNP.Outside.L_lib_2815 : (∀ (d q : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (side : ℕ → Bool)
    (data : (Fin q → Bool) → Fin d → Bool) (fixed : Fin d → Bool)
    (P Q : Finset (Fin d)) (row col : Fin q → Fin d),
  PEqualNP.MetaComplexity.NestedCover.ReadsBack d C → C.output < d+C.size →
  Disjoint P Q → (∀ j ∈ P ∪ Q, side j.val = false) →
  (∀ i, row i ∈ P ∧ col i ∈ Q) →
  (∀ (x : Fin q → Bool) (i : Fin q),
    C.eval (List.ofFn (fun j : Fin d => if side j.val then data x j else
      if j ∈ P ∪ Q then decide (j ≠ row i ∧ j ≠ col i) else fixed j)) = x i) →
  let reads := fun (w j : ℕ) =>
    (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.contains w
  let forward := (Finset.range (d+C.size)).filter (fun w => side w &&
    ((w == C.output) || (List.range C.size).any (fun j => !(side (d+j)) && reads w j)))
  let replies := fun w : ℕ => (Finset.range w).filter (fun r => !(side r) &&
    (List.range C.size).any (fun j => decide (d+j ≤ w) && side (d+j) && reads r j))
  let patterns := fun (T : Finset (Fin d)) (w : ℕ) =>
    min T.card (1+(T.filter (fun j => j.val ∈ replies w)).card)
  q ≤ ∑ w ∈ forward, patterns P w * patterns Q w *
    2^((replies w).filter (fun r => d ≤ r)).card) := by
  classical
  intro d q C side data fixed P Q row col hb hout _ _ hrc lookup reads forward replies patterns
  let input (x : Fin q → Bool) (i : Fin q) (u : Fin d) :=
    if side u.val then data x u else
      if u ∈ P ∪ Q then decide (u ≠ row i ∧ u ≠ col i) else fixed u
  let V (x : Fin q → Bool) (i : Fin q) := val C (input x i)
  let gates (w : ℕ) := (replies w).filter (fun r => d ≤ r)
  let Key (w : ℕ) := (choices (replies w) P × choices (replies w) Q) × (gates w → Bool)
  let key (x : Fin q → Bool) (i : Fin q) (w : ℕ) : Key w :=
    ((⟨lock (replies w) (row i),Finset.mem_image_of_mem _ (hrc i).1⟩,
      ⟨lock (replies w) (col i),Finset.mem_image_of_mem _ (hrc i).2⟩),
      fun r => V x i r)
  have replymem {w j r : ℕ} (hj : j < C.size) (hw : d+j ≤ w)
      (hs : side (d+j) = true) (hr : r ∈ (gateAt C j).inputs) (he : side r = false) :
      r ∈ replies w := by
    have lt := hb j hj r hr
    simp [replies,reads,he]
    exact ⟨by omega,j,hj,⟨hw,hs⟩,hr⟩
  have consistent (x : Fin q → Bool) (i l : Fin q) (w : forward)
      (eq : key x i w = key x l w) : V x i w = V x l w := by
    have fw := Finset.mem_filter.mp w.property
    apply cone C side hb _ _ _ (Finset.mem_range.mp fw.1)
    · intro u hs; simp [input,hs]
    · intro j hj hw hs r hr he
      have hm := replymem hj hw hs hr he
      by_cases lt : r < d
      · let u : Fin d := ⟨r,lt⟩
        rw [inputVal C _ u,inputVal C _ u]
        have er := congrArg (fun k : Key w => k.1.1.val) eq
        have ec := congrArg (fun k : Key w => k.1.2.val) eq
        have pr := lock_test (u := u) hm er
        have pc := lock_test (u := u) hm ec
        simp only [input,show side u.val = false from he, Bool.false_eq_true, ite_false,ne_eq,pr,pc]
      · exact congrFun (congrArg Prod.snd eq) ⟨r,Finset.mem_filter.mpr ⟨hm,by omega⟩⟩
    · exact (Bool.and_eq_true_iff.mp fw.2).1
  let Index := (w : forward) × Key w
  let enc (x : Fin q → Bool) (p : Index) : Bool :=
    decide (∃ i, key x i p.1 = p.2 ∧ V x i p.1 = true)
  have actual (x : Fin q → Bool) (i : Fin q) (w : forward) :
      enc x ⟨w,key x i w⟩ = V x i w := by
    cases h : V x i w with
    | true => exact decide_eq_true ⟨i,rfl,h⟩
    | false =>
      apply decide_eq_false
      rintro ⟨l,hl,ht⟩
      rw [consistent x l i w hl,h] at ht
      contradiction
  have inj : Function.Injective enc := by
    intro x y eq
    funext i
    have agree (u : ℕ) (hu : u < d+C.size) (need : side u = false ∨ u ∈ forward) :
        V x i u = V y i u := by
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        rcases need with hs | hf
        · by_cases lt : u < d
          · let k : Fin d := ⟨u,lt⟩
            exact (inputVal C _ k).trans ((by simp [input,k,hs] : input x i k = input y i k).trans
              (inputVal C _ k).symm)
          obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
          have hj : j < C.size := by omega
          dsimp only [V]
          rw [gateVal C hb _ j hj,gateVal C hb _ j hj]
          congr 1
          apply List.map_congr_left
          intro r hr
          have hlt := hb j hj r hr
          apply ih r hlt (by omega)
          cases h : side r with
          | false => exact Or.inl rfl
          | true =>
            right
            simp [forward,reads,h]
            exact ⟨by omega,Or.inr ⟨j,hj,hs,hr⟩⟩
        · let w : forward := ⟨u,hf⟩
          have hk : key x i w = key y i w := by
            refine Prod.ext ?_ ?_
            · rfl
            funext r
            have m := (Finset.mem_filter.mp r.property).1
            have hm := Finset.mem_filter.mp m
            have hlt : r.val < u := Finset.mem_range.mp hm.1
            have hs := (Bool.and_eq_true_iff.mp hm.2).1
            exact ih r hlt (by omega) (Or.inl (by simpa using hs))
          exact (actual x i w).symm.trans ((congrFun eq ⟨w,key x i w⟩).trans
            (hk ▸ actual y i w))
    have ho : side C.output = false ∨ C.output ∈ forward := by
      cases hs : side C.output <;> simp [forward,hs,hout]
    exact (lookup x i).symm.trans ((agree _ hout ho).trans (lookup y i))
  let instKey (w : ℕ) : Fintype (Key w) := by unfold Key; infer_instance
  let instIndex : Fintype Index := by unfold Index; infer_instance
  let instEq : DecidableEq Index := Classical.decEq _
  have hc := Fintype.card_le_of_injective enc inj
  have hq : q ≤ Fintype.card Index := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hc
  apply hq.trans
  change Fintype.card ((w : forward) × Key w) ≤ _
  rw [Fintype.card_sigma, ← Finset.sum_attach forward]
  apply Finset.sum_le_sum
  intro w _
  simp only [Key,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (choices_bound _ _) (choices_bound _ _))
