import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_12116_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def ListLe (u v : List Bool) : Prop :=
  u.length = v.length ∧ ∀ i, u.getD i false ≤ v.getD i false

lemma getD_append_le (u v : List Bool) (a b : Bool) (huv : ListLe u v) (hab : a ≤ b) :
    ListLe (u ++ [a]) (v ++ [b]) := by
  refine ⟨by simp [huv.1], ?_⟩
  intro i
  by_cases hi : i < u.length
  · have hi' : i < v.length := by rw [← huv.1]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
    simpa [List.getD_eq_getElem?_getD] using huv.2 i
  · have hi' : v.length ≤ i := by rw [← huv.1]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : u.length ≤ i),
        List.getD_eq_getElem?_getD, List.getElem?_append_right hi', huv.1]
    cases hsub : i - v.length with
    | zero => simpa using hab
    | succ k => simp

lemma eval_mono_and_or (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l1 l2 : List Bool) (hlen : l1.length = l2.length)
    (hle : ∀ i < l1.length, l1[i]! ≤ l2[i]!) :
    op.eval l1 ≤ op.eval l2 := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, Bool.le_iff_imp, List.all_eq_true, id_eq]
    intro h1
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi1 : i < l1.length := by omega
    have hli : l1[i] = true := h1 l1[i] (List.getElem_mem hi1)
    have hle_i := hle i hi1
    simp only [getElem!_pos l1 i hi1, getElem!_pos l2 i hi, hli] at hle_i
    exact Bool.le_iff_imp.mp hle_i rfl
  · simp only [GateOp.eval, Bool.le_iff_imp, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
    have hi2 : i < l2.length := by omega
    have hle_i := hle i hi
    simp only [getElem!_pos l1 i hi, getElem!_pos l2 i hi2, hbi] at hle_i
    exact ⟨l2[i], List.getElem_mem hi2, Bool.le_iff_imp.mp hle_i rfl⟩

lemma step_mono_and_or (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (u v : List Bool) (huv : ListLe u v) :
    ListLe (step u g) (step v g) := by
  apply getD_append_le u v _ _ huv
  apply eval_mono_and_or g.op hg
  · simp
  · intro i hi
    simp only [List.length_map] at hi
    rw [getElem!_pos _ i (by simp [hi]), getElem!_pos _ i (by simp [hi]),
        List.getElem_map, List.getElem_map]
    exact huv.2 g.inputs[i]

lemma foldl_mono_no_not (gs : List Gate) (hno : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (u v : List Bool) (huv : ListLe u v) :
    ListLe (gs.foldl step u) (gs.foldl step v) := by
  induction gs generalizing u v with
  | nil => exact huv
  | cons g rest ih =>
    simp only [List.foldl_cons]
    exact ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) _ _
      (step_mono_and_or g (hno g List.mem_cons_self) u v huv)

lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) (u v : List Bool) (huv : ListLe u v) :
    g.op.eval (g.inputs.map fun i => v.getD i false) ≤
      g.op.eval (g.inputs.map fun i => u.getD i false) := by
  rw [hg]
  cases h : g.inputs with
  | nil => simp [GateOp.eval]
  | cons a rest =>
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    have hle := huv.2 a
    cases hu : u.getD a false <;> cases hv : v.getD a false <;> simp_all

def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

lemma notCount_eq_filter_isNot (C : Circuit) :
    notCount C = (C.gates.filter isNot).length := by
  unfold notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases h : g.op <;> simp [isNot, h]

lemma no_two_drops (gs : List Gate)
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hnot : (gs.filter isNot).length ≤ 1)
    (w0 w1 w2 w3 : List Bool) (h01 : ListLe w0 w1) (h12 : ListLe w1 w2) (h23 : ListLe w2 w3)
    (out : ℕ) :
    ¬ ((gs.foldl step w0).getD out false = true ∧
       (gs.foldl step w1).getD out false = false ∧
       (gs.foldl step w2).getD out false = true ∧
       (gs.foldl step w3).getD out false = false) := by
  induction gs generalizing w0 w1 w2 w3 with
  | nil =>
    rintro ⟨h0, h1, _, _⟩
    simp only [List.foldl_nil] at h0 h1
    have := h01.2 out
    rw [h0, h1] at this
    exact Bool.noConfusion (this rfl)
  | cons g rest ih =>
    have hops_r : ∀ g' ∈ rest, g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not :=
      fun g' hg' => hops g' (List.mem_cons_of_mem _ hg')
    simp only [List.foldl_cons]
    rcases hops g List.mem_cons_self with hand | hor | hgn
    · have hnot_r : (rest.filter isNot).length ≤ 1 := by
        simp [List.filter_cons, isNot, hand] at hnot; exact hnot
      exact ih hops_r hnot_r _ _ _ _
        (step_mono_and_or g (Or.inl hand) w0 w1 h01)
        (step_mono_and_or g (Or.inl hand) w1 w2 h12)
        (step_mono_and_or g (Or.inl hand) w2 w3 h23)
    · have hnot_r : (rest.filter isNot).length ≤ 1 := by
        simp [List.filter_cons, isNot, hor] at hnot; exact hnot
      exact ih hops_r hnot_r _ _ _ _
        (step_mono_and_or g (Or.inr hor) w0 w1 h01)
        (step_mono_and_or g (Or.inr hor) w1 w2 h12)
        (step_mono_and_or g (Or.inr hor) w2 w3 h23)
    · have hnot_r0 : (rest.filter isNot).length = 0 := by
        rw [List.filter_cons] at hnot
        have hgis : isNot g = true := by simp [isNot, hgn]
        rw [hgis] at hnot
        simp only [↓reduceIte, List.length_cons] at hnot
        omega
      have hno_r : ∀ g' ∈ rest, g'.op = GateOp.and ∨ g'.op = GateOp.or := by
        intro g' hg'
        rcases hops_r g' hg' with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso
          have hmem : g' ∈ rest.filter isNot :=
            List.mem_filter.mpr ⟨hg', by simp [isNot, h]⟩
          have hnil : rest.filter isNot = [] :=
            List.eq_nil_of_length_eq_zero hnot_r0
          rw [hnil] at hmem
          cases hmem
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      set v1 := g.op.eval (g.inputs.map fun i => w1.getD i false)
      set v2 := g.op.eval (g.inputs.map fun i => w2.getD i false)
      set v3 := g.op.eval (g.inputs.map fun i => w3.getD i false)
      have hv10 : v1 ≤ v0 := not_eval_anti g hgn w0 w1 h01
      have hv21 : v2 ≤ v1 := not_eval_anti g hgn w1 w2 h12
      have hv32 : v3 ≤ v2 := not_eval_anti g hgn w2 w3 h23
      rintro ⟨h0, h1, h2, h3⟩
      by_cases hv01 : v0 ≤ v1
      · have hle := foldl_mono_no_not rest hno_r (step w0 g) (step w1 g)
          (getD_append_le w0 w1 v0 v1 h01 hv01)
        have := hle.2 out
        rw [h0, h1] at this
        exact Bool.noConfusion (this rfl)
      · have hv23 : v2 ≤ v3 := by
          cases hv0 : v0 <;> cases hv1 : v1 <;> cases hv2 : v2 <;> cases hv3 : v3 <;> simp_all
        have hle := foldl_mono_no_not rest hno_r (step w2 g) (step w3 g)
          (getD_append_le w2 w3 v2 v3 h23 hv23)
        have := hle.2 out
        rw [h2, h3] at this
        exact Bool.noConfusion (this rfl)

def vecOf (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i.val

lemma tableIndex_vecOf (m : ℕ) (hm : m < 64) : tableIndex (vecOf m) = m := by
  have : ∀ x : Fin 64, tableIndex (vecOf x.val) = x.val := by decide
  exact this ⟨m, hm⟩

lemma listLe_vecOf (m1 m2 : ℕ) (h : ∀ i : Fin 6, m1.testBit i.val ≤ m2.testBit i.val) :
    ListLe (List.ofFn (vecOf m1)) (List.ofFn (vecOf m2)) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hi : i < 6
  · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [hi, ↓reduceDIte, Option.getD_some]
    exact h ⟨i, hi⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hi]

lemma main_proof (C : Circuit) (hfan : FanInTwo C)
    (heval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18081952504852189491 : ℕ).testBit (tableIndex x)) :
    2 ≤ notCount C := by
  by_contra hlt
  have hle1 : (C.gates.filter isNot).length ≤ 1 := by
    rw [← notCount_eq_filter_isNot C]; omega
  have hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have hmem := (hfan g hg).1
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have h01 : ListLe (List.ofFn (vecOf 0)) (List.ofFn (vecOf 2)) := listLe_vecOf 0 2 (by decide)
  have h12 : ListLe (List.ofFn (vecOf 2)) (List.ofFn (vecOf 27)) := listLe_vecOf 2 27 (by decide)
  have h23 : ListLe (List.ofFn (vecOf 27)) (List.ofFn (vecOf 31)) := listLe_vecOf 27 31 (by decide)
  have he0 : C.eval (List.ofFn (vecOf 0)) = true := by
    rw [heval, tableIndex_vecOf 0 (by omega)]; decide
  have he1 : C.eval (List.ofFn (vecOf 2)) = false := by
    rw [heval, tableIndex_vecOf 2 (by omega)]; decide
  have he2 : C.eval (List.ofFn (vecOf 27)) = true := by
    rw [heval, tableIndex_vecOf 27 (by omega)]; decide
  have he3 : C.eval (List.ofFn (vecOf 31)) = false := by
    rw [heval, tableIndex_vecOf 31 (by omega)]; decide
  exact no_two_drops C.gates hops hle1 _ _ _ _ h01 h12 h23 C.output ⟨he0, he1, he2, he3⟩

end PEqualNP.Outside.L_lib_12116_aux

theorem PEqualNP.Outside.L_lib_12116 : (
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18081952504852189491 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
    2 ≤ PEqualNP.NotBracket.notCount C
  ) := by
  exact PEqualNP.Outside.L_lib_12116_aux.main_proof
