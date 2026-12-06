import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_171437_aux.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h


end PEqualNP.Outside.L_meta_171437_aux.Helpers
namespace PEqualNP.Outside.L_meta_171437_aux.Rewire
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_171437_aux.Helpers in
theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Monotone2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output

theorem singletonPack {n m : ℕ} (x : Fin n→Bool) (y : Fin m→Bool) :
    List.ofFn (fun i : Fin (n+m)=>if h:i.val<n then x ⟨i,h⟩ else y ⟨i.val-n,by omega⟩) =
      List.ofFn x++List.ofFn y := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    by_cases bound:i<n
    · simp [List.getElem_append,bound]
    · simp [List.getElem_append,bound]

theorem clamp {g M P : ℕ} (sub : g≤M) (y : Fin P→Bool) (C : Circuit) (hC : Monotone2 C) :
    ∃D : Circuit,Monotone2 D ∧ D.size≤C.size+2 ∧
      ∀z : Fin g→Bool,D.eval (List.ofFn z)=
        C.eval (List.ofFn (fun p : Fin M=>if h:p.val<g then z ⟨p,h⟩ else false)++List.ofFn y) := by
  let f (i : Fin (M+P)) : Sum Bool (Fin g):=
    if h:i.val<M then (if j:i.val<g then .inr ⟨i,j⟩ else .inl false)
    else .inl (y ⟨i.val-M,by omega⟩)
  obtain ⟨D,leg,size,ev⟩:=restrictCircuit C hC f
  refine ⟨D,leg,size,?_⟩
  intro z
  rw [ev,←singletonPack]
  congr 2
  funext i
  by_cases h:i.val<M
  · by_cases j:i.val<g <;> simp [f,h,j]
  · simp [f,h]

end PEqualNP.Outside.L_meta_171437_aux.Rewire
