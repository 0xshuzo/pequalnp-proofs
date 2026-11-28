import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18548.Move

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge
set_option maxHeartbeats 1500000
def wstep : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
  fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
theorem wfold_len : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (xs : List Bool),
    (gs.foldl wstep xs).length = xs.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro xs; simp
  | cons g rest ih =>
    intro xs
    simp only [List.foldl_cons, ih, wstep, List.length_append, List.length_cons, List.length_nil]
    omega
theorem wfold_getD_lt : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (xs : List Bool) (r : ℕ),
    r < xs.length → (gs.foldl wstep xs).getD r false = xs.getD r false := by
  intro gs
  induction gs with
  | nil => intro xs r _; rfl
  | cons g rest ih =>
    intro xs r hr
    simp only [List.foldl_cons]
    have hr' : r < (wstep xs g).length := by
      simp only [wstep, List.length_append, List.length_singleton]; omega
    rw [ih (wstep xs g) r hr']
    simp only [wstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hr]
theorem wireVal_input : ∀ (D : PEqualNP.CircuitLowerBounds.Circuit) (x : Fin 14 → Bool) (r : ℕ)
    (hr : r < 14), PEqualNP.CleanedNonEdge.wireVal 14 D r x = x ⟨r, hr⟩ := by
  intro D x r hr
  have hlen : (List.ofFn x).length = 14 := List.length_ofFn
  have hlt : r < (List.ofFn x).length := by omega
  change (D.gates.foldl wstep (List.ofFn x)).getD r false = x ⟨r, hr⟩
  rw [wfold_getD_lt D.gates (List.ofFn x) r hlt, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hr]
theorem wireVal_gate : ∀ (D : PEqualNP.CircuitLowerBounds.Circuit) (x : Fin 14 → Bool) (k : ℕ)
    (g : PEqualNP.CircuitLowerBounds.Gate),
    D.gates[k]? = some g → (∀ i ∈ g.inputs, i < 14 + k) →
    PEqualNP.CleanedNonEdge.wireVal 14 D (14 + k) x =
      g.op.eval (g.inputs.map fun i => PEqualNP.CleanedNonEdge.wireVal 14 D i x) := by
  intro D x k g hgk hlt
  have hk : k < D.gates.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hgk
    cases hgk
  have hg_eq : D.gates[k] = g := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hgk)
  have hsplit : D.gates = D.gates.take k ++ g :: D.gates.drop (k + 1) := by
    rw [← hg_eq, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  let pref := (D.gates.take k).foldl wstep (List.ofFn x)
  have hpref_len : pref.length = 14 + k := by
    dsimp only [pref]
    rw [wfold_len, List.length_ofFn, List.length_take]
    omega
  have hwires_eq : D.wires (List.ofFn x) =
      (D.gates.drop (k + 1)).foldl wstep (wstep pref g) := by
    change D.gates.foldl wstep (List.ofFn x) = _
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hpref_get : ∀ i < 14 + k, pref.getD i false = PEqualNP.CleanedNonEdge.wireVal 14 D i x := by
    intro i hi
    change pref.getD i false = (D.wires (List.ofFn x)).getD i false
    rw [hwires_eq]
    have hi1 : i < (wstep pref g).length := by
      simp only [wstep, List.length_append, List.length_singleton]; omega
    rw [wfold_getD_lt _ _ i hi1]
    have hi0 : i < pref.length := by omega
    simp only [wstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi0]
  change (D.wires (List.ofFn x)).getD (14 + k) false = _
  rw [hwires_eq]
  have hidx : 14 + k < (wstep pref g).length := by
    simp only [wstep, List.length_append, List.length_singleton]; omega
  rw [wfold_getD_lt _ _ (14 + k) hidx]
  have hstep_at : (wstep pref g).getD (14 + k) false =
      g.op.eval (g.inputs.map fun i => pref.getD i false) := by
    simp only [wstep, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hpref_len]
    simp
  rw [hstep_at]
  congr 1
  exact List.map_congr_left fun i hi => hpref_get i (hlt i hi)


def rot (k i : Nat) := if i=k then 0 else if i<k then i+1 else i
def back (k i : Nat) := if i=0 then k else if i≤k then i-1 else i
def W (k i : Nat) := if i<14 then i else 14+rot k (i-14)
theorem back_rot (k i : Nat) : back k (rot k i)=i := by unfold back rot;split_ifs <;> omega
theorem rot_back (k i : Nat) : rot k (back k i)=i := by unfold back rot;split_ifs <;> omega
theorem rot_lt {k j s : Nat} (a : k<s) (b : j<s) : rot k j<s := by unfold rot;split_ifs <;> omega
theorem back_lt {k j s : Nat} (a : k<s) (b : j<s) : back k j<s := by unfold back;split_ifs <;> omega
theorem preserve {k j i : Nat} (ord : i<14+j) (raw : j=k → i<14) :
    W k i < 14+rot k j := by unfold W rot;split_ifs <;> omega
theorem winj (k : Nat) : Function.Injective (W k) := by
  intro i j e
  by_cases hi : i<14 <;> by_cases hj : j<14 <;> simp [W,hi,hj] at e
  · exact e
  · omega
  · omega
  · have h:=congrArg (back k) e
    rw [back_rot,back_rot] at h
    omega
def rename (k : Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map (W k)⟩
def move (C : Circuit) (k : Nat) (hk : k<C.size) : Circuit :=
  ⟨List.ofFn (fun t : Fin C.gates.length => rename k (C.gates[back k t.val]'(back_lt hk t.isLt))),W k C.output⟩
theorem moved_get (C : Circuit) (k : Nat) (hk : k<C.size) (j : Nat) (hj : j<C.gates.length) :
    (move C k hk).gates[rot k j]?=some (rename k C.gates[j]) := by
  simp [move,List.getElem?_ofFn,rot_lt hk hj,back_rot]
def Raw (C : Circuit) (k : Nat) (hk : k<C.size) := ∀i∈C.gates[k].inputs,i<14
theorem earlier (C : Circuit) (hr : ReadsBack 14 C) {j : Nat} (hj : j<C.gates.length) :
    ∀i∈C.gates[j].inputs,i<14+j := by
  have h:=hr j hj
  have e : gateAt C j=C.gates[j] := List.getD_eq_getElem _ _ hj
  rwa [e] at h
theorem translate (C : Circuit) (k : Nat) (hk : k<C.size) (hr : ReadsBack 14 C) (raw : Raw C k hk)
    (x : Fin 14→Bool) (w : Nat) :
    wireVal 14 (move C k hk) (W k w) x = wireVal 14 C w x := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases input : w<14
    · rw [show W k w=w by simp [W,input],wireVal_input _ _ _ input,wireVal_input _ _ _ input]
    · let j:=w-14
      have e : w=14+j := by dsimp [j];omega
      have ew : W k w=14+rot k j := by simp [W,input,j]
      by_cases hj : j<C.gates.length
      · have ord:=earlier C hr hj
        have ro (i) (mem : i∈C.gates[j].inputs) : j=k → i<14 := by
          intro h
          have mem' : i∈C.gates[k].inputs := by simpa only [h] using mem
          exact raw _ mem'
        have order (i) (mem : i∈(rename k C.gates[j]).inputs) : i<14+rot k j := by
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
          exact preserve (ord a ha) (ro a ha)
        rw [ew,wireVal_gate _ _ _ _ (moved_get C k hk j hj) order,e,wireVal_gate _ _ _ _ (List.getElem?_eq_getElem hj) ord]
        unfold rename
        simp only [List.map_map]
        congr 1
        exact List.map_congr_left (fun a ha=>ih a (by have := ord a ha;omega))
      · have past : 14+C.gates.length≤w := by omega
        have rotEq : rot k j=j := by unfold rot;split_ifs <;> change k<C.gates.length at hk <;> omega
        have weq : W k w=w := by omega
        have beyond (D : Circuit) (bound : 14+D.gates.length≤w) : wireVal 14 D w x=false := by
          change (D.gates.foldl wstep (List.ofFn x)).getD w false=false
          rw [List.getD_eq_default _ _ (by rw [wfold_len,List.length_ofFn];exact bound)]
        rw [weq,beyond C past,beyond _ (by simpa [move] using past)]
theorem legal (C : Circuit) (k : Nat) (hk : k<C.size) (h : IsAO2 14 C) (raw : Raw C k hk)
    (nd : ∀g∈C.gates,g.inputs.Nodup) :
    IsAO2 14 (move C k hk) ∧ ∀g∈(move C k hk).gates,g.inputs.Nodup := by
  have pre (g : Gate) (hg : g∈(move C k hk).gates) : ∃g0∈C.gates, g=rename k g0 := by
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
    exact ⟨_,List.getElem_mem _,rfl⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro g hg
    obtain ⟨a,ha,rfl⟩:=pre g hg
    exact h.1 a ha
  · intro j hj w hw
    have bound : j<C.gates.length := by simpa [move] using hj
    let i:=back k j
    have hi : i<C.gates.length := back_lt hk bound
    have jj : rot k i=j := rot_back k j
    have lookup := moved_get C k hk i hi
    rw [jj] at lookup
    have gat : gateAt (move C k hk) j=rename k C.gates[i] := by simp [gateAt,List.getD_eq_getElem?_getD,lookup]
    rw [gat] at hw
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hw
    rw [←jj]
    apply preserve (earlier C h.2.1 hi a ha)
    intro eq
    have mem : a∈C.gates[k].inputs := by simpa only [eq] using ha
    exact raw a mem
  · intro g hg
    obtain ⟨a,ha,rfl⟩:=pre g hg
    simpa only [rename,List.length_map] using h.2.2 a ha
  · intro g hg
    obtain ⟨a,ha,rfl⟩:=pre g hg
    exact (nd a ha).map (winj k)
theorem rawFirst (C : Circuit) (k : Nat) (hk : k<C.size) (h : IsAO2 14 C) (raw : Raw C k hk)
    (nd : ∀g∈C.gates,g.inputs.Nodup) :
    ∃D : Circuit,D.size=C.size ∧ IsAO2 14 D ∧ (∀g∈D.gates,g.inputs.Nodup) ∧
      (∀x : Fin 14→Bool,D.eval (List.ofFn x)=C.eval (List.ofFn x)) ∧
      (gateAt D 0).op=C.gates[k].op := by
  let D:=move C k hk
  obtain ⟨ok,uniq⟩:=legal C k hk h raw nd
  refine ⟨D,by simp [D,move,Circuit.size],ok,uniq,fun x=>translate C k hk h.2.1 raw x C.output,?_⟩
  have hh:=moved_get C k hk k hk
  rw [show rot k k=0 by simp [rot]] at hh
  simp [D,gateAt,List.getD_eq_getElem?_getD,hh,rename]
end PEqualNP.Outside.L_meta_18548.Move
