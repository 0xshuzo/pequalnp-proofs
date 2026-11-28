import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18548.Reader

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



abbrev V := Fin 14
abbrev I := Fin 7
def P (u : I) : V := Fin.castAdd 7 u
def L (v : I) : V := Fin.natAdd 7 v
def edge (u v : V) := ∃p l : I,p∈fanoLines l ∧ ((P p=u ∧ L l=v) ∨ (P p=v ∧ L l=u))
instance (u v : V) : Decidable (edge u v) := inferInstanceAs (Decidable (∃ _ : I,_))
theorem separates : ∀u v : V,u≠v → ∃k : V,k≠u ∧ k≠v ∧ edge u k ∧ ¬edge v k := by decide +kernel
def pair (u v : V) (i : V) := decide (i=u ∨ i=v)
def full (x : V→Bool) := ∃p l : I,p∈fanoLines l ∧ x (P p)=true ∧ x (L l)=true
instance (x : V→Bool) : Decidable (full x) := inferInstanceAs (Decidable (∃ _ : I,_))
theorem pair_full : ∀u v : V,full (pair u v) ↔ edge u v := by decide +kernel
theorem loopFree : ∀u : V,¬edge u u := by decide +kernel
theorem transferSet (C : Circuit) (ao : IsAO2 14 C) (u : V) (x y : V→Bool)
     (except : ∀i : V,i≠u → x i=true → y i=true)
    (readers : ∀g∈C.gates,u.val∈g.inputs → g.op=.or ∧ ∃v : V,v.val∈g.inputs ∧ y v=true)
    (w : Nat) (ne : w≠u.val) :
    wireVal 14 C w x=true → wireVal 14 C w y=true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases raw : w<14
    · rw [wireVal_input _ _ _ raw,wireVal_input _ _ _ raw]
      exact except _ (fun eq=>ne (congrArg Fin.val eq))
    · let j:=w-14
      have eq : w=14+j := by dsimp [j];omega
      by_cases hj : j<C.gates.length
      · let g:=C.gates[j]
        have mem : g∈C.gates := List.getElem_mem hj
        have lookup : C.gates[j]?=some g := List.getElem?_eq_getElem hj
        have gate : gateAt C j=g := List.getD_eq_getElem _ _ hj
        have prior : ∀i∈g.inputs,i<14+j := gate ▸ ao.2.1 j hj
        rw [eq,wireVal_gate _ _ _ _ lookup prior,wireVal_gate _ _ _ _ lookup prior]
        by_cases has : u.val∈g.inputs
        · obtain ⟨o,v,b,hy⟩:=readers g mem has
          intro _
          rw [o]
          change (g.inputs.map (fun i=>wireVal 14 C i y)).any id=true
          rw [List.any_eq_true]
          exact ⟨true,List.mem_map.mpr ⟨v.val,b,(wireVal_input _ _ _ v.isLt).trans hy⟩,rfl⟩
        · obtain ⟨a,b,ab⟩:=List.length_eq_two.mp (ao.2.2 _ mem)
          have transferIn (i : Nat) (p : i∈g.inputs) := ih i (by have := prior i p;omega) (by rintro rfl;exact has p)
          have A:=transferIn a (by simp [ab])
          have B:=transferIn b (by simp [ab])
          rcases ao.1 _ mem with op|op <;> rw [op,ab] <;>
            simp only [List.map_cons,List.map_nil,GateOp.eval,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
              id_eq,Bool.and_true,Bool.or_false,Bool.or_eq_true_iff,Bool.and_eq_true_iff] <;> tauto
      · intro old
        have out : (C.wires (List.ofFn x)).length≤w := by
          change (C.gates.foldl wstep (List.ofFn x)).length≤w
          rw [wfold_len,List.length_ofFn]
          omega
        change (C.wires (List.ofFn x)).getD w false=true at old
        rw [List.getD_eq_default _ _ out] at old
        contradiction

def triple (a b k : V) (i : V) := decide (i=a ∨ i=b ∨ i=k)
def table (u v : V) := (([10368, 4480, 8960, 1664, 3328, 6656, 13312, 11, 22, 44, 88, 49, 98, 69] : List Nat).getD u.val 0).testBit v.val
theorem tbl : ∀u v : V,edge u v ↔ table u v=true := by decide +kernel
theorem find : ∀u a b : V,u≠a → u≠b → table a b=false →
    ∃k : V, table u k=true ∧ table a k=false ∧ table b k=false := by decide +kernel
theorem noTriple : ∀a b k : V, table a b=false → table a k=false → table b k=false →
    ¬full (triple a b k) := by decide +kernel
theorem twoPartners (C : Circuit) (ao : IsAO2 14 C)
    (correct : ∀x : V→Bool,C.eval (List.ofFn x)=true ↔ full x) (u a b : V)
    (ua : u≠a) (ub : u≠b) (independent : ¬edge a b) :
    ∃g∈C.gates,u.val∈g.inputs ∧ ¬(g.op=.or ∧ (a.val∈g.inputs ∨ b.val∈g.inputs)) := by
  classical
  by_contra missing
  have ab : table a b=false := Bool.eq_false_iff.mpr (fun h=>independent ((tbl a b).mpr h))
  obtain ⟨k,uk,ak,bk⟩:=find u a b ua ub ab
  have yes := (correct _).mpr ((pair_full _ _).mpr ((tbl u k).mpr uk))
  have all (g : Gate) (hg : g∈C.gates) (hu : u.val∈g.inputs) :
      g.op=.or ∧ (a.val∈g.inputs ∨ b.val∈g.inputs) := by
    by_contra h
    exact missing ⟨g,hg,hu,h⟩
  have noOut : C.output≠u.val := by
    intro e
    have on : C.eval (List.ofFn (pair u u))=true := by
      change wireVal 14 C C.output (pair u u)=true
      rw [e,wireVal_input _ _ _ u.isLt]
      simp [pair]
    exact loopFree u ((pair_full _ _).mp ((correct _).mp on))
  have tr:=transferSet C ao u (pair u k) (triple a b k) (by
    intro i ne on
    have opts : i=u ∨ i=k := of_decide_eq_true on
    exact decide_eq_true (Or.inr (Or.inr (opts.resolve_left ne)))) (by
    intro g hg hu
    obtain ⟨op,ha|hb⟩:=all g hg hu
    · exact ⟨op,a,ha,by simp [triple]⟩
    · exact ⟨op,b,hb,by simp [triple]⟩) _ noOut yes
  exact noTriple a b k ab ak bk ((correct _).mp tr)
end PEqualNP.Outside.L_meta_18548.Reader
