import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17683
open PEqualNP.CircuitLowerBounds
def charge (g : Gate) : Nat := match g.op with | .or => 1 | _ => 0
namespace Cut
open PEqualNP.CircuitLowerBounds
def back (n : Nat) (gs : List Gate) (outs : Finset Nat) : Finset Nat :=
  match gs with
  | [] => outs
  | g::tail =>
    let T := back (n+1) tail outs
    match g.op with
    | .and => if n∈T then T.erase n ∪ g.inputs.toFinset else T
    | _ => T
def joins (gs : List Gate) : Nat :=
  (gs.map (fun g => match g.op with | .and => 1 | _ => 0)).sum

theorem count (gs : List Gate) (fan : ∀ g∈gs,g.inputs.length ≤ 2) (n : Nat) (W : Finset Nat) :
    (back n gs W).card ≤ joins gs + W.card := by
  induction gs generalizing n with
  | nil => simp [back,joins]
  | cons g tail ih =>
    let T := back (n+1) tail W
    have old : T.card ≤ joins tail + W.card := ih (fun t ht => fan t (List.mem_cons_of_mem _ ht)) (n+1)
    have two := (List.toFinset_card_le g.inputs).trans (fan g List.mem_cons_self)
    cases op : g.op with
    | and =>
      have sum : joins (g::tail)=1+joins tail := by simp [joins,op]
      rw [sum]
      change (match g.op with | .and => if n∈T then T.erase n ∪ g.inputs.toFinset else T | _ => T).card ≤ _
      rw [op]
      change (if n∈T then T.erase n ∪ g.inputs.toFinset else T).card ≤ (1+joins tail)+W.card
      by_cases inside : n∈T
      · rw [if_pos inside]
        have uc := Finset.card_union_le (T.erase n) g.inputs.toFinset
        rw [Finset.card_erase_of_mem inside] at uc
        have nonempty := Finset.card_pos.mpr ⟨n,inside⟩
        omega
      · rw [if_neg inside]
        omega
    | or => simpa only [back,op,joins,List.map_cons,List.sum_cons,Nat.zero_add] using old
    | not => simpa only [back,op,joins,List.map_cons,List.sum_cons,Nat.zero_add] using old
    | mod m => simpa only [back,op,joins,List.map_cons,List.sum_cons,Nat.zero_add] using old
    | maj => simpa only [back,op,joins,List.map_cons,List.sum_cons,Nat.zero_add] using old

theorem sumCost (gs : List Gate) (ao : ∀ g∈gs, g.op=.and ∨ g.op=.or) :
    (gs.map charge).sum + joins gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g tail ih =>
    have old := ih (fun t ht => ao t (List.mem_cons_of_mem _ ht))
    rcases ao g List.mem_cons_self with op | op <;>
      simp only [List.map_cons,List.sum_cons,joins,charge,op,List.length_cons] at * <;> omega

theorem twinSize (a b : Nat) : ({a,b} : Finset Nat).card ≤ 2 := by
  calc
    _ ≤ ({b} : Finset Nat).card+1 := Finset.card_insert_le _ _
    _ = 2 := by simp
end Cut

namespace Aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
def appendStep {α : Type} (next : List α → Gate → α) (xs : List α) (g : Gate) :
    List α := xs ++ [next xs g]

lemma fold_length {α : Type} (next : List α → Gate → α) (gs : List Gate) (xs : List α) :
    (gs.foldl (appendStep next) xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendStep, List.length_append, List.length_cons,
      List.length_nil]
    omega

lemma fold_getD_lt {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    (gs.foldl (appendStep next) xs).getD i d = xs.getD i d := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [appendStep]; omega)]
    exact List.getD_append _ _ _ _ hi

lemma fold_prefix {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (j i : ℕ) (d : α)
    (hi : i < ((gs.take j).foldl (appendStep next) xs).length) :
    (gs.foldl (appendStep next) xs).getD i d =
      ((gs.take j).foldl (appendStep next) xs).getD i d := by
  calc
    _ = ((gs.take j ++ gs.drop j).foldl (appendStep next) xs).getD i d := by
      rw [List.take_append_drop]
    _ = _ := by rw [List.foldl_append, fold_getD_lt next _ _ i d hi]

lemma fold_at {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (j : ℕ) (hj : j < gs.length) (d : α) :
    (gs.foldl (appendStep next) xs).getD (xs.length + j) d =
      next ((gs.take j).foldl (appendStep next) xs) gs[j] := by
  let pre := (gs.take j).foldl (appendStep next) xs
  have hlen : pre.length = xs.length + j := by
    simp [pre, fold_length, Nat.min_eq_left (Nat.le_of_lt hj)]
  calc
    _ = ((gs.take j ++ gs.drop j).foldl (appendStep next) xs).getD (xs.length + j) d := by
      rw [List.take_append_drop]
    _ = _ := by
      rw [List.foldl_append, List.drop_eq_getElem_cons hj, List.foldl_cons]
      change ((gs.drop (j + 1)).foldl (appendStep next)
        (appendStep next pre gs[j])).getD (xs.length + j) d = _
      rw [← hlen, fold_getD_lt next _ _ _ _ (by simp [appendStep])]
      simp only [appendStep, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl pre.length),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rfl

def wireNext (xs : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => xs.getD i false)

lemma gateAt_eq (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

end Aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
open PEqualNP.MetaComplexity.NestedCover
namespace Cut
def holds (u : Nat → Bool) (W : Finset Nat) := ∀ j ∈ W, u j = true
def Law (n : Nat) (gs : List Gate) (u : Nat → Bool) :=
  ∀ (j : Nat) (hj : j<gs.length), gs[j].op = .and → (u (n+j)=true ↔ ∀ i∈gs[j].inputs, u i=true)

lemma replace (n : Nat) (T ins : Finset Nat) (u : Nat → Bool)
    (eq : u n = true ↔ ∀ j ∈ ins, u j = true) (mem : n ∈ T) :
    holds u T ↔ holds u (T.erase n ∪ ins) := by
  constructor
  · intro h j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · exact h j (Finset.mem_of_mem_erase hj)
    · exact eq.mp (h n mem) j hj
  · intro h j hj
    by_cases same : j=n
    · subst j
      exact eq.mpr (fun a ha => h a (Finset.mem_union_right _ ha))
    · exact h j (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨same,hj⟩))

theorem represents (gs : List Gate) (n : Nat) (u : Nat → Bool) (W : Finset Nat) (law : Law n gs u) :
    holds u W ↔ holds u (back n gs W) := by
  induction gs generalizing n with
  | nil => rfl
  | cons g rest ih =>
    have tl : Law (n+1) rest u := by
      intro j hj op
      have hh : j+1 < (g::rest).length := by simpa using hj
      have ho : (g::rest)[j+1].op=.and := by simpa using op
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using law (j+1) hh ho
    let T := back (n+1) rest W
    have h0 : holds u W ↔ holds u T := ih (n+1) tl
    cases op : g.op with
    | and =>
      have at0 : u n = true ↔ ∀ i∈g.inputs, u i=true := by
        simpa using law 0 (by simp) (by simpa using op)
      change holds u W ↔ holds u (match g.op with | .and => if n∈T then T.erase n ∪ g.inputs.toFinset else T | _ => T)
      rw [op]
      by_cases mem : n∈T
      · rw [if_pos mem]
        exact h0.trans (replace n T g.inputs.toFinset u (by simpa) mem)
      · simpa only [if_neg mem] using h0
    | or => simpa only [back,op] using h0
    | not => simpa only [back,op] using h0
    | mod m => simpa only [back,op] using h0
    | maj => simpa only [back,op] using h0

theorem sampleLaw (C : Circuit) (hb : ReadsBack 26 C) (x : List Bool) (len : x.length=26) :
    Law 26 C.gates (fun t => (C.wires x).getD t false) := by
  intro j hj hop
  let y (i : Nat) := (C.wires x).getD i false
  have full : y (26+j) = C.gates[j].op.eval (C.gates[j].inputs.map y) := by
    change (C.gates.foldl (Aux.appendStep Aux.wireNext) x).getD (26+j) false=_
    rw [← len, Aux.fold_at Aux.wireNext _ _ j hj false]
    unfold Aux.wireNext
    congr 1
    apply List.map_congr_left
    intro i hi
    have prev := hb j hj i (by simpa only [Aux.gateAt_eq C j hj] using hi)
    exact (Aux.fold_prefix Aux.wireNext C.gates x j i false
      (by simpa [Aux.fold_length,len,Nat.min_eq_left (Nat.le_of_lt hj)] using prev)).symm
  change y (26+j)=true ↔ ∀ i∈C.gates[j].inputs, y i=true
  rw [full,hop]
  simp [GateOp.eval]

def covers {α : Type} (v : α → Nat → Bool) (W : Finset Nat) := ∀ row, ¬holds (v row) W

theorem minimalCover {α : Type} (v : α → Nat → Bool) (W : Finset Nat) (h : covers v W) :
    ∃ M ⊆ W, covers v M ∧ ∀ j∈M, ∃ row : α, ∀ i∈M, v row i = decide (i≠j) := by
  classical
  by_cases cut : ∃ j∈W, covers v (W.erase j)
  · obtain ⟨j,hj,smaller⟩ := cut
    obtain ⟨M,sub,hit,essential⟩ := minimalCover v (W.erase j) smaller
    exact ⟨M,sub.trans (Finset.erase_subset _ _),hit,essential⟩
  · refine ⟨W,Finset.Subset.refl _,h,?_⟩
    intro j hj
    have failed : ¬covers v (W.erase j) := fun c => cut ⟨j,hj,c⟩
    unfold covers at failed
    push_neg at failed
    obtain ⟨row,yes⟩ := failed
    have no : v row j=false := by
      cases vj : v row j with
      | false => rfl
      | true =>
        exfalso
        apply h row
        intro i hi
        by_cases eq : i=j
        · simpa only [eq] using vj
        · exact yes i (Finset.mem_erase.mpr ⟨eq,hi⟩)
    refine ⟨row,?_⟩
    intro i hi
    by_cases eq : i=j
    · subst i; simpa using no
    · simpa [eq] using yes i (Finset.mem_erase.mpr ⟨eq,hi⟩)
termination_by W.card
decreasing_by exact Finset.card_erase_lt_of_mem hj
end Cut
end PEqualNP.Outside.L_meta_17683
