import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2339_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.NotBracket

lemma getD_append_left {α : Type*} (l1 l2 : List α) (k : ℕ) (d : α) (hk : k < l1.length) :
    (l1 ++ l2).getD k d = l1.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma getD_append_right {α : Type*} (l1 l2 : List α) (k : ℕ) (d : α) (hk : l1.length ≤ k) :
    (l1 ++ l2).getD k d = l2.getD (k - l1.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (k : ℕ) (d : α) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hk]

lemma foldl_wires_append (gs : List Gate) (w : List Bool) :
    ∃ ext : List Bool,
      gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w =
        w ++ ext ∧ ext.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g rest ih =>
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨ext, heq, hlen⟩ := ih (w ++ [v])
    refine ⟨v :: ext, ?_, by simp [hlen]⟩
    rw [List.foldl_cons]
    change (rest.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) (w ++ [v])) = w ++ v :: ext
    rw [heq, List.append_assoc]
    rfl

lemma foldl_wires_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun idx => acc.getD idx false)]) w).getD i false =
      w.getD i false := by
  obtain ⟨ext, heq, _⟩ := foldl_wires_append gs w
  rw [heq, getD_append_left _ _ _ _ hi]

lemma wires_getD_input (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_wires_prefix C.gates x i hi

lemma wires_getD_gate (C : Circuit) (x : List Bool) (hRB : ReadsBack x.length C)
    (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]; exact h1.symm
  have hgate : gateAt C j = C.gates[j] := by
    unfold gateAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  rw [hgate]
  set f := fun (acc : List Bool) (g : Gate) => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]
  have hstep : C.wires x = (C.gates.drop (j + 1)).foldl f
      ((C.gates.take j).foldl f x ++
        [C.gates[j].op.eval (C.gates[j].inputs.map fun i => ((C.gates.take j).foldl f x).getD i false)]) := by
    unfold Circuit.wires
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  obtain ⟨ext, hext, hlen_ext⟩ := foldl_wires_append (C.gates.take j) x
  have hw_len : ((C.gates.take j).foldl f x).length = x.length + j := by
    rw [hext, List.length_append, hlen_ext, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  rw [hstep]
  have hlt_new : x.length + j < ((C.gates.take j).foldl f x ++
      [C.gates[j].op.eval (C.gates[j].inputs.map fun i => ((C.gates.take j).foldl f x).getD i false)]).length := by
    rw [List.length_append, hw_len]; simp
  rw [foldl_wires_prefix (C.gates.drop (j + 1)) _ (x.length + j) hlt_new]
  rw [getD_append_right _ _ _ _ (by omega)]
  have hsub : x.length + j - ((C.gates.take j).foldl f x).length = 0 := by omega
  rw [hsub, List.getD_cons_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hrb_i : i < x.length + j := by
    have := hRB j hj i
    rw [hgate] at this
    exact this hi
  have hlt1 : i < ((C.gates.take j).foldl f x).length := by omega
  have hlt2 : i < ((C.gates.take j).foldl f x ++
      [C.gates[j].op.eval (C.gates[j].inputs.map fun i => ((C.gates.take j).foldl f x).getD i false)]).length := by
    rw [List.length_append]; omega
  rw [foldl_wires_prefix (C.gates.drop (j + 1)) _ i hlt2, getD_append_left _ _ _ _ hlt1]

lemma gateAt_of_getElem (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  unfold gateAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

lemma getD_z_a {k : ℕ} (a a' d d' : Finset (Fin k)) (i : Fin k) :
    (List.ofFn (fun i : Fin k => decide (i ∈ a)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ a')) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d')) ++ [false, true]).getD i.val false =
      decide (i ∈ a) := by
  have h1 : i.val < (List.ofFn (fun i : Fin k => decide (i ∈ a))).length := by simp [i.isLt]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_append_left _ _ _ _ h1,
    getD_ofFn _ _ _ i.isLt]

lemma getD_z_a' {k : ℕ} (a a' d d' : Finset (Fin k)) (i : Fin k) :
    (List.ofFn (fun i : Fin k => decide (i ∈ a)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ a')) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d')) ++ [false, true]).getD (k + i.val) false =
      decide (i ∈ a') := by
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [getD_append_left _ _ _ _ (by simp [i.isLt]), getD_ofFn _ _ _ i.isLt]

lemma getD_z_d {k : ℕ} (a a' d d' : Finset (Fin k)) (i : Fin k) :
    (List.ofFn (fun i : Fin k => decide (i ∈ a)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ a')) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d')) ++ [false, true]).getD (2 * k + i.val) false =
      decide (i ∈ d) := by
  rw [List.append_assoc, List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_ofFn]
  have hsub : 2 * k + i.val - (k + k) = i.val := by omega
  rw [hsub, getD_append_left _ _ _ _ (by simp [i.isLt]), getD_ofFn _ _ _ i.isLt]

lemma getD_z_d' {k : ℕ} (a a' d d' : Finset (Fin k)) (i : Fin k) :
    (List.ofFn (fun i : Fin k => decide (i ∈ a)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ a')) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d')) ++ [false, true]).getD (3 * k + i.val) false =
      decide (i ∈ d') := by
  rw [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_ofFn]
  have hsub : 3 * k + i.val - (k + k + k) = i.val := by omega
  rw [hsub, getD_append_left _ _ _ _ (by simp [i.isLt]), getD_ofFn _ _ _ i.isLt]

lemma getD_z_false {k : ℕ} (a a' d d' : Finset (Fin k)) :
    (List.ofFn (fun i : Fin k => decide (i ∈ a)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ a')) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d)) ++
     List.ofFn (fun i : Fin k => decide (i ∈ d')) ++ [false, true]).getD (4 * k) false = false := by
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_ofFn]
  have hsub : 4 * k - (k + k + k + k) = 0 := by omega
  rw [hsub]; rfl

def buildGates (k : ℕ) (el : List (Fin k × Fin k)) : List Gate :=
  let b := 4 * k + 2
  let m := el.length
  let gA : List Gate := List.ofFn fun i : Fin k => ⟨GateOp.and, [i.val, k + i.val]⟩
  let gD : List Gate := List.ofFn fun i : Fin k => ⟨GateOp.and, [2 * k + i.val, 3 * k + i.val]⟩
  let gAnyA : List Gate := List.ofFn fun i : Fin k =>
    ⟨GateOp.or, [if i.val = 0 then 4 * k else b + 2 * k + i.val - 1, b + i.val]⟩
  let gAnyD : List Gate := List.ofFn fun i : Fin k =>
    ⟨GateOp.or, [if i.val = 0 then 4 * k else b + 3 * k + i.val - 1, b + k + i.val]⟩
  let gOut : List Gate := [⟨GateOp.or, [b + 3 * k - 1, b + 4 * k - 1]⟩]
  let gEdge : List Gate := List.ofFn fun r : Fin m =>
    ⟨GateOp.and, [b + k + (el[r]).1.val, b + k + (el[r]).2.val]⟩
  let gAnyE : List Gate := List.ofFn fun r : Fin m =>
    ⟨GateOp.or, [if r.val = 0 then 4 * k else b + 4 * k + 1 + m + r.val - 1, b + 4 * k + 1 + r.val]⟩
  let wHasE : ℕ := if m = 0 then 4 * k else b + 4 * k + 2 * m
  let gKill : List Gate := [⟨GateOp.and, [b + 3 * k - 1, wHasE]⟩]
  let gAllow : List Gate := [⟨GateOp.not, [b + 4 * k + 2 * m + 1]⟩]
  let gData : List Gate := List.ofFn fun i : Fin k =>
    ⟨GateOp.and, [b + k + i.val, b + 4 * k + 2 * m + 2]⟩
  gA ++ gD ++ gAnyA ++ gAnyD ++ gOut ++ gEdge ++ gAnyE ++ gKill ++ gAllow ++ gData

lemma buildGates_length (k : ℕ) (el : List (Fin k × Fin k)) :
    (buildGates k el).length = 5 * k + 2 * el.length + 3 := by
  simp only [buildGates, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  omega

lemma buildGates_fanInTwo (k : ℕ) (el : List (Fin k × Fin k)) :
    FanInTwo ⟨buildGates k el, 4 * k + 2 + 4 * k⟩ := by
  intro g hg
  simp only [buildGates, List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with (((((((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl) | ⟨r, rfl⟩) | ⟨r, rfl⟩) | rfl) | rfl) | ⟨i, rfl⟩) <;>
    simp

lemma buildGates_notCount (k : ℕ) (el : List (Fin k × Fin k)) :
    notCount ⟨buildGates k el, 4 * k + 2 + 4 * k⟩ ≤ 1 := by
  unfold notCount
  simp only [buildGates, List.filter_append, List.length_append]
  have hnil : ∀ {n : ℕ} (p : Gate → Bool) (f : Fin n → Gate), (∀ i, p (f i) = false) →
      ((List.ofFn f).filter p).length = 0 := by
    intro n p f hf
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro g hg
    rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩
    simp [hf i]
  rw [hnil _ _ (fun _ => by simp), hnil _ _ (fun _ => by simp), hnil _ _ (fun _ => by simp),
      hnil _ _ (fun _ => by simp), hnil _ _ (fun _ => by simp), hnil _ _ (fun _ => by simp),
      hnil _ _ (fun _ => by simp)]
  simp

lemma buildGates_getD_A (k : ℕ) (el : List (Fin k × Fin k)) (i : Fin k) :
    (buildGates k el).getD i.val ⟨GateOp.or, []⟩ = ⟨GateOp.and, [i.val, k + i.val]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_left _ _ _ _ (by simp [i.isLt]), getD_ofFn _ _ _ i.isLt]

lemma buildGates_getD_D (k : ℕ) (el : List (Fin k × Fin k)) (i : Fin k) :
    (buildGates k el).getD (k + i.val) ⟨GateOp.or, []⟩ = ⟨GateOp.and, [2 * k + i.val, 3 * k + i.val]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [getD_append_left _ _ _ _ (by simp [i.isLt]), getD_ofFn _ _ _ i.isLt]

lemma buildGates_getD_AnyA (k : ℕ) (el : List (Fin k × Fin k)) (i : Fin k) :
    (buildGates k el).getD (2 * k + i.val) ⟨GateOp.or, []⟩ =
      ⟨GateOp.or, [if i.val = 0 then 4 * k else 4 * k + 2 + 2 * k + i.val - 1, 4 * k + 2 + i.val]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn]
  have hsub : 2 * k + i.val - k - k = i.val := by omega
  rw [hsub, getD_append_left _ _ _ _ (by simp [i.isLt]), getD_ofFn _ _ _ i.isLt]

lemma buildGates_getD_AnyD (k : ℕ) (el : List (Fin k × Fin k)) (i : Fin k) :
    (buildGates k el).getD (3 * k + i.val) ⟨GateOp.or, []⟩ =
      ⟨GateOp.or, [if i.val = 0 then 4 * k else 4 * k + 2 + 3 * k + i.val - 1, 4 * k + 2 + k + i.val]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn]
  have hsub : 3 * k + i.val - k - k - k = i.val := by omega
  rw [hsub, getD_append_left _ _ _ _ (by simp [i.isLt]), getD_ofFn _ _ _ i.isLt]

lemma buildGates_getD_Out (k : ℕ) (el : List (Fin k × Fin k)) :
    (buildGates k el).getD (4 * k) ⟨GateOp.or, []⟩ =
      ⟨GateOp.or, [4 * k + 2 + 3 * k - 1, 4 * k + 2 + 4 * k - 1]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  have hsub : 4 * k - k - k - k - k = 0 := by omega
  rw [hsub]; rfl

lemma buildGates_getD_Edge (k : ℕ) (el : List (Fin k × Fin k)) (r : Fin el.length) :
    (buildGates k el).getD (4 * k + 1 + r.val) ⟨GateOp.or, []⟩ =
      ⟨GateOp.and, [4 * k + 2 + k + (el[r]).1.val, 4 * k + 2 + k + (el[r]).2.val]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_cons, List.length_nil]
  have hsub : 4 * k + 1 + r.val - k - k - k - k - (0 + 1) = r.val := by omega
  rw [hsub, getD_append_left _ _ _ _ (by simp [r.isLt]), getD_ofFn _ _ _ r.isLt]

lemma buildGates_getD_AnyE (k : ℕ) (el : List (Fin k × Fin k)) (r : Fin el.length) :
    (buildGates k el).getD (4 * k + 1 + el.length + r.val) ⟨GateOp.or, []⟩ =
      ⟨GateOp.or, [if r.val = 0 then 4 * k else 4 * k + 2 + 4 * k + 1 + el.length + r.val - 1,
        4 * k + 2 + 4 * k + 1 + r.val]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_cons, List.length_nil]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  have hsub : 4 * k + 1 + el.length + r.val - k - k - k - k - (0 + 1) - el.length = r.val := by omega
  rw [hsub, getD_append_left _ _ _ _ (by simp [r.isLt]), getD_ofFn _ _ _ r.isLt]

lemma buildGates_getD_Kill (k : ℕ) (el : List (Fin k × Fin k)) :
    (buildGates k el).getD (4 * k + 2 * el.length + 1) ⟨GateOp.or, []⟩ =
      ⟨GateOp.and, [4 * k + 2 + 3 * k - 1, if el.length = 0 then 4 * k else 4 * k + 2 + 4 * k + 2 * el.length]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_cons, List.length_nil]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  have hsub : 4 * k + 2 * el.length + 1 - k - k - k - k - (0 + 1) - el.length - el.length = 0 := by omega
  rw [hsub]; rfl

lemma buildGates_getD_Allow (k : ℕ) (el : List (Fin k × Fin k)) :
    (buildGates k el).getD (4 * k + 2 * el.length + 2) ⟨GateOp.or, []⟩ =
      ⟨GateOp.not, [4 * k + 2 + 4 * k + 2 * el.length + 1]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_cons, List.length_nil]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_cons, List.length_nil]
  have hsub : 4 * k + 2 * el.length + 2 - k - k - k - k - (0 + 1) - el.length - el.length - (0 + 1) = 0 := by omega
  rw [hsub]; rfl

lemma buildGates_getD_Data (k : ℕ) (el : List (Fin k × Fin k)) (i : Fin k) :
    (buildGates k el).getD (4 * k + 2 * el.length + 3 + i.val) ⟨GateOp.or, []⟩ =
      ⟨GateOp.and, [4 * k + 2 + k + i.val, 4 * k + 2 + 4 * k + 2 * el.length + 2]⟩ := by
  unfold buildGates
  simp only [List.append_assoc]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_cons, List.length_nil]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_ofFn]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_cons, List.length_nil]
  rw [getD_append_right _ _ _ _ (by simp; omega)]; simp only [List.length_cons, List.length_nil]
  have hsub : 4 * k + 2 * el.length + 3 + i.val - k - k - k - k - (0 + 1) - el.length - el.length - (0 + 1) - (0 + 1) = i.val := by omega
  rw [hsub, getD_ofFn _ _ _ i.isLt]

lemma buildGates_readsBack (k : ℕ) (hk : 1 ≤ k) (el : List (Fin k × Fin k)) :
    ReadsBack (4 * k + 2) ⟨buildGates k el, 4 * k + 2 + 4 * k⟩ := by
  intro j hj w hw
  rw [buildGates_length] at hj
  unfold gateAt at hw
  by_cases h1 : j < k
  · have := buildGates_getD_A k el ⟨j, h1⟩
    rw [this] at hw; simp at hw; rcases hw with rfl | rfl <;> omega
  · by_cases h2 : j < 2 * k
    · have := buildGates_getD_D k el ⟨j - k, by omega⟩
      rw [show k + (j - k) = j by omega] at this
      rw [this] at hw; simp at hw; rcases hw with rfl | rfl <;> omega
    · by_cases h3 : j < 3 * k
      · have := buildGates_getD_AnyA k el ⟨j - 2 * k, by omega⟩
        rw [show 2 * k + (j - 2 * k) = j by omega] at this
        rw [this] at hw; simp at hw; rcases hw with rfl | rfl
        · split_ifs <;> omega
        · omega
      · by_cases h4 : j < 4 * k
        · have := buildGates_getD_AnyD k el ⟨j - 3 * k, by omega⟩
          rw [show 3 * k + (j - 3 * k) = j by omega] at this
          rw [this] at hw; simp at hw; rcases hw with rfl | rfl
          · split_ifs <;> omega
          · omega
        · by_cases h5 : j = 4 * k
          · subst h5
            rw [buildGates_getD_Out k el] at hw; simp at hw; rcases hw with rfl | rfl <;> omega
          · by_cases h6 : j < 4 * k + 1 + el.length
            · have := buildGates_getD_Edge k el ⟨j - (4 * k + 1), by omega⟩
              rw [show 4 * k + 1 + (j - (4 * k + 1)) = j by omega] at this
              rw [this] at hw; simp at hw
              have hlt1 := (el[j - (4 * k + 1)]'(by omega)).1.isLt
              have hlt2 := (el[j - (4 * k + 1)]'(by omega)).2.isLt
              rcases hw with rfl | rfl <;> omega
            · by_cases h7 : j < 4 * k + 1 + 2 * el.length
              · have := buildGates_getD_AnyE k el ⟨j - (4 * k + 1 + el.length), by omega⟩
                rw [show 4 * k + 1 + el.length + (j - (4 * k + 1 + el.length)) = j by omega] at this
                rw [this] at hw; simp at hw; rcases hw with rfl | rfl
                · split_ifs <;> omega
                · omega
              · by_cases h8 : j = 4 * k + 2 * el.length + 1
                · subst h8
                  rw [buildGates_getD_Kill k el] at hw; simp at hw; rcases hw with rfl | rfl
                  · omega
                  · split_ifs <;> omega
                · by_cases h9 : j = 4 * k + 2 * el.length + 2
                  · subst h9
                    rw [buildGates_getD_Allow k el] at hw; simp at hw; omega
                  · have := buildGates_getD_Data k el ⟨j - (4 * k + 2 * el.length + 3), by omega⟩
                    rw [show 4 * k + 2 * el.length + 3 + (j - (4 * k + 2 * el.length + 3)) = j by omega] at this
                    rw [this] at hw; simp at hw; rcases hw with rfl | rfl <;> omega

lemma main_proof (k : ℕ) (E : Finset (Fin k × Fin k)) (_hE : ∀ e ∈ E, e.1 < e.2) :
    let b := 4 * k + 2
    let bits := fun (s : Finset (Fin k)) => List.ofFn (fun i : Fin k => decide (i ∈ s))
    let z := fun a a' d d' => bits a ++ bits a' ++ bits d ++ bits d' ++ [false, true]
    let indep := fun (s : Finset (Fin k)) => ∀ e ∈ E, ¬ (e.1 ∈ s ∧ e.2 ∈ s)
    ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack b C ∧
      C.output < b + C.size ∧ notCount C ≤ 1 ∧ C.size ≤ 6 * k + 2 * E.card + 2 ∧
      ∃ anchor data : Fin k → Fin (b + C.size),
        let report := fun (tap : Fin k → Fin (b + C.size)) (x : List Bool) =>
          Finset.univ.filter (fun i => (C.wires x).getD (tap i).val false = true)
        (∀ a a' d d' : Finset (Fin k),
          let A := a ∩ a'
          let D := d ∩ d'
          let x := z a a' d d'
          (C.eval x = true ↔ A.Nonempty ∨ D.Nonempty) ∧
          report anchor x = A ∧
          ∀ i, i ∈ report data x ↔ i ∈ D ∧ (¬ A.Nonempty ∨ indep D)) ∧
        ∀ w : ℕ, (∀ a a' d d' : Finset (Fin k),
          let x := z a a' d d'
          (report anchor x).card + (report data x).card ≤ w) ↔
          ∀ s : Finset (Fin k), indep s → k + s.card ≤ w := by
  classical
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨⟨[], 0⟩, (by intro g hg; cases hg), (by intro j hj; cases hj), (by simp [Circuit.size]),
      (by simp [notCount]), (by simp [Circuit.size]), Fin.elim0, Fin.elim0, ?_, ?_⟩
    · intro a a' d d'
      refine ⟨?_, ?_, fun i => Fin.elim0 i⟩
      · have hA : a ∩ a' = ∅ := Finset.eq_empty_of_isEmpty _
        have hD : d ∩ d' = ∅ := Finset.eq_empty_of_isEmpty _
        simp [Circuit.eval, Circuit.wires, hA, hD, Finset.eq_empty_of_isEmpty]
      · exact Subsingleton.elim _ _
    · intro w
      constructor
      · intro h s _
        have hs : s = ∅ := Finset.eq_empty_of_isEmpty _
        have := h ∅ ∅ ∅ ∅
        simp [hs] at this ⊢
      · intro h a a' d d'
        have := h ∅ (fun e _ => Fin.elim0 e.1)
        simp at this ⊢
  · have hk : 1 ≤ k := by omega
    let el : List (Fin k × Fin k) := E.toList
    have hel_len : el.length = E.card := Finset.length_toList E
    let b := 4 * k + 2
    have hb : b = 4 * k + 2 := rfl
    let C : Circuit := ⟨buildGates k el, b + 4 * k⟩
    have hCsize : C.size = 5 * k + 2 * el.length + 3 := buildGates_length k el
    have hRB : ReadsBack b C := buildGates_readsBack k hk el
    let anchor : Fin k → Fin (b + C.size) := fun i => ⟨b + i.val, by have := i.isLt; omega⟩
    let data : Fin k → Fin (b + C.size) := fun i =>
      ⟨b + 4 * k + 2 * el.length + 3 + i.val, by have := i.isLt; omega⟩
    have hspec : ∀ a a' d d' : Finset (Fin k),
        let bits := fun (s : Finset (Fin k)) => List.ofFn (fun i : Fin k => decide (i ∈ s))
        let x := bits a ++ bits a' ++ bits d ++ bits d' ++ [false, true]
        let A := a ∩ a'
        let D := d ∩ d'
        let report := fun (tap : Fin k → Fin (b + C.size)) (x : List Bool) =>
          Finset.univ.filter (fun i => (C.wires x).getD (tap i).val false = true)
        (C.eval x = true ↔ A.Nonempty ∨ D.Nonempty) ∧
        report anchor x = A ∧
        ∀ i, i ∈ report data x ↔ i ∈ D ∧ (¬ A.Nonempty ∨ ∀ e ∈ E, ¬ (e.1 ∈ D ∧ e.2 ∈ D)) := by
      intro a a' d d'
      dsimp only
      set x := List.ofFn (fun i : Fin k => decide (i ∈ a)) ++
        List.ofFn (fun i : Fin k => decide (i ∈ a')) ++
        List.ofFn (fun i : Fin k => decide (i ∈ d)) ++
        List.ofFn (fun i : Fin k => decide (i ∈ d')) ++ [false, true]
      have hxlen : x.length = b := by simp [x, b]; omega
      have hRBx : ReadsBack x.length C := hxlen.symm ▸ hRB
      have hw_false : (C.wires x).getD (4 * k) false = false := by
        rw [wires_getD_input C x (4 * k) (by omega)]
        exact getD_z_false a a' d d'
      have hwA : ∀ i : Fin k, (C.wires x).getD (b + i.val) false = decide (i ∈ a ∩ a') := by
        intro i
        have hg := wires_getD_gate C x hRBx i.val (by change i.val < C.size; have := i.isLt; omega)
        rw [hxlen] at hg
        rw [hg]
        change (buildGates k el |>.getD i.val ⟨GateOp.or, []⟩).op.eval
          ((buildGates k el |>.getD i.val ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = _
        rw [buildGates_getD_A k el i]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        rw [wires_getD_input C x i.val (by have := i.isLt; omega),
            wires_getD_input C x (k + i.val) (by have := i.isLt; omega),
            getD_z_a a a' d d' i, getD_z_a' a a' d d' i]
        simp [Finset.mem_inter]
      have hwD : ∀ i : Fin k, (C.wires x).getD (b + k + i.val) false = decide (i ∈ d ∩ d') := by
        intro i
        have hg := wires_getD_gate C x hRBx (k + i.val) (by change k + i.val < C.size; have := i.isLt; omega)
        rw [hxlen, show b + (k + i.val) = b + k + i.val by omega] at hg
        rw [hg]
        change (buildGates k el |>.getD (k + i.val) ⟨GateOp.or, []⟩).op.eval
          ((buildGates k el |>.getD (k + i.val) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = _
        rw [buildGates_getD_D k el i]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        rw [wires_getD_input C x (2 * k + i.val) (by have := i.isLt; omega),
            wires_getD_input C x (3 * k + i.val) (by have := i.isLt; omega),
            getD_z_d a a' d d' i, getD_z_d' a a' d d' i]
        simp [Finset.mem_inter]
      have hwAnyA : ∀ r : ℕ, (hr : r < k) →
          ((C.wires x).getD (b + 2 * k + r) false = true ↔ ∃ j : Fin k, j.val ≤ r ∧ j ∈ a ∩ a') := by
        intro r
        induction r with
        | zero =>
          intro hr
          have hg := wires_getD_gate C x hRBx (2 * k + 0) (by change 2 * k + 0 < C.size; omega)
          rw [hxlen, show b + (2 * k + 0) = b + 2 * k + 0 by omega] at hg
          rw [hg]
          change (buildGates k el |>.getD (2 * k + 0) ⟨GateOp.or, []⟩).op.eval
            ((buildGates k el |>.getD (2 * k + 0) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
          rw [buildGates_getD_AnyA k el ⟨0, hr⟩]
          simp only [↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
            id_eq, Bool.or_false, hw_false, Bool.false_or]
          have h0 := hwA ⟨0, hr⟩
          rw [h0, decide_eq_true_eq]
          constructor
          · intro h; exact ⟨⟨0, hr⟩, le_rfl, h⟩
          · rintro ⟨j, hj, hmem⟩
            have : j = ⟨0, hr⟩ := Fin.ext (by dsimp; omega)
            rwa [← this]
        | succ r ih =>
          intro hr
          have hg := wires_getD_gate C x hRBx (2 * k + (r + 1)) (by change 2 * k + (r + 1) < C.size; omega)
          rw [hxlen, show b + (2 * k + (r + 1)) = b + 2 * k + (r + 1) by omega] at hg
          rw [hg]
          change (buildGates k el |>.getD (2 * k + (r + 1)) ⟨GateOp.or, []⟩).op.eval
            ((buildGates k el |>.getD (2 * k + (r + 1)) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
          rw [buildGates_getD_AnyA k el ⟨r + 1, hr⟩]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, GateOp.eval,
            List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true]
          rw [show 4 * k + 2 + 2 * k + (r + 1) - 1 = b + 2 * k + r by omega,
              ih (by omega), show 4 * k + 2 + (r + 1) = b + (⟨r + 1, hr⟩ : Fin k).val by dsimp,
              hwA ⟨r + 1, hr⟩, decide_eq_true_eq]
          constructor
          · rintro (⟨j, hj, hm⟩ | hm)
            · exact ⟨j, by omega, hm⟩
            · exact ⟨⟨r + 1, hr⟩, le_rfl, hm⟩
          · rintro ⟨j, hj, hm⟩
            by_cases hje : j.val = r + 1
            · right; have : j = ⟨r + 1, hr⟩ := Fin.ext hje; rwa [← this]
            · left; exact ⟨j, by omega, hm⟩
      have hwAnyA_top : (C.wires x).getD (b + 3 * k - 1) false = true ↔ (a ∩ a').Nonempty := by
        rw [show b + 3 * k - 1 = b + 2 * k + (k - 1) by omega, hwAnyA (k - 1) (by omega)]
        constructor
        · rintro ⟨j, _, hm⟩; exact ⟨j, hm⟩
        · rintro ⟨j, hm⟩; exact ⟨j, by have := j.isLt; omega, hm⟩
      have hwAnyD : ∀ r : ℕ, (hr : r < k) →
          ((C.wires x).getD (b + 3 * k + r) false = true ↔ ∃ j : Fin k, j.val ≤ r ∧ j ∈ d ∩ d') := by
        intro r
        induction r with
        | zero =>
          intro hr
          have hg := wires_getD_gate C x hRBx (3 * k + 0) (by change 3 * k + 0 < C.size; omega)
          rw [hxlen, show b + (3 * k + 0) = b + 3 * k + 0 by omega] at hg
          rw [hg]
          change (buildGates k el |>.getD (3 * k + 0) ⟨GateOp.or, []⟩).op.eval
            ((buildGates k el |>.getD (3 * k + 0) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
          rw [buildGates_getD_AnyD k el ⟨0, hr⟩]
          simp only [↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
            id_eq, Bool.or_false, hw_false, Bool.false_or]
          have h0 := hwD ⟨0, hr⟩
          rw [show 4 * k + 2 + k + 0 = b + k + (⟨0, hr⟩ : Fin k).val by dsimp, h0, decide_eq_true_eq]
          constructor
          · intro h; exact ⟨⟨0, hr⟩, le_rfl, h⟩
          · rintro ⟨j, hj, hmem⟩
            have : j = ⟨0, hr⟩ := Fin.ext (by dsimp; omega)
            rwa [← this]
        | succ r ih =>
          intro hr
          have hg := wires_getD_gate C x hRBx (3 * k + (r + 1)) (by change 3 * k + (r + 1) < C.size; omega)
          rw [hxlen, show b + (3 * k + (r + 1)) = b + 3 * k + (r + 1) by omega] at hg
          rw [hg]
          change (buildGates k el |>.getD (3 * k + (r + 1)) ⟨GateOp.or, []⟩).op.eval
            ((buildGates k el |>.getD (3 * k + (r + 1)) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
          rw [buildGates_getD_AnyD k el ⟨r + 1, hr⟩]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, GateOp.eval,
            List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true]
          rw [show 4 * k + 2 + 3 * k + (r + 1) - 1 = b + 3 * k + r by omega,
              ih (by omega), show 4 * k + 2 + k + (r + 1) = b + k + (⟨r + 1, hr⟩ : Fin k).val by dsimp,
              hwD ⟨r + 1, hr⟩, decide_eq_true_eq]
          constructor
          · rintro (⟨j, hj, hm⟩ | hm)
            · exact ⟨j, by omega, hm⟩
            · exact ⟨⟨r + 1, hr⟩, le_rfl, hm⟩
          · rintro ⟨j, hj, hm⟩
            by_cases hje : j.val = r + 1
            · right; have : j = ⟨r + 1, hr⟩ := Fin.ext hje; rwa [← this]
            · left; exact ⟨j, by omega, hm⟩
      have hwAnyD_top : (C.wires x).getD (b + 4 * k - 1) false = true ↔ (d ∩ d').Nonempty := by
        rw [show b + 4 * k - 1 = b + 3 * k + (k - 1) by omega, hwAnyD (k - 1) (by omega)]
        constructor
        · rintro ⟨j, _, hm⟩; exact ⟨j, hm⟩
        · rintro ⟨j, hm⟩; exact ⟨j, by have := j.isLt; omega, hm⟩
      have hwOut : C.eval x = true ↔ (a ∩ a').Nonempty ∨ (d ∩ d').Nonempty := by
        unfold Circuit.eval
        change (C.wires x).getD (b + 4 * k) false = true ↔ _
        have hg := wires_getD_gate C x hRBx (4 * k) (by change 4 * k < C.size; omega)
        rw [hxlen] at hg
        rw [hg]
        change (buildGates k el |>.getD (4 * k) ⟨GateOp.or, []⟩).op.eval
          ((buildGates k el |>.getD (4 * k) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
        rw [buildGates_getD_Out k el]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, Bool.or_eq_true]
        rw [show 4 * k + 2 + 3 * k - 1 = b + 3 * k - 1 by omega,
            show 4 * k + 2 + 4 * k - 1 = b + 4 * k - 1 by omega, hwAnyA_top, hwAnyD_top]
      have hwEdge : ∀ r : Fin el.length,
          ((C.wires x).getD (b + 4 * k + 1 + r.val) false = true ↔
            (el[r]).1 ∈ d ∩ d' ∧ (el[r]).2 ∈ d ∩ d') := by
        intro r
        have hg := wires_getD_gate C x hRBx (4 * k + 1 + r.val) (by change 4 * k + 1 + r.val < C.size; have := r.isLt; omega)
        rw [hxlen, show b + (4 * k + 1 + r.val) = b + 4 * k + 1 + r.val by omega] at hg
        rw [hg]
        change (buildGates k el |>.getD (4 * k + 1 + r.val) ⟨GateOp.or, []⟩).op.eval
          ((buildGates k el |>.getD (4 * k + 1 + r.val) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
        rw [buildGates_getD_Edge k el r]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          id_eq, Bool.and_true, Bool.and_eq_true]
        rw [show 4 * k + 2 + k + (el[r]).1.val = b + k + (el[r]).1.val by omega,
            show 4 * k + 2 + k + (el[r]).2.val = b + k + (el[r]).2.val by omega,
            hwD (el[r]).1, hwD (el[r]).2, decide_eq_true_eq, decide_eq_true_eq]
      have hwAnyE : ∀ r : ℕ, (hr : r < el.length) →
          ((C.wires x).getD (b + 4 * k + 1 + el.length + r) false = true ↔
            ∃ s : Fin el.length, s.val ≤ r ∧ (el[s]).1 ∈ d ∩ d' ∧ (el[s]).2 ∈ d ∩ d') := by
        intro r
        induction r with
        | zero =>
          intro hr
          have hg := wires_getD_gate C x hRBx (4 * k + 1 + el.length + 0)
            (by change 4 * k + 1 + el.length + 0 < C.size; omega)
          rw [hxlen, show b + (4 * k + 1 + el.length + 0) = b + 4 * k + 1 + el.length + 0 by omega] at hg
          rw [hg]
          change (buildGates k el |>.getD (4 * k + 1 + el.length + 0) ⟨GateOp.or, []⟩).op.eval
            ((buildGates k el |>.getD (4 * k + 1 + el.length + 0) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
          rw [buildGates_getD_AnyE k el ⟨0, hr⟩]
          simp only [↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
            id_eq, Bool.or_false, hw_false, Bool.false_or]
          rw [show 4 * k + 2 + 4 * k + 1 + 0 = b + 4 * k + 1 + (⟨0, hr⟩ : Fin el.length).val by dsimp,
              hwEdge ⟨0, hr⟩]
          constructor
          · intro h; exact ⟨⟨0, hr⟩, le_rfl, h⟩
          · rintro ⟨s, hs, h1, h2⟩
            have : s = ⟨0, hr⟩ := Fin.ext (by dsimp; omega)
            rw [← this]; exact ⟨h1, h2⟩
        | succ r ih =>
          intro hr
          have hg := wires_getD_gate C x hRBx (4 * k + 1 + el.length + (r + 1))
            (by change 4 * k + 1 + el.length + (r + 1) < C.size; omega)
          rw [hxlen, show b + (4 * k + 1 + el.length + (r + 1)) = b + 4 * k + 1 + el.length + (r + 1) by omega] at hg
          rw [hg]
          change (buildGates k el |>.getD (4 * k + 1 + el.length + (r + 1)) ⟨GateOp.or, []⟩).op.eval
            ((buildGates k el |>.getD (4 * k + 1 + el.length + (r + 1)) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
          rw [buildGates_getD_AnyE k el ⟨r + 1, hr⟩]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, GateOp.eval,
            List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true]
          rw [show 4 * k + 2 + 4 * k + 1 + el.length + (r + 1) - 1 = b + 4 * k + 1 + el.length + r by omega,
              ih (by omega), show 4 * k + 2 + 4 * k + 1 + (r + 1) = b + 4 * k + 1 + (⟨r + 1, hr⟩ : Fin el.length).val by dsimp,
              hwEdge ⟨r + 1, hr⟩]
          constructor
          · rintro (⟨s, hs, h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨s, by omega, h1, h2⟩
            · exact ⟨⟨r + 1, hr⟩, le_rfl, h1, h2⟩
          · rintro ⟨s, hs, h1, h2⟩
            by_cases hse : s.val = r + 1
            · right; have : s = ⟨r + 1, hr⟩ := Fin.ext hse; rw [← this]; exact ⟨h1, h2⟩
            · left; exact ⟨s, by omega, h1, h2⟩
      have hwHasE : (C.wires x).getD (if el.length = 0 then 4 * k else b + 4 * k + 2 * el.length) false = true ↔
          ∃ e ∈ E, e.1 ∈ d ∩ d' ∧ e.2 ∈ d ∩ d' := by
        by_cases hm : el.length = 0
        · simp only [hm, ↓reduceIte, hw_false, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro e he
          have hmem : e ∈ el := Finset.mem_toList.mpr he
          have hnil : el = [] := List.eq_nil_of_length_eq_zero hm
          rw [hnil] at hmem
          cases hmem
        · simp only [hm, ↓reduceIte]
          rw [show b + 4 * k + 2 * el.length = b + 4 * k + 1 + el.length + (el.length - 1) by omega,
              hwAnyE (el.length - 1) (by omega)]
          constructor
          · rintro ⟨s, _, h1, h2⟩
            exact ⟨el[s], Finset.mem_toList.mp (List.getElem_mem s.isLt), h1, h2⟩
          · rintro ⟨e, he, h1, h2⟩
            have hmem : e ∈ el := Finset.mem_toList.mpr he
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
            exact ⟨⟨idx, hidx⟩, by omega, h1, h2⟩
      have hwKill : (C.wires x).getD (b + 4 * k + 2 * el.length + 1) false = true ↔
          (a ∩ a').Nonempty ∧ ∃ e ∈ E, e.1 ∈ d ∩ d' ∧ e.2 ∈ d ∩ d' := by
        have hg := wires_getD_gate C x hRBx (4 * k + 2 * el.length + 1)
          (by change 4 * k + 2 * el.length + 1 < C.size; omega)
        rw [hxlen, show b + (4 * k + 2 * el.length + 1) = b + 4 * k + 2 * el.length + 1 by omega] at hg
        rw [hg]
        change (buildGates k el |>.getD (4 * k + 2 * el.length + 1) ⟨GateOp.or, []⟩).op.eval
          ((buildGates k el |>.getD (4 * k + 2 * el.length + 1) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
        rw [buildGates_getD_Kill k el]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          id_eq, Bool.and_true, Bool.and_eq_true]
        rw [show 4 * k + 2 + 3 * k - 1 = b + 3 * k - 1 by omega, hwAnyA_top]
        have heq : (if el.length = 0 then 4 * k else 4 * k + 2 + 4 * k + 2 * el.length) =
            (if el.length = 0 then 4 * k else b + 4 * k + 2 * el.length) := by rfl
        rw [heq, hwHasE]
      have hwAllow : (C.wires x).getD (b + 4 * k + 2 * el.length + 2) false = true ↔
          (¬ (a ∩ a').Nonempty ∨ ∀ e ∈ E, ¬ (e.1 ∈ d ∩ d' ∧ e.2 ∈ d ∩ d')) := by
        have hg := wires_getD_gate C x hRBx (4 * k + 2 * el.length + 2)
          (by change 4 * k + 2 * el.length + 2 < C.size; omega)
        rw [hxlen, show b + (4 * k + 2 * el.length + 2) = b + 4 * k + 2 * el.length + 2 by omega] at hg
        rw [hg]
        change (buildGates k el |>.getD (4 * k + 2 * el.length + 2) ⟨GateOp.or, []⟩).op.eval
          ((buildGates k el |>.getD (4 * k + 2 * el.length + 2) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
        rw [buildGates_getD_Allow k el]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, Bool.not_eq_true']
        rw [show 4 * k + 2 + 4 * k + 2 * el.length + 1 = b + 4 * k + 2 * el.length + 1 by omega]
        constructor
        · intro h
          by_cases hA : (a ∩ a').Nonempty
          · right; intro e he h12
            have ht := hwKill.mpr ⟨hA, e, he, h12⟩
            rw [h] at ht; cases ht
          · left; exact hA
        · intro h
          cases hk_val : (C.wires x).getD (b + 4 * k + 2 * el.length + 1) false
          · rfl
          · obtain ⟨hA, e, he, h12⟩ := hwKill.mp hk_val
            rcases h with hnoA | hind
            · exact absurd hA hnoA
            · exact absurd h12 (hind e he)
      refine ⟨hwOut, ?_, ?_⟩
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, anchor]
        rw [hwA i, decide_eq_true_eq]
      · intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, data]
        have hg := wires_getD_gate C x hRBx (4 * k + 2 * el.length + 3 + i.val)
          (by change 4 * k + 2 * el.length + 3 + i.val < C.size; have := i.isLt; omega)
        rw [hxlen, show b + (4 * k + 2 * el.length + 3 + i.val) = b + 4 * k + 2 * el.length + 3 + i.val by omega] at hg
        rw [hg]
        change (buildGates k el |>.getD (4 * k + 2 * el.length + 3 + i.val) ⟨GateOp.or, []⟩).op.eval
          ((buildGates k el |>.getD (4 * k + 2 * el.length + 3 + i.val) ⟨GateOp.or, []⟩).inputs.map fun w => (C.wires x).getD w false) = true ↔ _
        rw [buildGates_getD_Data k el i]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          id_eq, Bool.and_true, Bool.and_eq_true]
        rw [show 4 * k + 2 + k + i.val = b + k + i.val by omega,
            show 4 * k + 2 + 4 * k + 2 * el.length + 2 = b + 4 * k + 2 * el.length + 2 by omega,
            hwD i, decide_eq_true_eq, hwAllow]
    refine ⟨C, buildGates_fanInTwo k el, hRB, by change b + 4 * k < b + C.size; omega,
      buildGates_notCount k el, by omega, anchor, data, hspec, ?_⟩
    intro w
    constructor
    · intro h s hs
      have h1 := h Finset.univ Finset.univ s s
      obtain ⟨_, hanc, hdat⟩ := hspec Finset.univ Finset.univ s s
      dsimp only at hanc hdat h1
      have hdat_eq : Finset.univ.filter (fun i => (C.wires (List.ofFn (fun i : Fin k => decide (i ∈ (Finset.univ : Finset (Fin k)))) ++
          List.ofFn (fun i : Fin k => decide (i ∈ (Finset.univ : Finset (Fin k)))) ++
          List.ofFn (fun i : Fin k => decide (i ∈ s)) ++
          List.ofFn (fun i : Fin k => decide (i ∈ s)) ++ [false, true])).getD (data i).val false = true) = s := by
        ext i; rw [hdat i]; simp only [Finset.inter_self, and_iff_left_iff_imp]; intro _; right; exact hs
      rw [hanc, hdat_eq] at h1
      simpa using h1
    · intro h a a' d d'
      obtain ⟨_, hanc, hdat⟩ := hspec a a' d d'
      dsimp only at hanc hdat ⊢
      set x := List.ofFn (fun i : Fin k => decide (i ∈ a)) ++
        List.ofFn (fun i : Fin k => decide (i ∈ a')) ++
        List.ofFn (fun i : Fin k => decide (i ∈ d)) ++
        List.ofFn (fun i : Fin k => decide (i ∈ d')) ++ [false, true]
      rw [hanc]
      change (a ∩ a').card + (Finset.univ.filter (fun i => (C.wires x).getD (data i).val false = true)).card ≤ w
      have hA_le : (a ∩ a').card ≤ k := by
        calc (a ∩ a').card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      have hD_le : (d ∩ d').card ≤ k := by
        calc (d ∩ d').card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      have hind0 : ∀ e ∈ E, ¬ (e.1 ∈ (∅ : Finset (Fin k)) ∧ e.2 ∈ (∅ : Finset (Fin k))) := by simp
      have hw0 : k ≤ w := by simpa using h ∅ hind0
      by_cases hA : (a ∩ a').Nonempty
      · by_cases hDind : ∀ e ∈ E, ¬ (e.1 ∈ d ∩ d' ∧ e.2 ∈ d ∩ d')
        · have hdat_le : (Finset.univ.filter (fun i => (C.wires x).getD (data i).val false = true)).card ≤ (d ∩ d').card := by
            apply Finset.card_le_card
            intro i hi; exact ((hdat i).mp hi).1
          have hwD := h (d ∩ d') hDind
          omega
        · have hdat_empty : Finset.univ.filter (fun i => (C.wires x).getD (data i).val false = true) = ∅ := by
            ext i; simp only [Finset.notMem_empty, iff_false]
            intro hi; rcases ((hdat i).mp hi).2 with hnoA | hind
            · exact hnoA hA
            · exact hDind hind
          rw [hdat_empty, Finset.card_empty]
          omega
      · have hA_empty : a ∩ a' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        have hdat_le : (Finset.univ.filter (fun i => (C.wires x).getD (data i).val false = true)).card ≤ (d ∩ d').card := by
          apply Finset.card_le_card
          intro i hi; exact ((hdat i).mp hi).1
        rw [hA_empty, Finset.card_empty]
        omega

end PEqualNP.Outside.L_lib_2339_aux

theorem PEqualNP.Outside.L_lib_2339 : (
  ∀ (k : Nat) (E : Finset (Fin k × Fin k)), (∀ e ∈ E, e.1 < e.2) →
    let b := 4*k+2
    let bits := fun (s : Finset (Fin k)) => List.ofFn (fun i : Fin k => decide (i ∈ s))
    let z := fun a a' d d' => bits a ++ bits a' ++ bits d ++ bits d' ++ [false,true]
    let indep := fun (s : Finset (Fin k)) => ∀ e ∈ E, ¬(e.1 ∈ s ∧ e.2 ∈ s)
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
      C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 6*k+2*E.card+2 ∧
      ∃ anchor data : Fin k → Fin (b+C.size),
        let report := fun (tap : Fin k → Fin (b+C.size)) (x : List Bool) =>
          Finset.univ.filter (fun i => (C.wires x).getD (tap i).val false = true)
        (∀ a a' d d' : Finset (Fin k),
          let A := a ∩ a'
          let D := d ∩ d'
          let x := z a a' d d'
          (C.eval x = true ↔ A.Nonempty ∨ D.Nonempty) ∧
          report anchor x = A ∧
          ∀ i, i ∈ report data x ↔ i ∈ D ∧ (¬A.Nonempty ∨ indep D)) ∧
        ∀ w : Nat, (∀ a a' d d' : Finset (Fin k),
          let x := z a a' d d'
          (report anchor x).card + (report data x).card ≤ w) ↔
          ∀ s : Finset (Fin k), indep s → k+s.card ≤ w
  ) := by
  exact PEqualNP.Outside.L_lib_2339_aux.main_proof
