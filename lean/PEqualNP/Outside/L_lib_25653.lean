import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25653_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

noncomputable section
open Classical

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWires x := rfl

lemma foldl_stepWires_length (gs : List Gate) :
    ∀ x : List Bool, (gs.foldl stepWires x).length = x.length + gs.length := by
  induction gs with
  | nil =>
    intro x
    simp
  | cons g gs ih =>
    intro x
    simp only [List.foldl_cons, ih, stepWires, List.length_append, List.length_cons,
      List.length_nil]
    omega

lemma foldl_stepWires_getD_lt (gs : List Gate) :
    ∀ (x : List Bool) (v : Nat), v < x.length →
      (gs.foldl stepWires x).getD v false = x.getD v false := by
  induction gs with
  | nil =>
    intro x v _
    rfl
  | cons g gs ih =>
    intro x v hv
    simp only [List.foldl_cons]
    have hv' : v < (stepWires x g).length := by
      simp only [stepWires, List.length_append, List.length_singleton]
      omega
    rw [ih (stepWires x g) v hv']
    simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  foldl_stepWires_length C.gates x

lemma wires_getD_lt (C : Circuit) (x : List Bool) (v : Nat) (hv : v < x.length) :
    (C.wires x).getD v false = x.getD v false :=
  foldl_stepWires_getD_lt C.gates x v hv

lemma wires_getD_ge (C : Circuit) (x : List Bool) (v : Nat) (hv : x.length + C.size ≤ v) :
    (C.wires x).getD v false = false := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : (C.wires x).length ≤ v := by rw [wires_length]; exact hv
  rw [List.getElem?_eq_none hlen]
  rfl

lemma wires_getD_gate (C : Circuit) (x : List Bool) (p : Nat) (hp : p < C.gates.length) :
    (C.wires x).getD (x.length + p) false =
      (C.gates[p]).op.eval ((C.gates[p]).inputs.map (fun v =>
        if v < x.length + p then (C.wires x).getD v false else false)) := by
  have hsplit : C.gates = C.gates.take p ++ (C.gates[p] :: C.gates.drop (p + 1)) := by
    have h1 := (List.take_append_drop p C.gates).symm
    have h2 : C.gates.drop p = C.gates[p] :: C.gates.drop (p + 1) :=
      List.drop_eq_getElem_cons hp
    rw [h2] at h1
    exact h1
  set gs₁ := C.gates.take p
  set g := C.gates[p]
  set gs₂ := C.gates.drop (p + 1)
  set w₁ := gs₁.foldl stepWires x
  have hw₁_len : w₁.length = x.length + p := by
    rw [foldl_stepWires_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)]
  have hwires : C.wires x = gs₂.foldl stepWires (stepWires w₁ g) := by
    rw [wires_eq_foldl, hsplit, List.foldl_append, List.foldl_cons]
  have hlt_step : x.length + p < (stepWires w₁ g).length := by
    simp only [stepWires, List.length_append, List.length_singleton, hw₁_len]
    omega
  rw [hwires, foldl_stepWires_getD_lt gs₂ (stepWires w₁ g) (x.length + p) hlt_step]
  have hlast : (stepWires w₁ g).getD (x.length + p) false =
      g.op.eval (g.inputs.map (fun v => w₁.getD v false)) := by
    simp only [stepWires, List.getD_eq_getElem?_getD, ← hw₁_len,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]
  rw [hlast]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases hv : v < x.length + p
  · simp only [hv, ↓reduceIte]
    have hpref : (gs₂.foldl stepWires (stepWires w₁ g)).getD v false = w₁.getD v false := by
      have hv1 : v < w₁.length := by rw [hw₁_len]; exact hv
      have hv2 : v < (stepWires w₁ g).length := by
        simp only [stepWires, List.length_append, List.length_singleton]
        omega
      rw [foldl_stepWires_getD_lt gs₂ (stepWires w₁ g) v hv2]
      simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hv1]
    rw [hpref]
  · simp only [hv, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hw₁_len]; omega)]
    rfl

def IsOr2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2

def unitVec (k : Nat) (i : Fin (2 * k)) : List Bool :=
  List.ofFn (fun h : Fin (2 * k) => decide (h = i))

lemma unitVec_length (k : Nat) (i : Fin (2 * k)) : (unitVec k i).length = 2 * k := by
  simp [unitVec]

def supp (k : Nat) (C : Circuit) (w : Nat) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun i : Fin (2 * k) => (C.wires (unitVec k i)).getD w false = true)

lemma mem_supp_iff (k : Nat) (C : Circuit) (w : Nat) (i : Fin (2 * k)) :
    i ∈ supp k C w ↔ (C.wires (unitVec k i)).getD w false = true := by
  simp [supp]

lemma supp_input (k : Nat) (C : Circuit) (w : Nat) (hw : w < 2 * k) :
    supp k C w = {⟨w, hw⟩} := by
  ext i
  rw [mem_supp_iff, Finset.mem_singleton]
  have hlen : w < (unitVec k i).length := by rw [unitVec_length]; exact hw
  rw [wires_getD_lt C (unitVec k i) w hlen]
  simp only [unitVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, ↓reduceDIte,
    Option.getD_some, decide_eq_true_eq]
  constructor
  · intro h; exact h.symm
  · intro h; exact h.symm

lemma supp_ge (k : Nat) (C : Circuit) (w : Nat) (hw : 2 * k + C.size ≤ w) :
    supp k C w = ∅ := by
  ext i
  simp only [mem_supp_iff, Finset.notMem_empty, iff_false]
  have hlen : (unitVec k i).length + C.size ≤ w := by rw [unitVec_length]; exact hw
  rw [wires_getD_ge C (unitVec k i) w hlen]
  decide

lemma mem_supp_gate_or (k : Nat) (C : Circuit) (hC : IsOr2 C) (p : Nat) (hp : p < C.size)
    (i : Fin (2 * k)) :
    i ∈ supp k C (2 * k + p) ↔
      ∃ v ∈ (C.gates[p]).inputs, v < 2 * k + p ∧ i ∈ supp k C v := by
  rw [mem_supp_iff]
  have hlen : (unitVec k i).length = 2 * k := unitVec_length k i
  have hgate := wires_getD_gate C (unitVec k i) p hp
  rw [hlen] at hgate
  rw [hgate]
  have hop : (C.gates[p]).op = GateOp.or := (hC (C.gates[p]) (List.getElem_mem hp)).1
  rw [hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨v, hv_mem, hv_val⟩
    by_cases hv_lt : v < 2 * k + p
    · simp only [hv_lt, ↓reduceIte] at hv_val
      exact ⟨v, hv_mem, hv_lt, (mem_supp_iff k C v i).mpr hv_val⟩
    · simp only [hv_lt, ↓reduceIte] at hv_val
      exact absurd hv_val (by decide)
  · rintro ⟨v, hv_mem, hv_lt, hv_supp⟩
    refine ⟨v, hv_mem, ?_⟩
    simp only [hv_lt, ↓reduceIte]
    exact (mem_supp_iff k C v i).mp hv_supp

lemma supp_gate_cases (k : Nat) (C : Circuit) (hC : IsOr2 C) (p : Nat) (hp : p < C.size) :
    supp k C (2 * k + p) = ∅ ∨
    (∃ v < 2 * k + p, supp k C (2 * k + p) = supp k C v) ∨
    (∃ v₁ < 2 * k + p, ∃ v₂ < 2 * k + p, supp k C (2 * k + p) = supp k C v₁ ∪ supp k C v₂) := by
  have hlen : (C.gates[p]).inputs.length ≤ 2 := (hC (C.gates[p]) (List.getElem_mem hp)).2
  cases hinp : (C.gates[p]).inputs with
  | nil =>
    left
    ext i
    rw [mem_supp_gate_or k C hC p hp i, hinp]
    simp
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases ha : a < 2 * k + p
      · right; left
        refine ⟨a, ha, ?_⟩
        ext i
        rw [mem_supp_gate_or k C hC p hp i, hinp]
        simp [ha]
      · left
        ext i
        rw [mem_supp_gate_or k C hC p hp i, hinp]
        simp [ha]
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        by_cases ha : a < 2 * k + p <;> by_cases hb : b < 2 * k + p
        · right; right
          refine ⟨a, ha, b, hb, ?_⟩
          ext i
          rw [mem_supp_gate_or k C hC p hp i, hinp]
          simp [ha, hb]
        · right; left
          refine ⟨a, ha, ?_⟩
          ext i
          rw [mem_supp_gate_or k C hC p hp i, hinp]
          simp [ha, hb]
        · right; left
          refine ⟨b, hb, ?_⟩
          ext i
          rw [mem_supp_gate_or k C hC p hp i, hinp]
          simp [ha, hb]
        · left
          ext i
          rw [mem_supp_gate_or k C hC p hp i, hinp]
          simp [ha, hb]
      | cons c rest3 =>
        rw [hinp] at hlen
        simp at hlen

def word (k : Nat) (x : Fin (2 ^ k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun i : Fin (2 * k) =>
    (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) = true)

def coord {k : Nat} (i : Fin (2 * k)) : Fin k :=
  ⟨i.val / 2, by omega⟩

def lit (k : Nat) (x : Fin (2 ^ k)) (j : Fin k) : Fin (2 * k) :=
  ⟨2 * j.val + if Nat.testBit x.val j.val then 1 else 0, by
    have := j.isLt
    split_ifs <;> omega⟩

lemma coord_lit (k : Nat) (x : Fin (2 ^ k)) (j : Fin k) :
    coord (lit k x j) = j := by
  apply Fin.ext
  simp only [coord, lit]
  split_ifs <;> omega

lemma lit_injective (k : Nat) (x : Fin (2 ^ k)) : Function.Injective (lit k x) := by
  intro j₁ j₂ h
  have := congrArg coord h
  rw [coord_lit, coord_lit] at this
  exact this

lemma lit_mem_word (k : Nat) (x : Fin (2 ^ k)) (j : Fin k) :
    lit k x j ∈ word k x := by
  simp only [word, Finset.mem_filter, Finset.mem_univ, true_and, lit]
  by_cases h : Nat.testBit x.val j.val = true
  · simp only [h, ↓reduceIte]
    have h1 : (2 * j.val + 1) / 2 = j.val := by omega
    have h2 : (2 * j.val + 1) % 2 = 1 := by omega
    simp [h1, h2, h]
  · have hf : Nat.testBit x.val j.val = false := Bool.eq_false_iff.mpr h
    simp only [h]
    have h1 : (2 * j.val + 0) / 2 = j.val := by omega
    have h2 : (2 * j.val + 0) % 2 = 0 := by omega
    simp [hf]

lemma mem_word_iff_eq_lit (k : Nat) (x : Fin (2 ^ k)) (i : Fin (2 * k)) :
    i ∈ word k x ↔ i = lit k x (coord i) := by
  constructor
  · intro hi
    simp only [word, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi
    apply Fin.ext
    simp only [lit, coord]
    by_cases hb : Nat.testBit x.val (i.val / 2) = true
    · rw [hb] at hi
      have hmod1 : i.val % 2 = 1 := by
        by_contra hne
        simp [hne] at hi
      simp only [hb, ↓reduceIte]
      omega
    · have hbf : Nat.testBit x.val (i.val / 2) = false := Bool.eq_false_iff.mpr hb
      rw [hbf] at hi
      have hmod : i.val % 2 ≠ 1 := by
        intro hm
        simp [hm] at hi
      have hmod0 : i.val % 2 = 0 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      omega
  · intro hi
    rw [hi]
    exact lit_mem_word k x (coord i)

lemma word_eq_image_lit (k : Nat) (x : Fin (2 ^ k)) :
    word k x = Finset.univ.image (lit k x) := by
  ext i
  rw [mem_word_iff_eq_lit, Finset.mem_image]
  constructor
  · intro hi
    exact ⟨coord i, Finset.mem_univ _, hi.symm⟩
  · rintro ⟨j, _, rfl⟩
    rw [coord_lit]

lemma card_word (k : Nat) (x : Fin (2 ^ k)) : (word k x).card = k := by
  rw [word_eq_image_lit, Finset.card_image_of_injective _ (lit_injective k x), Finset.card_univ,
    Fintype.card_fin]

lemma word_injective (k : Nat) : Function.Injective (word k) := by
  intro x y hxy
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · have hmem : lit k x ⟨j, hj⟩ ∈ word k y := by
      rw [← hxy]
      exact lit_mem_word k x ⟨j, hj⟩
    rw [mem_word_iff_eq_lit, coord_lit] at hmem
    have hval := congrArg Fin.val hmem
    simp only [lit] at hval
    cases hx : Nat.testBit x.val j <;> cases hy : Nat.testBit y.val j <;> simp [hx, hy] at hval ⊢
  · have hkj : k ≤ j := by omega
    have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hkj
    have hx := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hpow)
    have hy := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt hpow)
    rw [hx, hy]

lemma word_subset_eq {k : Nat} {x y : Fin (2 ^ k)} (h : word k x ⊆ word k y) : x = y := by
  apply word_injective k
  apply Finset.eq_of_subset_of_card_le h
  rw [card_word, card_word]

lemma supp_eq_word_iff (k : Nat) (C : Circuit) (w : Nat) (x : Fin (2 ^ k)) :
    supp k C w = word k x ↔
      ∀ i : Fin (2 * k), (C.wires (unitVec k i)).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) := by
  constructor
  · intro h i
    have hmem : i ∈ supp k C w ↔ i ∈ word k x := by rw [h]
    simp only [mem_supp_iff, word, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hb1 : (C.wires (unitVec k i)).getD w false <;>
      cases hb2 : (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) <;>
      simp_all
  · intro h
    ext i
    simp only [mem_supp_iff, word, Finset.mem_filter, Finset.mem_univ, true_and, h i]

lemma supp_eq_target_iff (k : Nat) (C : Circuit) (w : Nat) (T : Finset (Fin (2 * k))) :
    supp k C w = T ↔
      ∀ l : Fin (2 * k), (C.wires (unitVec k l)).getD w false = decide (l ∈ T) := by
  constructor
  · intro h l
    have hmem : l ∈ supp k C w ↔ l ∈ T := by rw [h]
    rw [mem_supp_iff] at hmem
    cases hb : (C.wires (unitVec k l)).getD w false <;> by_cases hl : l ∈ T <;> simp_all
  · intro h
    ext l
    rw [mem_supp_iff, h l]
    simp

lemma wire_of_supp_card_ge_two {k : Nat} {C : Circuit} {w : Nat}
    (hcard : 2 ≤ (supp k C w).card) :
    2 * k ≤ w ∧ w < 2 * k + C.size := by
  constructor
  · by_contra hlt
    push Not at hlt
    rw [supp_input k C w hlt, Finset.card_singleton] at hcard
    omega
  · by_contra hge
    push Not at hge
    rw [supp_ge k C w hge, Finset.card_empty] at hcard
    omega

lemma wire_of_supp_eq_word {k : Nat} (hk : 2 ≤ k) {C : Circuit} {w : Nat} {x : Fin (2 ^ k)}
    (hw : supp k C w = word k x) :
    2 * k ≤ w ∧ w < 2 * k + C.size :=
  wire_of_supp_card_ge_two (by rw [hw, card_word]; exact hk)

lemma coord_injOn_word (k : Nat) (x : Fin (2 ^ k)) :
    Set.InjOn (coord (k := k)) (word k x : Set (Fin (2 * k))) := by
  intro i₁ hi₁ i₂ hi₂ heq
  rw [Finset.mem_coe, mem_word_iff_eq_lit] at hi₁ hi₂
  rw [hi₁, hi₂, heq]

lemma card_image_coord_of_subset_word {k : Nat} {U : Finset (Fin (2 * k))} {x : Fin (2 ^ k)}
    (hU : U ⊆ word k x) : (U.image coord).card = U.card := by
  apply Finset.card_image_of_injOn
  intro i₁ hi₁ i₂ hi₂ heq
  exact coord_injOn_word k x (hU hi₁) (hU hi₂) heq

lemma testBit_eq_of_subset_word {k : Nat} {U : Finset (Fin (2 * k))} {x y : Fin (2 ^ k)}
    (hx : U ⊆ word k x) (hy : U ⊆ word k y) :
    ∀ j ∈ U.image coord, Nat.testBit y.val j.val = Nat.testBit x.val j.val := by
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨i, hiU, rfl⟩
  have hix := (mem_word_iff_eq_lit k x i).mp (hx hiU)
  have hiy := (mem_word_iff_eq_lit k y i).mp (hy hiU)
  have hval := congrArg Fin.val (hix.symm.trans hiy)
  simp only [lit, coord] at hval ⊢
  cases h1 : Nat.testBit x.val (i.val / 2) <;> cases h2 : Nat.testBit y.val (i.val / 2) <;>
    simp [h1, h2] at hval ⊢

lemma two_pow_le_size_of_dec {k : Nat} (hk : 2 ≤ k) {C : Circuit}
    (hdec : ∀ x : Fin (2 ^ k), ∃ w : Nat, supp k C w = word k x) :
    2 ^ k ≤ C.size := by
  have hex : ∀ x : Fin (2 ^ k), ∃ p : Fin C.size, supp k C (2 * k + p.val) = word k x := by
    intro x
    rcases hdec x with ⟨w, hw⟩
    have hbounds := wire_of_supp_eq_word hk hw
    refine ⟨⟨w - 2 * k, by omega⟩, ?_⟩
    simpa [Nat.add_sub_cancel' hbounds.1] using hw
  let phi : Fin (2 ^ k) → Fin C.size := fun x => Classical.choose (hex x)
  have hphi : ∀ x, supp k C (2 * k + (phi x).val) = word k x :=
    fun x => Classical.choose_spec (hex x)
  have hinj : Function.Injective phi := by
    intro x y h
    apply word_injective k
    rw [← hphi x, ← hphi y, h]
  have hcard := Fintype.card_le_of_injective phi hinj
  simpa only [Fintype.card_fin] using hcard

def ofBits : (k : Nat) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, f =>
    ⟨2 * (ofBits k (fun j => f j.succ)).val + if f 0 then 1 else 0, by
      have h := (ofBits k (fun j => f j.succ)).isLt
      rw [pow_succ']
      split_ifs <;> omega⟩

lemma testBit_ofBits : ∀ (k : Nat) (f : Fin k → Bool) (j : Fin k),
    Nat.testBit (ofBits k f).val j.val = f j
  | 0, _, j => Fin.elim0 j
  | k + 1, f, j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [ofBits, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp
    · simp only [ofBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : (2 * (ofBits k (fun i => f i.succ)).val + if f 0 then 1 else 0) / 2 =
          (ofBits k (fun i => f i.succ)).val := by
        split_ifs <;> omega
      rw [hdiv]
      exact testBit_ofBits k (fun i => f i.succ) j'

lemma ofBits_injective (k : Nat) : Function.Injective (ofBits k) := by
  intro f g h
  funext j
  rw [← testBit_ofBits k f j, ← testBit_ofBits k g j, h]

lemma padTwo_length (l : List Nat) (hne : l ≠ []) (hle : l.length ≤ 2) :
    (match l with
     | [a] => [a, a]
     | _ => l).length = 2 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest2 =>
      cases rest2 with
      | nil => rfl
      | cons c rest3 => simp at hle

lemma mem_padTwo (l : List Nat) (x : Nat) :
    x ∈ (match l with | [a] => [a, a] | _ => l) ↔ x ∈ l := by
  cases l with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest2 => simp

lemma prune_circuit_clean {k : Nat} (C₀ : Circuit) (hC₀ : IsOr2 C₀)
    (Keep : Finset (Fin C₀.size))
    (hne_keep : ∀ p ∈ Keep, (supp k C₀ (2 * k + p.val)).Nonempty)
    (hdown : ∀ p ∈ Keep, ∀ v ∈ (C₀.gates[p.val]).inputs, v < 2 * k + p.val →
      (supp k C₀ v).Nonempty → v < 2 * k ∨ ∃ q ∈ Keep, v = 2 * k + q.val) :
    ∃ C : Circuit, C.size = Keep.card ∧ ReadsBack (2 * k) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ p ∈ Keep, ∃ idx : Fin C.size, supp k C (2 * k + idx.val) = supp k C₀ (2 * k + p.val) := by
  let keptList : List (Fin C₀.size) := (List.finRange C₀.size).filter (fun p => decide (p ∈ Keep))
  have hmem_kept : ∀ p : Fin C₀.size, p ∈ keptList ↔ p ∈ Keep := by
    intro p
    simp [keptList]
  have hpw : keptList.Pairwise (· < ·) := by
    have h1 : (List.finRange C₀.size).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [Fin.lt_def, hij]
    exact h1.filter _
  have hnodup : keptList.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hlen_kept : keptList.length = Keep.card := by
    have h1 : keptList.toFinset = Keep := by
      ext p
      simp [hmem_kept]
    rw [← h1, List.toFinset_card_of_nodup hnodup]
  have hmono : ∀ (i j : Nat) (hi : i < keptList.length) (hj : j < keptList.length),
      i < j → keptList[i] < keptList[j] := by
    intro i j hi hj hij
    exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
  have hinj_get : ∀ (i j : Nat) (hi : i < keptList.length) (hj : j < keptList.length),
      keptList[i] = keptList[j] → i = j := by
    intro i j hi hj h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hmono i j hi hj hlt) h
    · exact ne_of_gt (hmono j i hj hi hgt) h
  have hlt_iff : ∀ (i j : Nat) (hi : i < keptList.length) (hj : j < keptList.length),
      keptList[i] < keptList[j] → i < j := by
    intro i j hi hj hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hmono j i hj hi hgt)
  let remap : Nat → Nat := fun v =>
    if v < 2 * k then v
    else if h : ∃ idx : Fin keptList.length, 2 * k + (keptList[idx.val]).val = v then
      2 * k + (Classical.choose h).val
    else 2 * k + keptList.length
  have hremap_lt : ∀ v, v < 2 * k → remap v = v := by
    intro v hv
    simp [remap, hv]
  have hremap_gate : ∀ (j : Nat) (hj : j < keptList.length),
      remap (2 * k + (keptList[j]).val) = 2 * k + j := by
    intro j hj
    have hnot : ¬ (2 * k + (keptList[j]).val < 2 * k) := by omega
    have hex : ∃ idx : Fin keptList.length,
        2 * k + (keptList[idx.val]).val = 2 * k + (keptList[j]).val := ⟨⟨j, hj⟩, rfl⟩
    simp only [remap, hnot, ↓reduceIte, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hval : (keptList[(Classical.choose hex).val]).val = (keptList[j]).val := by omega
    have hfin : keptList[(Classical.choose hex).val] = keptList[j] := Fin.ext hval
    have heq := hinj_get (Classical.choose hex).val j (Classical.choose hex).isLt hj hfin
    rw [heq]
  let filtInputs : Fin C₀.size → List Nat := fun p =>
    ((C₀.gates[p.val]).inputs.filter
      (fun v => decide (v < 2 * k + p.val ∧ (supp k C₀ v).Nonempty))).map remap
  let mkGate : Fin C₀.size → Gate := fun p =>
    let l := filtInputs p
    ⟨GateOp.or, match l with | [a] => [a, a] | _ => l⟩
  let C : Circuit := ⟨keptList.map mkGate, 0⟩
  have hC_size : C.size = keptList.length := by
    dsimp only [C, Circuit.size]
    exact List.length_map _
  have hC_or_eq2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    simp only [C, List.mem_map] at hg
    rcases hg with ⟨p, hp_mem, rfl⟩
    have hp_keep : p ∈ Keep := (hmem_kept p).mp hp_mem
    refine ⟨rfl, ?_⟩
    apply padTwo_length (filtInputs p)
    · intro hemp
      rcases hne_keep p hp_keep with ⟨i, hi⟩
      rw [mem_supp_gate_or k C₀ hC₀ p.val p.isLt i] at hi
      rcases hi with ⟨v, hv_mem, hv_lt, hv_supp⟩
      have hv_filt : remap v ∈ filtInputs p := by
        simp only [filtInputs, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨v, ⟨hv_mem, hv_lt, ⟨i, hv_supp⟩⟩, rfl⟩
      rw [hemp] at hv_filt
      exact List.not_mem_nil hv_filt
    · simp only [filtInputs, List.length_map]
      exact le_trans (List.length_filter_le _ _) (hC₀ (C₀.gates[p.val]) (List.getElem_mem p.isLt)).2
  have hC_or2 : IsOr2 C := fun g hg => ⟨(hC_or_eq2 g hg).1, le_of_eq (hC_or_eq2 g hg).2⟩
  have hC_rb : ReadsBack (2 * k) C := by
    intro idx hidx w hw
    have hidx' : idx < keptList.length := by simpa [C] using hidx
    have hgate : gateAt C idx = mkGate keptList[idx] := by
      simp only [gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hidx', Option.map_some, Option.getD_some]
    rw [hgate] at hw
    dsimp only [mkGate] at hw
    rw [mem_padTwo] at hw
    simp only [filtInputs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
    rcases hw with ⟨v, ⟨hv_mem, hv_lt, hv_ne⟩, rfl⟩
    have hp_keep : keptList[idx] ∈ Keep := (hmem_kept _).mp (List.getElem_mem hidx')
    rcases hdown keptList[idx] hp_keep v hv_mem hv_lt hv_ne with hv_in | ⟨q, hq_keep, rfl⟩
    · rw [hremap_lt v hv_in]; omega
    · have hq_mem : q ∈ keptList := (hmem_kept q).mpr hq_keep
      rcases List.mem_iff_getElem.mp hq_mem with ⟨j, hj, hqj⟩
      have hj_lt : j < idx := hlt_iff j idx hj hidx' (by rw [hqj]; change q.val < (keptList[idx]).val; omega)
      rw [← hqj, hremap_gate j hj]
      omega
  have hsupp_eq : ∀ (idx : Nat) (hidx : idx < keptList.length),
      supp k C (2 * k + idx) = supp k C₀ (2 * k + (keptList[idx]).val) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      set p := keptList[idx]
      have hp_keep : p ∈ Keep := (hmem_kept p).mp (List.getElem_mem hidx)
      have hidx_C : idx < C.size := by rw [hC_size]; exact hidx
      ext i
      rw [mem_supp_gate_or k C hC_or2 idx hidx_C i,
        mem_supp_gate_or k C₀ hC₀ p.val p.isLt i]
      have hgate_C : (C.gates[idx]).inputs =
          (match filtInputs p with | [a] => [a, a] | _ => filtInputs p) := by
        have h1 : (keptList.map mkGate)[idx]'(by rw [List.length_map]; exact hidx) =
            mkGate keptList[idx] := List.getElem_map _
        exact congrArg Gate.inputs h1
      rw [hgate_C]
      constructor
      · rintro ⟨w, hw_mem, _, hw_supp⟩
        rw [mem_padTwo] at hw_mem
        simp only [filtInputs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw_mem
        rcases hw_mem with ⟨v, ⟨hv_mem, hv_lt, hv_ne⟩, rfl⟩
        refine ⟨v, hv_mem, hv_lt, ?_⟩
        rcases hdown p hp_keep v hv_mem hv_lt hv_ne with hv_in | ⟨q, hq_keep, rfl⟩
        · rw [hremap_lt v hv_in, supp_input k C v hv_in] at hw_supp
          rw [supp_input k C₀ v hv_in]
          exact hw_supp
        · have hq_mem : q ∈ keptList := (hmem_kept q).mpr hq_keep
          rcases List.mem_iff_getElem.mp hq_mem with ⟨j, hj, hqj⟩
          have hj_lt : j < idx := hlt_iff j idx hj hidx (by rw [hqj]; change q.val < p.val; omega)
          rw [← hqj] at hw_supp ⊢
          rw [hremap_gate j hj, ih j hj_lt hj] at hw_supp
          exact hw_supp
      · rintro ⟨v, hv_mem, hv_lt, hv_supp⟩
        have hv_ne : (supp k C₀ v).Nonempty := ⟨i, hv_supp⟩
        refine ⟨remap v, ?_, ?_, ?_⟩
        · rw [mem_padTwo]
          simp only [filtInputs, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨v, ⟨hv_mem, hv_lt, hv_ne⟩, rfl⟩
        · rcases hdown p hp_keep v hv_mem hv_lt hv_ne with hv_in | ⟨q, hq_keep, rfl⟩
          · rw [hremap_lt v hv_in]; omega
          · have hq_mem : q ∈ keptList := (hmem_kept q).mpr hq_keep
            rcases List.mem_iff_getElem.mp hq_mem with ⟨j, hj, hqj⟩
            have hj_lt : j < idx := hlt_iff j idx hj hidx (by rw [hqj]; change q.val < p.val; omega)
            rw [← hqj, hremap_gate j hj]
            omega
        · rcases hdown p hp_keep v hv_mem hv_lt hv_ne with hv_in | ⟨q, hq_keep, rfl⟩
          · rw [hremap_lt v hv_in, supp_input k C v hv_in]
            rw [supp_input k C₀ v hv_in] at hv_supp
            exact hv_supp
          · have hq_mem : q ∈ keptList := (hmem_kept q).mpr hq_keep
            rcases List.mem_iff_getElem.mp hq_mem with ⟨j, hj, hqj⟩
            have hj_lt : j < idx := hlt_iff j idx hj hidx (by rw [hqj]; change q.val < p.val; omega)
            rw [← hqj] at hv_supp ⊢
            rw [hremap_gate j hj, ih j hj_lt hj]
            exact hv_supp
  refine ⟨C, by rw [hC_size, hlen_kept], hC_rb, hC_or_eq2, ?_⟩
  intro p hp
  have hp_mem : p ∈ keptList := (hmem_kept p).mpr hp
  rcases List.mem_iff_getElem.mp hp_mem with ⟨idx, hidx, hp_eq⟩
  refine ⟨⟨idx, by rw [hC_size]; exact hidx⟩, ?_⟩
  rw [hsupp_eq idx hidx, hp_eq]

lemma upper_bound_clean {k u : Nat} (hk : 2 ≤ k)
    (hdec : ∃ C : Circuit, C.size ≤ u ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ k), ∃ w : Nat, supp k C w = word k x)
    (S : Finset (Fin (2 ^ k))) {d : Nat} (hd : S.card + (u - 2 ^ k) ≤ d) :
    ∃ D : Circuit, D.size ≤ d ∧ ReadsBack (2 * k) D ∧
      (∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ x ∈ S, ∃ w < 2 * k + D.size, supp k D w = word k x := by
  rcases hdec with ⟨C₀, hC₀_le, hC₀_or2, hC₀_comp⟩
  have h2k_le : 2 ^ k ≤ C₀.size := two_pow_le_size_of_dec hk hC₀_comp
  have hex : ∀ x : Fin (2 ^ k), ∃ p : Fin C₀.size, supp k C₀ (2 * k + p.val) = word k x := by
    intro x
    rcases hC₀_comp x with ⟨w, hw⟩
    have hbounds := wire_of_supp_eq_word hk hw
    refine ⟨⟨w - 2 * k, by omega⟩, ?_⟩
    simpa [Nat.add_sub_cancel' hbounds.1] using hw
  let out : Fin (2 ^ k) → Fin C₀.size := fun x => Classical.choose (hex x)
  have hout : ∀ x, supp k C₀ (2 * k + (out x).val) = word k x :=
    fun x => Classical.choose_spec (hex x)
  have hout_inj : Function.Injective out := by
    intro x y h
    apply word_injective k
    rw [← hout x, ← hout y, h]
  let Keep : Finset (Fin C₀.size) :=
    Finset.univ.filter (fun p : Fin C₀.size =>
      (supp k C₀ (2 * k + p.val)).Nonempty ∧
      ¬ ∃ x : Fin (2 ^ k), x ∉ S ∧ word k x ⊆ supp k C₀ (2 * k + p.val))
  have hne_keep : ∀ p ∈ Keep, (supp k C₀ (2 * k + p.val)).Nonempty :=
    fun p hp => (Finset.mem_filter.mp hp).2.1
  have hdown : ∀ p ∈ Keep, ∀ v ∈ (C₀.gates[p.val]).inputs, v < 2 * k + p.val →
      (supp k C₀ v).Nonempty → v < 2 * k ∨ ∃ q ∈ Keep, v = 2 * k + q.val := by
    intro p hp v hv_mem hv_lt hv_ne
    by_cases hv_in : v < 2 * k
    · exact Or.inl hv_in
    · right
      let q : Fin C₀.size := ⟨v - 2 * k, by omega⟩
      have hv_eq : v = 2 * k + q.val := by dsimp [q]; omega
      refine ⟨q, ?_, hv_eq⟩
      simp only [Keep, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨by rwa [← hv_eq], ?_⟩
      rintro ⟨x, hxS, hsub⟩
      apply hp.2
      refine ⟨x, hxS, ?_⟩
      intro i hi
      rw [mem_supp_gate_or k C₀ hC₀_or2 p.val p.isLt i]
      exact ⟨v, hv_mem, hv_lt, by rw [hv_eq]; exact hsub hi⟩
  have hkeep_S : ∀ x ∈ S, out x ∈ Keep := by
    intro x hxS
    simp only [Keep, Finset.mem_filter, Finset.mem_univ, true_and, hout x]
    refine ⟨Finset.card_pos.mp (by rw [card_word]; omega), ?_⟩
    rintro ⟨y, hyS, hsub⟩
    have heq : y = x := word_subset_eq hsub
    exact hyS (heq ▸ hxS)
  let Drop : Finset (Fin C₀.size) := (Finset.univ.filter (fun x : Fin (2 ^ k) => x ∉ S)).image out
  have hdisj : Disjoint Keep Drop := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Drop, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases hp2 with ⟨x, hxS, rfl⟩
    simp only [Keep, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
    exact hp1.2 ⟨x, hxS, by rw [hout x]⟩
  have hdrop_card : Drop.card = 2 ^ k - S.card := by
    rw [Finset.card_image_of_injective _ hout_inj]
    have hunion : S ∪ Finset.univ.filter (fun x : Fin (2 ^ k) => x ∉ S) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Classical.em _)
    have hdisjS : Disjoint S (Finset.univ.filter (fun x : Fin (2 ^ k) => x ∉ S)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 hx1
    have hsum : S.card + (Finset.univ.filter (fun x : Fin (2 ^ k) => x ∉ S)).card = 2 ^ k := by
      rw [← Finset.card_union_of_disjoint hdisjS, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hkeep_card : Keep.card ≤ S.card + (u - 2 ^ k) := by
    have hsum : Keep.card + Drop.card ≤ C₀.size := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (Keep ∪ Drop).card ≤ (Finset.univ : Finset (Fin C₀.size)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = C₀.size := by simp
    have hScard : S.card ≤ 2 ^ k := by
      calc S.card ≤ (Finset.univ : Finset (Fin (2 ^ k))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 ^ k := by simp
    omega
  rcases prune_circuit_clean C₀ hC₀_or2 Keep hne_keep hdown with ⟨D, hD_size, hD_rb, hD_or, hD_supp⟩
  refine ⟨D, by omega, hD_rb, hD_or, ?_⟩
  intro x hxS
  rcases hD_supp (out x) (hkeep_S x hxS) with ⟨idx, hidx⟩
  exact ⟨2 * k + idx.val, by omega, hidx.trans (hout x)⟩

def shiftWire (n off v : Nat) : Nat :=
  if v < n then v else v + off

def shiftGate (n off : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (shiftWire n off)⟩

lemma isOr2_append {C₁ C₂ : Circuit} (h₁ : IsOr2 C₁) (h₂ : IsOr2 C₂) (n off : Nat) :
    IsOr2 ⟨C₁.gates ++ C₂.gates.map (shiftGate n off), 0⟩ := by
  intro g hg
  simp only [List.mem_append, List.mem_map] at hg
  rcases hg with hg₁ | ⟨g₂, hg₂, rfl⟩
  · exact h₁ g hg₁
  · rcases h₂ g₂ hg₂ with ⟨hop, hlen⟩
    exact ⟨hop, by simp [shiftGate, hlen]⟩

lemma supp_append_left (k : Nat) (C₁ : Circuit) (extra : List Gate)
    (w : Nat) (hw : w < 2 * k + C₁.size) :
    supp k ⟨C₁.gates ++ extra, 0⟩ w = supp k C₁ w := by
  ext i
  simp only [mem_supp_iff, wires_eq_foldl, List.foldl_append]
  have hlen : w < (C₁.gates.foldl stepWires (unitVec k i)).length := by
    rw [foldl_stepWires_length, unitVec_length]
    exact hw
  rw [foldl_stepWires_getD_lt extra _ w hlen]

lemma supp_append_right (k : Nat) (C₁ C₂ : Circuit) (hC₁ : IsOr2 C₁) (hC₂ : IsOr2 C₂)
    (w : Nat) (hw : w < 2 * k + C₂.size) :
    supp k ⟨C₁.gates ++ C₂.gates.map (shiftGate (2 * k) C₁.size), 0⟩
      (shiftWire (2 * k) C₁.size w) = supp k C₂ w := by
  set C := (⟨C₁.gates ++ C₂.gates.map (shiftGate (2 * k) C₁.size), 0⟩ : Circuit)
  have hC_or2 : IsOr2 C := isOr2_append hC₁ hC₂ (2 * k) C₁.size
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hlt : w < 2 * k
    · simp only [shiftWire, hlt, ↓reduceIte]
      rw [supp_input k C w hlt, supp_input k C₂ w hlt]
    · simp only [shiftWire, hlt, ↓reduceIte]
      set p := w - 2 * k
      have hw_eq : w = 2 * k + p := by omega
      have hp : p < C₂.size := by omega
      have hpC : C₁.size + p < C.size := by
        change C₁.gates.length + p < (C₁.gates ++ C₂.gates.map (shiftGate (2 * k) C₁.size)).length
        rw [List.length_append, List.length_map]
        have hp' : p < C₂.gates.length := hp
        omega
      have hidx_eq : w + C₁.size = 2 * k + (C₁.size + p) := by omega
      rw [hidx_eq, hw_eq]
      ext i
      rw [mem_supp_gate_or k C hC_or2 (C₁.size + p) hpC i,
        mem_supp_gate_or k C₂ hC₂ p hp i]
      have hgate_C : (C.gates[C₁.size + p]).inputs =
          (C₂.gates[p]).inputs.map (shiftWire (2 * k) C₁.size) := by
        have h1 : (C₁.gates ++ C₂.gates.map (shiftGate (2 * k) C₁.size))[C₁.gates.length + p]'(by
            rw [List.length_append, List.length_map]
            have hp' : p < C₂.gates.length := hp
            omega) = shiftGate (2 * k) C₁.size (C₂.gates[p]'hp) := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, List.getElem_map]
          rfl
        exact congrArg Gate.inputs h1
      rw [hgate_C]
      constructor
      · rintro ⟨u, hu_mem, hu_lt, hu_supp⟩
        simp only [List.mem_map] at hu_mem
        rcases hu_mem with ⟨v, hv_mem, rfl⟩
        have hv_lt : v < 2 * k + p := by
          unfold shiftWire at hu_lt
          split_ifs at hu_lt <;> omega
        refine ⟨v, hv_mem, hv_lt, ?_⟩
        rw [ih v (by omega) (by omega)] at hu_supp
        exact hu_supp
      · rintro ⟨v, hv_mem, hv_lt, hv_supp⟩
        refine ⟨shiftWire (2 * k) C₁.size v, List.mem_map.mpr ⟨v, hv_mem, rfl⟩, ?_, ?_⟩
        · unfold shiftWire
          split_ifs <;> omega
        · rw [ih v (by omega) (by omega)]
          exact hv_supp

inductive BTree (k : Nat) where
  | leaf (j : Fin k) : BTree k
  | node (left right : BTree k) : BTree k

def BTree.coords {k : Nat} : BTree k → Finset (Fin k)
  | BTree.leaf j => {j}
  | BTree.node l r => l.coords ∪ r.coords

def BTree.valid {k : Nat} : BTree k → Prop
  | BTree.leaf _ => True
  | BTree.node l r => l.valid ∧ r.valid ∧ Disjoint l.coords r.coords

def BTree.totalCost {k : Nat} : BTree k → Nat
  | BTree.leaf _ => 0
  | BTree.node l r => l.totalCost + r.totalCost + 2 ^ (l.coords ∪ r.coords).card

def BTree.properCost {k : Nat} : BTree k → Nat
  | BTree.leaf _ => 0
  | BTree.node l r => l.totalCost + r.totalCost

def wordOn {k : Nat} (A : Finset (Fin k)) (x : Fin (2 ^ k)) : Finset (Fin (2 * k)) :=
  A.image (lit k x)

lemma wordOn_univ (k : Nat) (x : Fin (2 ^ k)) : wordOn Finset.univ x = word k x :=
  (word_eq_image_lit k x).symm

lemma wordOn_union {k : Nat} (A B : Finset (Fin k)) (x : Fin (2 ^ k)) :
    wordOn (A ∪ B) x = wordOn A x ∪ wordOn B x :=
  Finset.image_union A B

lemma wordOn_congr {k : Nat} (A : Finset (Fin k)) {x y : Fin (2 ^ k)}
    (h : ∀ j ∈ A, Nat.testBit x.val j.val = Nat.testBit y.val j.val) :
    wordOn A x = wordOn A y := by
  unfold wordOn
  apply Finset.image_congr
  intro j hj
  apply Fin.ext
  simp only [lit, h j hj]

lemma exists_circuit_of_btree {k : Nat} (T : BTree k) (hT : T.valid) :
    ∃ C : Circuit, C.size = T.totalCost ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ k), ∃ w < 2 * k + C.size, supp k C w = wordOn T.coords x := by
  induction T with
  | leaf j =>
    refine ⟨⟨[], 0⟩, rfl, (fun _ hg => nomatch hg), ?_⟩
    intro x
    refine ⟨(lit k x j).val, by simp [Circuit.size], ?_⟩
    rw [supp_input k ⟨[], 0⟩ (lit k x j).val (lit k x j).isLt]
    simp [BTree.coords, wordOn]
  | node l r ihl ihr =>
    rcases hT with ⟨hl_val, hr_val, _⟩
    rcases ihl hl_val with ⟨Cl, hCl_sz, hCl_or2, hCl_comp⟩
    rcases ihr hr_val with ⟨Cr, hCr_sz, hCr_or2, hCr_comp⟩
    let Cpre : Circuit := ⟨Cl.gates ++ Cr.gates.map (shiftGate (2 * k) Cl.size), 0⟩
    have hCpre_sz : Cpre.size = Cl.size + Cr.size := by
      simp [Cpre, Circuit.size]
    have hCpre_or2 : IsOr2 Cpre := isOr2_append hCl_or2 hCr_or2 (2 * k) Cl.size
    let wl : Fin (2 ^ k) → Nat := fun x => Classical.choose (hCl_comp x)
    have hwl_lt : ∀ x, wl x < 2 * k + Cl.size := fun x => (Classical.choose_spec (hCl_comp x)).1
    have hwl_supp : ∀ x, supp k Cpre (wl x) = wordOn l.coords x := by
      intro x
      rw [supp_append_left k Cl _ (wl x) (hwl_lt x)]
      exact (Classical.choose_spec (hCl_comp x)).2
    let wr : Fin (2 ^ k) → Nat := fun x => shiftWire (2 * k) Cl.size (Classical.choose (hCr_comp x))
    have hwr_lt : ∀ x, wr x < 2 * k + Cpre.size := by
      intro x
      have h := (Classical.choose_spec (hCr_comp x)).1
      dsimp only [wr, shiftWire]
      rw [hCpre_sz]
      split_ifs <;> omega
    have hwr_supp : ∀ x, supp k Cpre (wr x) = wordOn r.coords x := by
      intro x
      have h := (Classical.choose_spec (hCr_comp x)).1
      rw [supp_append_right k Cl Cr hCl_or2 hCr_or2 _ h]
      exact (Classical.choose_spec (hCr_comp x)).2
    set A := l.coords ∪ r.coords
    set a := A.card
    let eA : {j : Fin k // j ∈ A} ≃ Fin a :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
    let xOfMask : Fin (2 ^ a) → Fin (2 ^ k) := fun mask =>
      ofBits k (fun j => if h : j ∈ A then Nat.testBit mask.val (eA ⟨j, h⟩).val else false)
    let newGates : List Gate :=
      (List.finRange (2 ^ a)).map (fun mask => ⟨GateOp.or, [wl (xOfMask mask), wr (xOfMask mask)]⟩)
    let C : Circuit := ⟨Cpre.gates ++ newGates, 0⟩
    have hC_sz : C.size = BTree.totalCost (BTree.node l r) := by
      have h1 : C.size = Cpre.size + newGates.length := by
        simp only [C, Circuit.size, List.length_append]
      rw [h1, hCpre_sz, hCl_sz, hCr_sz]
      simp [newGates, BTree.totalCost, a, A]
    have hC_or2 : IsOr2 C := by
      intro g hg
      simp only [C, List.mem_append, newGates, List.mem_map] at hg
      rcases hg with hg1 | ⟨mask, _, rfl⟩
      · exact hCpre_or2 g hg1
      · exact ⟨rfl, by simp⟩
    refine ⟨C, hC_sz, hC_or2, ?_⟩
    intro x
    let mask : Fin (2 ^ a) := ofBits a (fun idx => Nat.testBit x.val (eA.symm idx).1.val)
    have hagree : ∀ j ∈ A, Nat.testBit (xOfMask mask).val j.val = Nat.testBit x.val j.val := by
      intro j hj
      dsimp only [xOfMask]
      rw [testBit_ofBits]
      simp only [hj, ↓reduceDIte]
      dsimp only [mask]
      rw [testBit_ofBits, eA.symm_apply_apply]
    have hpos : Cpre.size + mask.val < C.size := by
      simp only [C, Circuit.size, List.length_append, newGates, List.length_map,
        List.length_finRange]
      have := mask.isLt
      omega
    refine ⟨2 * k + (Cpre.size + mask.val), by omega, ?_⟩
    have hgate_C : (C.gates[Cpre.size + mask.val]).inputs =
        [wl (xOfMask mask), wr (xOfMask mask)] := by
      have hpos' : Cpre.gates.length + mask.val < (Cpre.gates ++ newGates).length := hpos
      have h1 : (Cpre.gates ++ newGates)[Cpre.gates.length + mask.val]'hpos' =
          ⟨GateOp.or, [wl (xOfMask mask), wr (xOfMask mask)]⟩ := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp [newGates]
      exact congrArg Gate.inputs h1
    have hwl_lt' : wl (xOfMask mask) < 2 * k + Cpre.size := by
      have := hwl_lt (xOfMask mask)
      rw [hCpre_sz]
      omega
    have hwr_lt' : wr (xOfMask mask) < 2 * k + Cpre.size := hwr_lt (xOfMask mask)
    have hsupp_gate : supp k C (2 * k + (Cpre.size + mask.val)) =
        supp k Cpre (wl (xOfMask mask)) ∪ supp k Cpre (wr (xOfMask mask)) := by
      ext i
      rw [mem_supp_gate_or k C hC_or2 (Cpre.size + mask.val) hpos i, hgate_C, Finset.mem_union]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      have hl_lt : wl (xOfMask mask) < 2 * k + (Cpre.size + mask.val) := by omega
      have hr_lt : wr (xOfMask mask) < 2 * k + (Cpre.size + mask.val) := by omega
      rw [supp_append_left k Cpre newGates (wl (xOfMask mask)) hwl_lt',
        supp_append_left k Cpre newGates (wr (xOfMask mask)) hwr_lt']
      simp [hl_lt, hr_lt]
    rw [hsupp_gate, hwl_supp, hwr_supp]
    have hl_eq : wordOn l.coords (xOfMask mask) = wordOn l.coords x :=
      wordOn_congr l.coords (fun j hj => hagree j (Finset.mem_union_left r.coords hj))
    have hr_eq : wordOn r.coords (xOfMask mask) = wordOn r.coords x :=
      wordOn_congr r.coords (fun j hj => hagree j (Finset.mem_union_right l.coords hj))
    rw [hl_eq, hr_eq, ← wordOn_union]
    rfl

lemma exists_balanced_btree {k : Nat} :
    ∀ m : Nat, 1 ≤ m → ∀ A : Finset (Fin k), A.card = m →
      ∃ T : BTree k, T.valid ∧ T.coords = A ∧ T.totalCost + 4 ≤ 2 * 2 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm A hA
    by_cases h1 : m = 1
    · subst h1
      rcases Finset.card_eq_one.mp hA with ⟨j, rfl⟩
      exact ⟨BTree.leaf j, trivial, rfl, by norm_num [BTree.totalCost]⟩
    · have hm2 : 2 ≤ m := by omega
      let a := m / 2
      let c := m - a
      have ha1 : 1 ≤ a := by omega
      have hc1 : 1 ≤ c := by omega
      have ha_lt : a < m := by omega
      have hc_lt : c < m := by omega
      rcases Finset.exists_subset_card_eq (show a ≤ A.card by omega) with ⟨A₁, hA₁_sub, hA₁_card⟩
      let A₂ := A \ A₁
      have hA₂_card : A₂.card = c := by
        have h := Finset.card_sdiff_add_card_eq_card hA₁_sub
        change A₂.card + A₁.card = A.card at h
        omega
      have hdisj : Disjoint A₁ A₂ := Finset.disjoint_sdiff
      have hunion : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset hA₁_sub
      rcases ih a ha_lt ha1 A₁ hA₁_card with ⟨T₁, hT₁v, hT₁c, hT₁cost⟩
      rcases ih c hc_lt hc1 A₂ hA₂_card with ⟨T₂, hT₂v, hT₂c, hT₂cost⟩
      refine ⟨BTree.node T₁ T₂, ⟨hT₁v, hT₂v, by rw [hT₁c, hT₂c]; exact hdisj⟩,
        by simp [BTree.coords, hT₁c, hT₂c, hunion], ?_⟩
      have hcard_un : (T₁.coords ∪ T₂.coords).card = m := by
        rw [hT₁c, hT₂c, hunion, hA]
      simp only [BTree.totalCost, hcard_un]
      by_cases hm5 : m < 5
      · have hae : a = m / 2 := rfl
        have hce : c = m - a := rfl
        interval_cases m
        · rw [show a = 1 by omega] at hT₁cost; rw [show c = 1 by omega] at hT₂cost; omega
        · rw [show a = 1 by omega] at hT₁cost; rw [show c = 2 by omega] at hT₂cost; omega
        · rw [show a = 2 by omega] at hT₁cost; rw [show c = 2 by omega] at hT₂cost; omega
      · have hm_ge5 : 5 ≤ m := by omega
        have ha_le : a ≤ m - 3 := by omega
        have hc_le : c ≤ m - 2 := by omega
        have hpa : 2 ^ a ≤ 2 ^ (m - 3) := Nat.pow_le_pow_right (by omega) ha_le
        have hpc : 2 ^ c ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by omega) hc_le
        have hpm2 : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
          have : m - 2 = (m - 3) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hpm : 2 ^ m = 8 * 2 ^ (m - 3) := by
          have : m = (m - 3) + 3 := by omega
          conv_lhs => rw [this, pow_add]
          ring
        have hp3 : 4 ≤ 2 ^ (m - 3) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (m - 3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega

lemma u_le_two_pow_add_bound {b u : Nat} (hb : 6 ≤ b)
    (hmin : ∀ s, (∃ C : Circuit, C.size ≤ s ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ (5 * b)), ∃ w : Nat, supp (5 * b) C w = word (5 * b) x) → u ≤ s) :
    u ≤ 2 ^ (5 * b) + 2 ^ (3 * b - 1) := by
  let k := 5 * b
  let a := k / 2
  let c := k - a
  have ha1 : 1 ≤ a := by omega
  have hc1 : 1 ≤ c := by omega
  have ha_le : a ≤ 3 * b - 3 := by omega
  have hc_le : c ≤ 3 * b - 3 := by omega
  have huniv_card : (Finset.univ : Finset (Fin k)).card = k := by simp
  rcases Finset.exists_subset_card_eq (show a ≤ (Finset.univ : Finset (Fin k)).card by omega) with
    ⟨A₁, hA₁_sub, hA₁_card⟩
  let A₂ := Finset.univ \ A₁
  have hA₂_card : A₂.card = c := by
    have h := Finset.card_sdiff_add_card_eq_card hA₁_sub
    change A₂.card + A₁.card = (Finset.univ : Finset (Fin k)).card at h
    omega
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_sdiff
  have hunion : A₁ ∪ A₂ = Finset.univ := Finset.union_sdiff_of_subset hA₁_sub
  rcases exists_balanced_btree a ha1 A₁ hA₁_card with ⟨T₁, hT₁v, hT₁c, hT₁cost⟩
  rcases exists_balanced_btree c hc1 A₂ hA₂_card with ⟨T₂, hT₂v, hT₂c, hT₂cost⟩
  let T : BTree k := BTree.node T₁ T₂
  have hTv : T.valid := ⟨hT₁v, hT₂v, by rw [hT₁c, hT₂c]; exact hdisj⟩
  have hTc : T.coords = Finset.univ := by simp [T, BTree.coords, hT₁c, hT₂c, hunion]
  rcases exists_circuit_of_btree T hTv with ⟨C, hC_sz, hC_or2, hC_comp⟩
  have hu_le : u ≤ T.totalCost := by
    apply hmin T.totalCost
    refine ⟨C, le_of_eq hC_sz, hC_or2, ?_⟩
    intro x
    rcases hC_comp x with ⟨w, _, hw⟩
    rw [hTc, wordOn_univ] at hw
    exact ⟨w, hw⟩
  have hcard_un : (T₁.coords ∪ T₂.coords).card = k := by
    rw [hT₁c, hT₂c, hunion, huniv_card]
  have hpa : 2 ^ a ≤ 2 ^ (3 * b - 3) := Nat.pow_le_pow_right (by omega) ha_le
  have hpc : 2 ^ c ≤ 2 ^ (3 * b - 3) := Nat.pow_le_pow_right (by omega) hc_le
  have hpow3 : 2 ^ (3 * b - 1) = 4 * 2 ^ (3 * b - 3) := by
    have : 3 * b - 1 = (3 * b - 3) + 2 := by omega
    rw [this, pow_add]
    ring
  have hTcost : T.totalCost ≤ 2 ^ k + 2 ^ (3 * b - 1) := by
    simp only [T, BTree.totalCost, hcard_un]
    omega
  exact le_trans hu_le hTcost

lemma properCost_ge_of_min {k u : Nat} (hk : 2 ≤ k)
    (hmin : ∀ s, (∃ C : Circuit, C.size ≤ s ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ k), ∃ w : Nat, supp k C w = word k x) → u ≤ s)
    (T : BTree k) (hT_val : T.valid) (hT_univ : T.coords = Finset.univ) :
    u - 2 ^ k ≤ T.properCost := by
  rcases exists_circuit_of_btree T hT_val with ⟨C, hC_sz, hC_or2, hC_comp⟩
  have hu_le : u ≤ T.totalCost := by
    apply hmin T.totalCost
    refine ⟨C, le_of_eq hC_sz, hC_or2, ?_⟩
    intro x
    rcases hC_comp x with ⟨w, _, hw⟩
    rw [hT_univ, wordOn_univ] at hw
    exact ⟨w, hw⟩
  cases T with
  | leaf j =>
    have hcard : ({j} : Finset (Fin k)).card = (Finset.univ : Finset (Fin k)).card :=
      congrArg Finset.card hT_univ
    simp at hcard
    omega
  | node l r =>
    have hcard : (l.coords ∪ r.coords).card = k := by
      have : (l.coords ∪ r.coords) = Finset.univ := hT_univ
      rw [this, Finset.card_univ, Fintype.card_fin]
    simp only [BTree.totalCost, BTree.properCost, hcard] at hu_le ⊢
    omega

inductive LTree (k s : Nat) where
  | leaf (j : Fin k) : LTree k s
  | node (p : Fin s) (left right : LTree k s) : LTree k s

def LTree.toBTree {k s : Nat} : LTree k s → BTree k
  | LTree.leaf j => BTree.leaf j
  | LTree.node _ l r => BTree.node l.toBTree r.toBTree

def LTree.coords {k s : Nat} (T : LTree k s) : Finset (Fin k) :=
  T.toBTree.coords

def LTree.validFor {k : Nat} (C : Circuit) (x : Fin (2 ^ k)) : Nat → LTree k C.size → Prop
  | w, LTree.leaf j => lit k x j ∈ supp k C w
  | w, LTree.node p l r =>
    2 * k + p.val ≤ w ∧
    supp k C (2 * k + p.val) ⊆ word k x ∧
    Disjoint l.coords r.coords ∧
    (∀ j ∈ l.coords ∪ r.coords, lit k x j ∈ supp k C (2 * k + p.val)) ∧
    ∃ w₁ < 2 * k + p.val, ∃ w₂ < 2 * k + p.val,
      l.validFor C x w₁ ∧ r.validFor C x w₂

lemma LTree.validFor_toBTree_valid {k : Nat} {C : Circuit} {x : Fin (2 ^ k)} :
    ∀ {w : Nat} {T : LTree k C.size}, T.validFor C x w → T.toBTree.valid
  | _, LTree.leaf _, _ => trivial
  | _, LTree.node _ _ _, ⟨_, _, hdisj, _, _, _, _, _, hl, hr⟩ =>
    ⟨LTree.validFor_toBTree_valid hl, LTree.validFor_toBTree_valid hr, hdisj⟩

def LTree.gateCost {k s : Nat} (p : Fin s) : LTree k s → Nat
  | LTree.leaf _ => 0
  | LTree.node q l r =>
    (if q = p then 2 ^ (l.coords ∪ r.coords).card else 0) + l.gateCost p + r.gateCost p

lemma LTree.sum_gateCost {k s : Nat} (T : LTree k s) :
    Finset.univ.sum (fun p : Fin s => T.gateCost p) = T.toBTree.totalCost := by
  induction T with
  | leaf j =>
    simp [LTree.gateCost, LTree.toBTree, BTree.totalCost]
  | node q l r ihl ihr =>
    simp only [LTree.gateCost, LTree.toBTree, BTree.totalCost, Finset.sum_add_distrib, ihl, ihr,
      LTree.coords]
    have hsingle : Finset.univ.sum (fun p : Fin s =>
        if q = p then 2 ^ (l.toBTree.coords ∪ r.toBTree.coords).card else 0) =
        2 ^ (l.toBTree.coords ∪ r.toBTree.coords).card := by
      simp
    rw [hsingle]
    omega

lemma LTree.gateCost_eq_zero_of_gt {k : Nat} {C : Circuit} {x : Fin (2 ^ k)} :
    ∀ {w : Nat} {T : LTree k C.size} {p : Fin C.size},
      T.validFor C x w → w < 2 * k + p.val → T.gateCost p = 0
  | _, LTree.leaf _, _, _, _ => rfl
  | w, LTree.node q l r, p, ⟨hqw, _, _, _, w₁, hw₁, w₂, hw₂, hl, hr⟩, hwp => by
    have hne : q ≠ p := by
      intro h
      subst h
      omega
    have hl0 : l.gateCost p = 0 := LTree.gateCost_eq_zero_of_gt hl (by omega)
    have hr0 : r.gateCost p = 0 := LTree.gateCost_eq_zero_of_gt hr (by omega)
    simp [LTree.gateCost, hne, hl0, hr0]

lemma two_pow_add_le {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have h2b : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  rw [pow_add]
  nlinarith

lemma LTree.coords_nonempty {k s : Nat} : ∀ T : LTree k s, T.coords.Nonempty
  | LTree.leaf j => ⟨j, Finset.mem_singleton_self j⟩
  | LTree.node _ l _ =>
    let ⟨j, hj⟩ := l.coords_nonempty
    ⟨j, Finset.mem_union_left _ hj⟩

lemma LTree.gateCost_bound {k : Nat} {C : Circuit} {x : Fin (2 ^ k)} :
    ∀ {w : Nat} {T : LTree k C.size} (p : Fin C.size),
      T.validFor C x w → 0 < T.gateCost p →
        2 * k + p.val ≤ w ∧
        supp k C (2 * k + p.val) ⊆ word k x ∧
        1 ≤ (T.coords ∩ (supp k C (2 * k + p.val)).image coord).card ∧
        T.gateCost p ≤ 2 ^ (T.coords ∩ (supp k C (2 * k + p.val)).image coord).card
  | _, LTree.leaf _, _, _, hpos => by simp [LTree.gateCost] at hpos
  | w, LTree.node q l r, p, ⟨hqw, hqsub, hdisj, hqcov, w₁, hw₁, w₂, hw₂, hl, hr⟩, hpos => by
    by_cases hqp : q = p
    · subst hqp
      have hl0 : l.gateCost q = 0 := LTree.gateCost_eq_zero_of_gt hl hw₁
      have hr0 : r.gateCost q = 0 := LTree.gateCost_eq_zero_of_gt hr hw₂
      have hcost : (LTree.node q l r).gateCost q = 2 ^ (l.coords ∪ r.coords).card := by
        simp [LTree.gateCost, hl0, hr0]
      have hsub_coords : l.coords ∪ r.coords ⊆ (supp k C (2 * k + q.val)).image coord := by
        intro j hj
        rw [Finset.mem_image]
        exact ⟨lit k x j, hqcov j hj, coord_lit k x j⟩
      have hinter : (LTree.node q l r).coords ∩ (supp k C (2 * k + q.val)).image coord =
          l.coords ∪ r.coords := by
        change (l.coords ∪ r.coords) ∩ _ = l.coords ∪ r.coords
        exact Finset.inter_eq_left.mpr hsub_coords
      have hne : (l.coords ∪ r.coords).Nonempty := by
        rcases l.coords_nonempty with ⟨j, hj⟩
        exact ⟨j, Finset.mem_union_left _ hj⟩
      refine ⟨hqw, hqsub, ?_, ?_⟩
      · rw [hinter]
        exact Finset.Nonempty.card_pos hne
      · rw [hcost, hinter]
    · have hcost : (LTree.node q l r).gateCost p = l.gateCost p + r.gateCost p := by
        simp [LTree.gateCost, hqp]
      set U := (supp k C (2 * k + p.val)).image coord
      have hcard_inter :
          ((LTree.node q l r).coords ∩ U).card = (l.coords ∩ U).card + (r.coords ∩ U).card := by
        change ((l.coords ∪ r.coords) ∩ U).card = _
        rw [Finset.union_inter_distrib_right]
        apply Finset.card_union_of_disjoint
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
      by_cases hlpos : 0 < l.gateCost p <;> by_cases hrpos : 0 < r.gateCost p
      · rcases LTree.gateCost_bound p hl hlpos with ⟨hp1, hsub, hm1, hb1⟩
        rcases LTree.gateCost_bound p hr hrpos with ⟨_, _, hm2, hb2⟩
        refine ⟨by omega, hsub, ?_, ?_⟩
        · rw [hcard_inter]
          exact le_trans hm1 (Nat.le_add_right _ _)
        · rw [hcost, hcard_inter]
          exact le_trans (Nat.add_le_add hb1 hb2) (two_pow_add_le hm1 hm2)
      · have hr0 : r.gateCost p = 0 := by omega
        rcases LTree.gateCost_bound p hl hlpos with ⟨hp1, hsub, hm1, hb1⟩
        refine ⟨by omega, hsub, ?_, ?_⟩
        · rw [hcard_inter]
          exact le_trans hm1 (Nat.le_add_right _ _)
        · rw [hcost, hr0, Nat.add_zero, hcard_inter]
          exact le_trans hb1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
      · have hl0 : l.gateCost p = 0 := by omega
        rcases LTree.gateCost_bound p hr hrpos with ⟨hp2, hsub, hm2, hb2⟩
        refine ⟨by omega, hsub, ?_, ?_⟩
        · rw [hcard_inter]
          exact le_trans hm2 (Nat.le_add_left _ _)
        · rw [hcost, hl0, Nat.zero_add, hcard_inter]
          exact le_trans hb2 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
      · omega

lemma LTree.validFor_mono {k : Nat} {C : Circuit} {x : Fin (2 ^ k)} {w₁ w₂ : Nat}
    {T : LTree k C.size} (h : T.validFor C x w₁) (hle : w₁ ≤ w₂)
    (hsub : supp k C w₁ ⊆ supp k C w₂) : T.validFor C x w₂ := by
  cases T with
  | leaf j => exact hsub h
  | node p l r =>
    rcases h with ⟨hpw, hpsub, hdisj, hcov, hrest⟩
    exact ⟨le_trans hpw hle, hpsub, hdisj, hcov, hrest⟩

lemma trace_ltree {k : Nat} {C : Circuit} (hC : IsOr2 C) (x : Fin (2 ^ k)) :
    ∀ (w : Nat) (A : Finset (Fin k)), A.Nonempty →
      supp k C w ⊆ word k x → (∀ j ∈ A, lit k x j ∈ supp k C w) →
      ∃ T : LTree k C.size, T.coords = A ∧ T.validFor C x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro A hAne hsub hcov
    by_cases hcard1 : A.card ≤ 1
    · have hcard : A.card = 1 := le_antisymm hcard1 (Finset.Nonempty.card_pos hAne)
      rcases Finset.card_eq_one.mp hcard with ⟨j, rfl⟩
      refine ⟨LTree.leaf j, rfl, hcov j (Finset.mem_singleton_self j)⟩
    · have hcard2 : 2 ≤ A.card := by omega
      have hsupp_ge2 : 2 ≤ (supp k C w).card := by
        have himg : A.image (lit k x) ⊆ supp k C w := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
          exact hcov j hj
        have hlen := Finset.card_le_card himg
        rw [Finset.card_image_of_injective _ (lit_injective k x)] at hlen
        omega
      have hw_bounds := wire_of_supp_card_ge_two hsupp_ge2
      let p : Fin C.size := ⟨w - 2 * k, by omega⟩
      have hw_eq : w = 2 * k + p.val := by dsimp [p]; omega
      rw [hw_eq] at hsupp_ge2 hsub hcov
      rcases supp_gate_cases k C hC p.val p.isLt with hemp | ⟨v, hv, heq⟩ | ⟨v₁, hv₁, v₂, hv₂, heq⟩
      · rw [hemp, Finset.card_empty] at hsupp_ge2
        omega
      · have hsub_v : supp k C v ⊆ word k x := by rw [← heq]; exact hsub
        have hcov_v : ∀ j ∈ A, lit k x j ∈ supp k C v := by rw [← heq]; exact hcov
        rcases ih v (by omega) A hAne hsub_v hcov_v with ⟨T, hTA, hTval⟩
        refine ⟨T, hTA, LTree.validFor_mono hTval (by omega) (by rw [hw_eq, heq])⟩
      · by_cases h1 : ∀ j ∈ A, lit k x j ∈ supp k C v₁
        · have hsub1 : supp k C v₁ ⊆ word k x :=
            fun i hi => hsub (by rw [heq]; exact Finset.mem_union_left _ hi)
          rcases ih v₁ (by omega) A hAne hsub1 h1 with ⟨T, hTA, hTval⟩
          refine ⟨T, hTA, LTree.validFor_mono hTval (by omega) (by
            rw [hw_eq, heq]; exact Finset.subset_union_left)⟩
        · by_cases h2 : ∀ j ∈ A, lit k x j ∈ supp k C v₂
          · have hsub2 : supp k C v₂ ⊆ word k x :=
              fun i hi => hsub (by rw [heq]; exact Finset.mem_union_right _ hi)
            rcases ih v₂ (by omega) A hAne hsub2 h2 with ⟨T, hTA, hTval⟩
            refine ⟨T, hTA, LTree.validFor_mono hTval (by omega) (by
              rw [hw_eq, heq]; exact Finset.subset_union_right)⟩
          · let A₁ := A.filter (fun j => lit k x j ∈ supp k C v₁)
            let A₂ := A.filter (fun j => lit k x j ∉ supp k C v₁)
            have hA₁_ne : A₁.Nonempty := by
              push Not at h2
              rcases h2 with ⟨j, hjA, hj2⟩
              have hjU : lit k x j ∈ supp k C v₁ ∪ supp k C v₂ := by rw [← heq]; exact hcov j hjA
              rcases Finset.mem_union.mp hjU with hj1 | hj2'
              · exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hj1⟩⟩
              · exact absurd hj2' hj2
            have hA₂_ne : A₂.Nonempty := by
              push Not at h1
              rcases h1 with ⟨j, hjA, hj1⟩
              exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hj1⟩⟩
            have hA_union : A₁ ∪ A₂ = A := by
              ext j
              simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
              by_cases hj : lit k x j ∈ supp k C v₁ <;> simp [hj]
            have hA_disj : Disjoint A₁ A₂ := by
              rw [Finset.disjoint_left]
              intro j h1' h2'
              exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1').2
            have hsub1 : supp k C v₁ ⊆ word k x :=
              fun i hi => hsub (by rw [heq]; exact Finset.mem_union_left _ hi)
            have hsub2 : supp k C v₂ ⊆ word k x :=
              fun i hi => hsub (by rw [heq]; exact Finset.mem_union_right _ hi)
            have hcov1 : ∀ j ∈ A₁, lit k x j ∈ supp k C v₁ :=
              fun j hj => (Finset.mem_filter.mp hj).2
            have hcov2 : ∀ j ∈ A₂, lit k x j ∈ supp k C v₂ := by
              intro j hj
              rcases Finset.mem_filter.mp hj with ⟨hjA, hj1⟩
              have hjU : lit k x j ∈ supp k C v₁ ∪ supp k C v₂ := by rw [← heq]; exact hcov j hjA
              rcases Finset.mem_union.mp hjU with hj1' | hj2'
              · exact absurd hj1' hj1
              · exact hj2'
            rcases ih v₁ (by omega) A₁ hA₁_ne hsub1 hcov1 with ⟨T₁, hT₁A, hT₁val⟩
            rcases ih v₂ (by omega) A₂ hA₂_ne hsub2 hcov2 with ⟨T₂, hT₂A, hT₂val⟩
            refine ⟨LTree.node p T₁ T₂, ?_, ?_⟩
            · change T₁.coords ∪ T₂.coords = A
              rw [hT₁A, hT₂A, hA_union]
            · refine ⟨by omega, hsub, ?_, ?_, v₁, hv₁, v₂, hv₂, hT₁val, hT₂val⟩
              · rw [hT₁A, hT₂A]; exact hA_disj
              · intro j hj
                rw [hT₁A, hT₂A, hA_union] at hj
                exact hcov j hj

def pat : Fin 12 → Fin 5 → Bool
  | ⟨0, _⟩, a => decide (a.val = 0 ∨ a.val = 1)
  | ⟨1, _⟩, a => decide (a.val = 0 ∨ a.val = 2)
  | ⟨2, _⟩, a => decide (a.val = 0 ∨ a.val = 3)
  | ⟨3, _⟩, a => decide (a.val = 0 ∨ a.val = 4)
  | ⟨4, _⟩, a => decide (a.val = 1 ∨ a.val = 2)
  | ⟨5, _⟩, a => decide (a.val = 1 ∨ a.val = 3)
  | ⟨6, _⟩, a => decide (a.val = 1 ∨ a.val = 4)
  | ⟨7, _⟩, a => decide (a.val = 2 ∨ a.val = 3)
  | ⟨8, _⟩, a => decide (a.val = 2 ∨ a.val = 4)
  | ⟨9, _⟩, a => decide (a.val = 3 ∨ a.val = 4)
  | ⟨10, _⟩, _ => true
  | ⟨11, _⟩, _ => true

lemma pat_weight_ge_two : ∀ r : Fin 12,
    2 ≤ (Finset.univ.filter (fun a : Fin 5 => pat r a = true)).card := by
  decide

lemma pat_one_wise : ∀ (a : Fin 5) (v : Bool),
    2 * (Finset.univ.filter (fun r : Fin 12 => pat r a = v)).card = 12 := by
  decide

lemma pat_two_wise : ∀ (a₁ a₂ : Fin 5) (v₁ v₂ : Bool), a₁ ≠ a₂ →
    4 * (Finset.univ.filter (fun r : Fin 12 => pat r a₁ = v₁ ∧ pat r a₂ = v₂)).card = 12 := by
  decide

lemma pat_indep (F : Finset (Fin 5)) (hF : F.card ≤ 2) (tgt : Fin 5 → Bool) :
    2 ^ F.card * (Finset.univ.filter (fun r : Fin 12 => ∀ a ∈ F, pat r a = tgt a)).card = 12 := by
  by_cases h0 : F.card = 0
  · have hFe : F = ∅ := Finset.card_eq_zero.mp h0
    subst hFe
    simp
  · by_cases h1 : F.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      simpa using pat_one_wise a (tgt a)
    · have h2 : F.card = 2 := by omega
      rcases Finset.card_eq_two.mp h2 with ⟨a₁, a₂, hne, rfl⟩
      have hcard : ({a₁, a₂} : Finset (Fin 5)).card = 2 := Finset.card_pair hne
      rw [hcard]
      have hfilt : (Finset.univ.filter (fun r : Fin 12 => ∀ a ∈ ({a₁, a₂} : Finset (Fin 5)), pat r a = tgt a)) =
          Finset.univ.filter (fun r : Fin 12 => pat r a₁ = tgt a₁ ∧ pat r a₂ = tgt a₂) := by
        ext r
        simp
      rw [hfilt]
      simpa using pat_two_wise a₁ a₂ (tgt a₁) (tgt a₂) hne

def blockPar (b : Nat) (f : Fin b → Bool) : Bool :=
  decide ((Finset.univ.filter (fun q : Fin b => f q = true)).card % 2 = 1)

lemma blockPar_update_not (b : Nat) (f : Fin b → Bool) (q₀ : Fin b) :
    blockPar b (Function.update f q₀ (!(f q₀))) = !(blockPar b f) := by
  let S := Finset.univ.filter (fun q : Fin b => f q = true)
  let S' := Finset.univ.filter (fun q : Fin b => Function.update f q₀ (!(f q₀)) q = true)
  change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
  by_cases hf : f q₀ = true
  · have hmem : q₀ ∈ S := by simp [S, hf]
    have hSeq : S' = S.erase q₀ := by
      ext q
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hq : q = q₀
      · subst hq; simp [hf]
      · simp [hq]
    have hcard : S'.card + 1 = S.card := by
      rw [hSeq, Finset.card_erase_add_one hmem]
    by_cases hmod : S.card % 2 = 1
    · have : S'.card % 2 = 0 := by omega
      simp [hmod, this]
    · have : S'.card % 2 = 1 := by omega
      simp [hmod, this]
  · have hff : f q₀ = false := Bool.eq_false_iff.mpr hf
    have hnot : q₀ ∉ S := by simp [S, hff]
    have hSeq : S' = insert q₀ S := by
      ext q
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hq : q = q₀
      · subst hq; simp [hff]
      · simp [hq]
    have hcard : S'.card = S.card + 1 := by
      rw [hSeq, Finset.card_insert_of_notMem hnot]
    rw [hcard]
    by_cases hmod : S.card % 2 = 1
    · have : (S.card + 1) % 2 = 0 := by omega
      simp [hmod, this]
    · have : (S.card + 1) % 2 = 1 := by omega
      simp [hmod, this]

lemma eq_of_agree_ne_and_blockPar {b : Nat} {f g : Fin b → Bool} {q₀ : Fin b}
    (hagree : ∀ q, q ≠ q₀ → f q = g q) (hpar : blockPar b f = blockPar b g) :
    f = g := by
  funext q
  by_cases hq : q = q₀
  · subst hq
    by_contra hne
    have hgf : g = Function.update f q (!(f q)) := by
      funext r
      by_cases hr : r = q
      · subst hr
        simp only [Function.update_self]
        cases hf : f r <;> cases hg : g r <;> simp_all
      · rw [Function.update_of_ne hr, hagree r hr]
    rw [hgf, blockPar_update_not] at hpar
    cases h : blockPar b f <;> simp [h] at hpar
  · exact hagree q hq

def matchPar (b : Nat) (p : Bool) (Q : Finset (Fin b)) (tgt : Fin b → Bool) :
    Finset (Fin b → Bool) :=
  Finset.univ.filter (fun f : Fin b → Bool => blockPar b f = p ∧ ∀ q ∈ Q, f q = tgt q)

lemma card_matchPar_univ (b : Nat) (p : Bool) (tgt : Fin b → Bool) :
    (matchPar b p Finset.univ tgt).card = if blockPar b tgt = p then 1 else 0 := by
  by_cases hp : blockPar b tgt = p
  · simp only [hp, ↓reduceIte]
    have heq : matchPar b p Finset.univ tgt = {tgt} := by
      ext f
      simp only [matchPar, Finset.mem_filter, Finset.mem_univ, true_and, true_implies,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hall⟩; funext q; exact hall q
      · rintro rfl; exact ⟨hp, fun _ => rfl⟩
    rw [heq, Finset.card_singleton]
  · simp only [hp, ↓reduceIte]
    have heq : matchPar b p Finset.univ tgt = ∅ := by
      ext f
      simp only [matchPar, Finset.mem_filter, Finset.mem_univ, true_and, true_implies,
        Finset.notMem_empty, iff_false]
      rintro ⟨hfp, hall⟩
      have hft : f = tgt := by funext q; exact hall q
      exact hp (hft ▸ hfp)
    rw [heq, Finset.card_empty]

lemma card_matchPar_ne_univ (b : Nat) (p : Bool) (Q : Finset (Fin b)) (tgt : Fin b → Bool)
    (hne : Q ≠ Finset.univ) :
    (matchPar b p Q tgt).card = 2 ^ (b - 1 - Q.card) := by
  have hex : ∃ q₀ : Fin b, q₀ ∉ Q := by
    by_contra hall
    push Not at hall
    apply hne
    ext q
    simp [hall q]
  rcases hex with ⟨q₀, hq₀⟩
  let Rest : Finset (Fin b) := Finset.univ \ insert q₀ Q
  have hRest_card : Rest.card = b - 1 - Q.card := by
    have hins : (insert q₀ Q).card = Q.card + 1 := Finset.card_insert_of_notMem hq₀
    have hsub : insert q₀ Q ⊆ Finset.univ := Finset.subset_univ _
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    change Rest.card + (insert q₀ Q).card = (Finset.univ : Finset (Fin b)).card at hdiff
    rw [Finset.card_univ, Fintype.card_fin, hins] at hdiff
    omega
  let mkVec : ({q : Fin b // q ∈ Rest} → Bool) → (Fin b → Bool) := fun g =>
    let f₀ : Fin b → Bool := fun q =>
      if q ∈ Q then tgt q
      else if h : q ∈ Rest then g ⟨q, h⟩
      else false
    if blockPar b f₀ = p then f₀ else Function.update f₀ q₀ (!(f₀ q₀))
  have hmk_mem : ∀ g, mkVec g ∈ matchPar b p Q tgt := by
    intro g
    simp only [matchPar, Finset.mem_filter, Finset.mem_univ, true_and, mkVec]
    set f₀ : Fin b → Bool := fun q =>
      if q ∈ Q then tgt q else if h : q ∈ Rest then g ⟨q, h⟩ else false
    by_cases hp : blockPar b f₀ = p
    · simp only [hp, ↓reduceIte, true_and]
      intro q hq
      simp [f₀, hq]
    · simp only [hp, ↓reduceIte]
      refine ⟨?_, fun q hq => ?_⟩
      · rw [blockPar_update_not]
        cases h1 : blockPar b f₀ <;> cases p <;> simp_all
      · have hqne : q ≠ q₀ := fun h => hq₀ (h ▸ hq)
        rw [Function.update_of_ne hqne]
        simp [f₀, hq]
  have hmk_rest : ∀ (g : {q : Fin b // q ∈ Rest} → Bool) (q : {q : Fin b // q ∈ Rest}),
      mkVec g q.1 = g q := by
    intro g ⟨q, hqR⟩
    have hq_not_Q : q ∉ Q := by
      have := (Finset.mem_sdiff.mp hqR).2
      intro h; exact this (Finset.mem_insert_of_mem h)
    have hq_ne : q ≠ q₀ := by
      have := (Finset.mem_sdiff.mp hqR).2
      intro h; exact this (h ▸ Finset.mem_insert_self q₀ Q)
    dsimp only [mkVec]
    set f₀ : Fin b → Bool := fun r =>
      if r ∈ Q then tgt r else if h : r ∈ Rest then g ⟨r, h⟩ else false
    by_cases hp : blockPar b f₀ = p
    · simp only [hp, ↓reduceIte]; simp [f₀, hq_not_Q, hqR]
    · simp only [hp, ↓reduceIte, Function.update_of_ne hq_ne]; simp [f₀, hq_not_Q, hqR]
  let e : {f : Fin b → Bool // f ∈ matchPar b p Q tgt} ≃ ({q : Fin b // q ∈ Rest} → Bool) :=
    { toFun := fun f q => f.1 q.1
      invFun := fun g => ⟨mkVec g, hmk_mem g⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        dsimp only
        rcases (Finset.mem_filter.mp hf).2 with ⟨hf_par, hf_Q⟩
        rcases (Finset.mem_filter.mp (hmk_mem (fun q => f q.1))).2 with ⟨hmk_par, hmk_Q⟩
        apply eq_of_agree_ne_and_blockPar (q₀ := q₀)
        · intro q hqne
          by_cases hqQ : q ∈ Q
          · rw [hmk_Q q hqQ, hf_Q q hqQ]
          · have hqR : q ∈ Rest := by
              simp [Rest, hqne, hqQ]
            exact hmk_rest (fun r => f r.1) ⟨q, hqR⟩
        · exact hmk_par.trans hf_par.symm
      right_inv := by
        intro g
        funext q
        exact hmk_rest g q }
  rw [← Fintype.card_coe (matchPar b p Q tgt), Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, hRest_card]

lemma div_lt_five {b : Nat} (j : Fin (5 * b)) : j.val / b < 5 :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (mul_comm 5 b))

def sampleSet (b : Nat) : Finset (Fin 12 × (Fin 5 → Fin b → Bool)) :=
  Finset.univ.filter (fun s => ∀ a : Fin 5, blockPar b (s.2 a) = pat s.1 a)

def toWord (b : Nat) (s : Fin 12 × (Fin 5 → Fin b → Bool)) : Fin (5 * b) → Bool :=
  fun j => s.2 ⟨j.val / b, div_lt_five j⟩ ⟨j.val % b, Nat.mod_lt _ (by have := j.isLt; omega)⟩

lemma block_card_toWord {b : Nat} (hb : 0 < b) (s : Fin 12 × (Fin 5 → Fin b → Bool)) (a : Fin 5) :
    (Finset.univ.filter (fun j : Fin (5 * b) => j.val / b = a.val ∧ toWord b s j = true)).card =
      (Finset.univ.filter (fun q : Fin b => s.2 a q = true)).card := by
  let emb : Fin b → Fin (5 * b) := fun q => ⟨a.val * b + q.val, by
    have ha := a.isLt; have hq := q.isLt
    have hmul : (a.val + 1) * b ≤ 5 * b := Nat.mul_le_mul_right b (by omega)
    nlinarith⟩
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only [emb] at this
    omega
  have heq : Finset.univ.filter (fun j : Fin (5 * b) => j.val / b = a.val ∧ toWord b s j = true) =
      (Finset.univ.filter (fun q : Fin b => s.2 a q = true)).image emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hdiv, htrue⟩
      let q : Fin b := ⟨j.val % b, Nat.mod_lt _ hb⟩
      refine ⟨q, ?_, ?_⟩
      · simp only [toWord] at htrue
        have ha_eq : (⟨j.val / b, div_lt_five j⟩ : Fin 5) = a := Fin.ext hdiv
        rwa [ha_eq] at htrue
      · apply Fin.ext
        dsimp only [emb, q]
        have := Nat.div_add_mod j.val b
        rw [hdiv] at this
        nlinarith
    · rintro ⟨q, hq, rfl⟩
      have hdiv : (a.val * b + q.val) / b = a.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
      have hmod : (a.val * b + q.val) % b = q.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
      refine ⟨hdiv, ?_⟩
      dsimp only [toWord, emb]
      have ha_eq : (⟨(a.val * b + q.val) / b, div_lt_five (emb q)⟩ : Fin 5) = a := Fin.ext hdiv
      have hq_eq : (⟨(a.val * b + q.val) % b, Nat.mod_lt _ hb⟩ : Fin b) = q := Fin.ext hmod
      rw [ha_eq, hq_eq]
      exact hq
  rw [heq, Finset.card_image_of_injective _ hemb_inj]

lemma sampleSet_card {b : Nat} (hb : 1 ≤ b) :
    (sampleSet b).card = 12 * (2 ^ (b - 1)) ^ 5 := by
  have hfib : (sampleSet b).card = Finset.univ.sum (fun r : Fin 12 =>
      ((sampleSet b).filter (fun s => s.1 = r)).card) :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := sampleSet b) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  have heach : ∀ r : Fin 12,
      ((sampleSet b).filter (fun s => s.1 = r)).card = (2 ^ (b - 1)) ^ 5 := by
    intro r
    let P := Fintype.piFinset (fun a : Fin 5 => matchPar b (pat r a) ∅ (fun _ => false))
    have hbij : (sampleSet b).filter (fun s => s.1 = r) = P.image (fun f => (r, f)) := by
      ext ⟨r', f⟩
      simp only [sampleSet, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fintype.mem_piFinset, matchPar, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        and_true, Prod.mk.injEq]
      constructor
      · rintro ⟨hpar, rfl⟩; exact ⟨f, hpar, rfl, rfl⟩
      · rintro ⟨f', hpar, rfl, rfl⟩; exact ⟨hpar, rfl⟩
    rw [hbij, Finset.card_image_of_injOn (fun f1 _ f2 _ h => congrArg Prod.snd h),
      Fintype.card_piFinset]
    have hne : (∅ : Finset (Fin b)) ≠ Finset.univ := by
      intro h
      have h0 : (⟨0, by omega⟩ : Fin b) ∈ (∅ : Finset (Fin b)) := by rw [h]; exact Finset.mem_univ _
      exact Finset.notMem_empty _ h0
    have hprod : ∀ a : Fin 5, (matchPar b (pat r a) ∅ (fun _ => false)).card = 2 ^ (b - 1) := by
      intro a
      rw [card_matchPar_ne_univ b (pat r a) ∅ _ hne]
      simp
    rw [Finset.prod_congr rfl (fun a _ => hprod a), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun r _ => heach r), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

lemma sampleSet_unif {b : Nat} (hb : 1 ≤ b) (J : Finset (Fin (5 * b))) (hJ : J.card ≤ 3 * b - 1)
    (tgt : Fin (5 * b) → Bool) :
    2 ^ J.card *
      ((sampleSet b).filter (fun s => ∀ j ∈ J, toWord b s j = tgt j)).card =
      (sampleSet b).card := by
  have hb_pos : 0 < b := by omega
  let emb : Fin 5 → Fin b → Fin (5 * b) := fun a q => ⟨a.val * b + q.val, by
    have ha := a.isLt; have hq := q.isLt
    have hmul : (a.val + 1) * b ≤ 5 * b := Nat.mul_le_mul_right b (by omega)
    nlinarith⟩
  let Ja : Fin 5 → Finset (Fin b) := fun a => Finset.univ.filter (fun q : Fin b => emb a q ∈ J)
  let tgta : Fin 5 → Fin b → Bool := fun a q => tgt (emb a q)
  have hsum_Ja : Finset.univ.sum (fun a : Fin 5 => (Ja a).card) = J.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun j : Fin (5 * b) => (⟨j.val / b, div_lt_five j⟩ : Fin 5))
      (s := J) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    apply Finset.sum_congr rfl
    intro a _
    have hemb_inj : Function.Injective (emb a) := by
      intro q₁ q₂ h
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp only [emb] at this
      omega
    have hfeq : J.filter (fun j : Fin (5 * b) =>
        (⟨j.val / b, div_lt_five j⟩ : Fin 5) = a) = (Ja a).image (emb a) := by
      ext j
      simp only [Ja, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjJ, hdiv⟩
        have hdiv_val : j.val / b = a.val := congrArg Fin.val hdiv
        have heq : emb a ⟨j.val % b, Nat.mod_lt _ hb_pos⟩ = j := by
          apply Fin.ext; dsimp only [emb]
          have := Nat.div_add_mod j.val b
          rw [hdiv_val] at this; nlinarith
        exact ⟨⟨j.val % b, Nat.mod_lt _ hb_pos⟩, heq.symm ▸ hjJ, heq⟩
      · rintro ⟨q, hqJ, rfl⟩
        refine ⟨hqJ, Fin.ext ?_⟩
        dsimp only [emb]
        rw [Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    rw [hfeq, Finset.card_image_of_injective _ hemb_inj]
  let Full : Finset (Fin 5) := Finset.univ.filter (fun a : Fin 5 => Ja a = Finset.univ)
  let Part : Finset (Fin 5) := Finset.univ \ Full
  have hFull_card_le : Full.card ≤ 2 := by
    have h1 : Full.card * b ≤ Finset.univ.sum (fun a : Fin 5 => (Ja a).card) := by
      calc Full.card * b = Full.sum (fun _ => b) := by simp
        _ = Full.sum (fun a => (Ja a).card) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [(Finset.mem_filter.mp ha).2, Finset.card_univ, Fintype.card_fin]
        _ ≤ Finset.univ.sum (fun a : Fin 5 => (Ja a).card) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [hsum_Ja] at h1
    by_contra hgt
    have h3 : 3 ≤ Full.card := by omega
    have h3b : 3 * b ≤ Full.card * b := Nat.mul_le_mul_right b h3
    omega
  set T := (sampleSet b).filter (fun s => ∀ j ∈ J, toWord b s j = tgt j)
  have hT_fib : T.card = Finset.univ.sum (fun r : Fin 12 => (T.filter (fun s => s.1 = r)).card) :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have hT_each : ∀ r : Fin 12,
      (T.filter (fun s => s.1 = r)).card =
        (if ∀ a ∈ Full, pat r a = blockPar b (tgta a) then 1 else 0) *
          Part.prod (fun a => 2 ^ (b - 1 - (Ja a).card)) := by
    intro r
    let P := Fintype.piFinset (fun a : Fin 5 => matchPar b (pat r a) (Ja a) (tgta a))
    have hbij : T.filter (fun s => s.1 = r) = P.image (fun f => (r, f)) := by
      ext ⟨r', f⟩
      simp only [T, sampleSet, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fintype.mem_piFinset, matchPar, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hpar, hJeq⟩, rfl⟩
        refine ⟨f, fun a => ⟨hpar a, fun q hq => ?_⟩, rfl, rfl⟩
        have hmem : emb a q ∈ J := (Finset.mem_filter.mp hq).2
        have hev := hJeq (emb a q) hmem
        have hdiv : (emb a q).val / b = a.val := by
          dsimp only [emb]
          rw [Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
        have hmod : (emb a q).val % b = q.val := by
          dsimp only [emb]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
        dsimp only [toWord] at hev
        have ha_eq : (⟨(emb a q).val / b, div_lt_five (emb a q)⟩ : Fin 5) = a := Fin.ext hdiv
        have hq_eq : (⟨(emb a q).val % b, Nat.mod_lt _ hb_pos⟩ : Fin b) = q := Fin.ext hmod
        rw [ha_eq, hq_eq] at hev
        exact hev
      · rintro ⟨f', hmatch, rfl, rfl⟩
        refine ⟨⟨fun a => (hmatch a).1, fun j hjJ => ?_⟩, rfl⟩
        let a : Fin 5 := ⟨j.val / b, div_lt_five j⟩
        let q : Fin b := ⟨j.val % b, Nat.mod_lt _ hb_pos⟩
        have hemb_eq : emb a q = j := by
          apply Fin.ext; dsimp only [emb, a, q]
          have := Nat.div_add_mod j.val b; nlinarith
        have hqJa : q ∈ Ja a := by
          simp only [Ja, Finset.mem_filter, Finset.mem_univ, true_and, hemb_eq]
          exact hjJ
        have hfq := (hmatch a).2 q hqJa
        simp only [tgta, hemb_eq] at hfq
        exact hfq
    rw [hbij, Finset.card_image_of_injOn (fun f1 _ f2 _ h => congrArg Prod.snd h),
      Fintype.card_piFinset]
    have hsplit : (Finset.univ : Finset (Fin 5)) = Full ∪ Part :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ Full)).symm
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
    have hPart_prod : Part.prod (fun a => (matchPar b (pat r a) (Ja a) (tgta a)).card) =
        Part.prod (fun a => 2 ^ (b - 1 - (Ja a).card)) := by
      apply Finset.prod_congr rfl
      intro a ha
      have hne : Ja a ≠ Finset.univ := by
        intro heq
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩)
      exact card_matchPar_ne_univ b (pat r a) (Ja a) (tgta a) hne
    have hFull_prod : Full.prod (fun a => (matchPar b (pat r a) (Ja a) (tgta a)).card) =
        if ∀ a ∈ Full, pat r a = blockPar b (tgta a) then 1 else 0 := by
      split_ifs with hall
      · apply Finset.prod_eq_one
        intro a ha
        have hJa : Ja a = Finset.univ := (Finset.mem_filter.mp ha).2
        rw [hJa, card_matchPar_univ]
        simp [(hall a ha).symm]
      · push Not at hall
        rcases hall with ⟨a, ha, hne⟩
        apply Finset.prod_eq_zero ha
        have hJa : Ja a = Finset.univ := (Finset.mem_filter.mp ha).2
        rw [hJa, card_matchPar_univ]
        simp [Ne.symm hne]
    rw [hFull_prod, hPart_prod]
  rw [hT_fib, Finset.sum_congr rfl (fun r _ => hT_each r), ← Finset.sum_mul]
  have hsum_r : Finset.univ.sum (fun r : Fin 12 =>
      if ∀ a ∈ Full, pat r a = blockPar b (tgta a) then 1 else 0) =
      (Finset.univ.filter (fun r : Fin 12 => ∀ a ∈ Full, pat r a = blockPar b (tgta a))).card := by
    rw [Finset.card_filter]
  rw [hsum_r]
  have hpowJ : 2 ^ J.card =
      2 ^ Full.card * Full.prod (fun _ => 2 ^ (b - 1)) * Part.prod (fun a => 2 ^ (Ja a).card) := by
    have hsplit : (Finset.univ : Finset (Fin 5)) = Full ∪ Part :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ Full)).symm
    have hFsum : Full.sum (fun a => (Ja a).card) = Full.card * b := by
      calc Full.sum (fun a => (Ja a).card) = Full.sum (fun _ => b) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [(Finset.mem_filter.mp ha).2, Finset.card_univ, Fintype.card_fin]
        _ = Full.card * b := by simp
    have hFull_pow : 2 ^ (Full.card * b) = 2 ^ Full.card * Full.prod (fun _ => 2 ^ (b - 1)) := by
      rw [Finset.prod_const]
      have hbe : b = 1 + (b - 1) := by omega
      conv_lhs => rw [hbe, mul_add, mul_one, pow_add, mul_comm Full.card (b - 1), pow_mul]
    have hPart_pow : 2 ^ Part.sum (fun a => (Ja a).card) = Part.prod (fun a => 2 ^ (Ja a).card) :=
      (Finset.prod_pow_eq_pow_sum Part (fun a => (Ja a).card) 2).symm
    calc 2 ^ J.card = 2 ^ (Finset.univ.sum (fun a : Fin 5 => (Ja a).card)) := by rw [hsum_Ja]
      _ = 2 ^ (Full.sum (fun a => (Ja a).card) + Part.sum (fun a => (Ja a).card)) := by
          rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      _ = 2 ^ (Full.card * b) * 2 ^ (Part.sum (fun a => (Ja a).card)) := by rw [pow_add, hFsum]
      _ = 2 ^ Full.card * Full.prod (fun _ => 2 ^ (b - 1)) * Part.prod (fun a => 2 ^ (Ja a).card) := by
          rw [hFull_pow, hPart_pow]
  rw [hpowJ, sampleSet_card hb]
  have hpat := pat_indep Full hFull_card_le (fun a => blockPar b (tgta a))
  have hPart_comb : Part.prod (fun a => 2 ^ (Ja a).card) * Part.prod (fun a => 2 ^ (b - 1 - (Ja a).card)) =
      Part.prod (fun _ => 2 ^ (b - 1)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a ha
    have hlt : (Ja a).card < b := by
      have hle : (Ja a).card ≤ b := by
        calc (Ja a).card ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_univ _
          _ = b := by simp
      have hne : Ja a ≠ Finset.univ := by
        intro heq
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩)
      by_contra hge
      have heq_card : (Ja a).card = (Finset.univ : Finset (Fin b)).card := by simp; omega
      exact hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega))
    rw [← pow_add]
    exact congrArg (2 ^ ·) (by omega)
  have hFullPart : Full.prod (fun _ => 2 ^ (b - 1)) * Part.prod (fun _ => 2 ^ (b - 1)) = (2 ^ (b - 1)) ^ 5 := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Full),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set A1 := 2 ^ Full.card
  set A2 := Full.prod (fun _ => 2 ^ (b - 1))
  set A3 := Part.prod (fun a => 2 ^ (Ja a).card)
  set A4 := (Finset.univ.filter (fun r : Fin 12 => ∀ a ∈ Full, pat r a = blockPar b (tgta a))).card
  set A5 := Part.prod (fun a => 2 ^ (b - 1 - (Ja a).card))
  calc A1 * A2 * A3 * (A4 * A5)
      = (A1 * A4) * (A2 * (A3 * A5)) := by ring
    _ = 12 * (A2 * Part.prod (fun _ => 2 ^ (b - 1))) := by rw [hpat, hPart_comb]
    _ = 12 * (2 ^ (b - 1)) ^ 5 := by rw [hFullPart]

def targetWord {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (s : Bool) (i : Fin n) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun l : Fin (2 * k) =>
    ∃ j ∈ keep s i, l.val = 2 * j.val + (if code i j then 1 else 0))

lemma targetWord_eq_image {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (s : Bool) (i : Fin n) :
    targetWord code keep s i = (keep s i).image (lit k (ofBits k (code i))) := by
  ext l
  simp only [targetWord, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Fin.ext_iff, lit, testBit_ofBits]
  constructor
  · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, hlv.symm⟩
  · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, hlv.symm⟩

lemma targetWord_card {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (s : Bool) (i : Fin n) :
    (targetWord code keep s i).card = (keep s i).card := by
  rw [targetWord_eq_image, Finset.card_image_of_injective _ (lit_injective k _)]

lemma targetWord_subset_word {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (s : Bool) (i : Fin n) :
    targetWord code keep s i ⊆ word k (ofBits k (code i)) := by
  rw [targetWord_eq_image, word_eq_image_lit]
  exact Finset.image_subset_image (Finset.subset_univ _)

lemma targetWord_univ_eq_word {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (s : Bool) (i : Fin n)
    (huniv : keep s i = Finset.univ) :
    targetWord code keep s i = word k (ofBits k (code i)) := by
  rw [targetWord_eq_image, huniv, word_eq_image_lit]

lemma not_targetWord_subset_word_of_ne {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    {i z : Fin n} (hne : i ≠ z) :
    ¬ (targetWord code keep false i ⊆ word k (ofBits k (code z))) := by
  intro hsub
  rcases hsep i z hne with ⟨j, hj, _, hcode⟩
  have hmem : lit k (ofBits k (code i)) j ∈ word k (ofBits k (code z)) := by
    apply hsub
    rw [targetWord_eq_image]
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  rw [mem_word_iff_eq_lit, coord_lit] at hmem
  have hval := congrArg Fin.val hmem
  simp only [lit, testBit_ofBits] at hval
  cases h1 : code i j <;> cases h2 : code z j <;> simp [h1, h2] at hval hcode

def oddBlocks (b : Nat) (x : Fin (5 * b) → Bool) : Finset (Fin 5) :=
  Finset.univ.filter (fun a : Fin 5 =>
    (Finset.univ.filter (fun j : Fin (5 * b) => j.val / b = a.val ∧ x j = true)).card % 2 = 1)

lemma odd_block_preserved_of_flip {b : Nat} (x : Fin (5 * b) → Bool)
    (j : Fin (5 * b)) (a : Fin 5) (hne : j.val / b ≠ a.val) :
    (Finset.univ.filter (fun i : Fin (5 * b) => i.val / b = a.val ∧ Function.update x j (!(x j)) i = true)) =
      Finset.univ.filter (fun i : Fin (5 * b) => i.val / b = a.val ∧ x i = true) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hij : i = j
  · subst hij; simp [hne]
  · simp [Function.update_of_ne hij]

lemma odd_block_flipped_of_flip {b : Nat} (x : Fin (5 * b) → Bool) (j : Fin (5 * b)) :
    let a : Fin 5 := ⟨j.val / b, div_lt_five j⟩
    (Finset.univ.filter (fun i : Fin (5 * b) => i.val / b = a.val ∧ Function.update x j (!(x j)) i = true)).card % 2 ≠
      (Finset.univ.filter (fun i : Fin (5 * b) => i.val / b = a.val ∧ x i = true)).card % 2 := by
  dsimp only
  let S := Finset.univ.filter (fun i : Fin (5 * b) => i.val / b = j.val / b ∧ x i = true)
  let S' := Finset.univ.filter (fun i : Fin (5 * b) => i.val / b = j.val / b ∧ Function.update x j (!(x j)) i = true)
  change S'.card % 2 ≠ S.card % 2
  by_cases hxj : x j = true
  · have hmem : j ∈ S := by simp [S, hxj]
    have hSeq : S' = S.erase j := by
      ext i
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hij : i = j
      · subst hij; simp [hxj]
      · simp [hij]
    have hcard : S'.card + 1 = S.card := by rw [hSeq, Finset.card_erase_add_one hmem]
    omega
  · have hxjf : x j = false := Bool.eq_false_iff.mpr hxj
    have hnot : j ∉ S := by simp [S, hxjf]
    have hSeq : S' = insert j S := by
      ext i
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hij : i = j
      · subst hij; simp [hxjf]
      · simp [hij]
    have hcard : S'.card = S.card + 1 := by rw [hSeq, Finset.card_insert_of_notMem hnot]
    omega

lemma mem_keep_of_flip_in_code {b n : Nat} (code : Fin n → Fin (5 * b) → Bool)
    (keep : Bool → Fin n → Finset (Fin (5 * b)))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    (i : Fin n) (j : Fin (5 * b))
    (hflip : ∃ z : Fin n, code z = Function.update (code i) j (!(code i j))) :
    j ∈ keep false i := by
  rcases hflip with ⟨z, hz⟩
  have hne : i ≠ z := by
    intro h
    subst h
    have h1 := congrFun hz j
    simp at h1
  rcases hsep i z hne with ⟨j', hj', _, hdiff⟩
  have hjj' : j' = j := by
    by_contra hne'
    have h1 := congrFun hz j'
    rw [Function.update_of_ne hne'] at h1
    exact hdiff h1.symm
  rwa [← hjj']

lemma keep_univ_of_two_odd {b n : Nat} (code : Fin n → Fin (5 * b) → Bool)
    (hcode_odd : ∀ x : Fin (5 * b) → Bool,
      (∃ a : Fin 5, ((Finset.univ.filter (fun j : Fin (5 * b) =>
        j.val / b = a.val ∧ x j = true)).card % 2 = 1)) → ∃ i, code i = x)
    (keep : Bool → Fin n → Finset (Fin (5 * b)))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    (i : Fin n) (h2 : 2 ≤ (oddBlocks b (code i)).card) :
    keep false i = Finset.univ := by
  ext j
  simp only [Finset.mem_univ, iff_true]
  apply mem_keep_of_flip_in_code code keep hsep i j
  apply hcode_odd
  have hex : ∃ a ∈ oddBlocks b (code i), a ≠ (⟨j.val / b, div_lt_five j⟩ : Fin 5) := by
    by_contra hall
    push Not at hall
    have hsub : oddBlocks b (code i) ⊆ {⟨j.val / b, div_lt_five j⟩} := by
      intro a ha
      exact Finset.mem_singleton.mpr (hall a ha)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  rcases hex with ⟨a, ha_odd, ha_ne⟩
  refine ⟨a, ?_⟩
  have hne_val : j.val / b ≠ a.val := fun h => ha_ne (Fin.ext h.symm)
  rw [odd_block_preserved_of_flip (code i) j a hne_val]
  exact (Finset.mem_filter.mp ha_odd).2

lemma card_keep_ge_two {b n : Nat} (hb : 6 ≤ b) (code : Fin n → Fin (5 * b) → Bool)
    (hcode_odd : ∀ x : Fin (5 * b) → Bool,
      (∃ a : Fin 5, ((Finset.univ.filter (fun j : Fin (5 * b) =>
        j.val / b = a.val ∧ x j = true)).card % 2 = 1)) → ∃ i, code i = x)
    (keep : Bool → Fin n → Finset (Fin (5 * b)))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    (i : Fin n) :
    2 ≤ (keep false i).card := by
  by_cases hne : (oddBlocks b (code i)).Nonempty
  · rcases hne with ⟨a₀, ha₀⟩
    let a₁ : Fin 5 := if a₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have ha₁_ne : a₁.val ≠ a₀.val := by
      have := a₀.isLt
      by_cases h0 : a₀.val = 0
      · simp [a₁, h0]
      · simp [a₁, h0]; omega
    let j₁ : Fin (5 * b) := ⟨a₁.val * b, by have := a₁.isLt; nlinarith⟩
    let j₂ : Fin (5 * b) := ⟨a₁.val * b + 1, by have := a₁.isLt; nlinarith⟩
    have hj_ne : j₁ ≠ j₂ := by
      intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
    have hj₁_div : j₁.val / b = a₁.val := by
      dsimp only [j₁]; rw [Nat.mul_div_cancel _ (by omega)]
    have hj₂_div : j₂.val / b = a₁.val := by
      dsimp only [j₂]
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : 1 < b), Nat.add_zero]
    have hj₁_mem : j₁ ∈ keep false i := by
      apply mem_keep_of_flip_in_code code keep hsep i j₁
      apply hcode_odd
      refine ⟨a₀, ?_⟩
      rw [odd_block_preserved_of_flip (code i) j₁ a₀ (by omega)]
      exact (Finset.mem_filter.mp ha₀).2
    have hj₂_mem : j₂ ∈ keep false i := by
      apply mem_keep_of_flip_in_code code keep hsep i j₂
      apply hcode_odd
      refine ⟨a₀, ?_⟩
      rw [odd_block_preserved_of_flip (code i) j₂ a₀ (by omega)]
      exact (Finset.mem_filter.mp ha₀).2
    have hsub : ({j₁, j₂} : Finset (Fin (5 * b))) ⊆ keep false i := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption
    calc 2 = ({j₁, j₂} : Finset (Fin (5 * b))).card := (Finset.card_pair hj_ne).symm
      _ ≤ (keep false i).card := Finset.card_le_card hsub
  · have hzero : ∀ a : Fin 5,
        (Finset.univ.filter (fun j : Fin (5 * b) => j.val / b = a.val ∧ code i j = true)).card % 2 = 0 := by
      intro a
      have hnot : a ∉ oddBlocks b (code i) := fun h => hne ⟨a, h⟩
      simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      omega
    let j₁ : Fin (5 * b) := ⟨0, by omega⟩
    let j₂ : Fin (5 * b) := ⟨1, by omega⟩
    have hj_ne : j₁ ≠ j₂ := by intro h; have := congrArg Fin.val h; simp [j₁, j₂] at this
    have hj_mem : ∀ j : Fin (5 * b), j ∈ keep false i := by
      intro j
      apply mem_keep_of_flip_in_code code keep hsep i j
      apply hcode_odd
      let a : Fin 5 := ⟨j.val / b, div_lt_five j⟩
      refine ⟨a, ?_⟩
      have hflip := odd_block_flipped_of_flip (code i) j
      have h0 := hzero a
      dsimp only [a] at hflip h0 ⊢
      omega
    have hsub : ({j₁, j₂} : Finset (Fin (5 * b))) ⊆ keep false i := by
      intro j _; exact hj_mem j
    calc 2 = ({j₁, j₂} : Finset (Fin (5 * b))).card := (Finset.card_pair hj_ne).symm
      _ ≤ (keep false i).card := Finset.card_le_card hsub

lemma lower_bound_main {b u n d : Nat} (hb : 6 ≤ b)
    (hmin : ∀ s, (∃ C : Circuit, C.size ≤ s ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ (5 * b)), ∃ w : Nat, supp (5 * b) C w = word (5 * b) x) → u ≤ s)
    (code : Fin n → Fin (5 * b) → Bool)
    (hcode_odd : ∀ x : Fin (5 * b) → Bool,
      (∃ a : Fin 5, ((Finset.univ.filter (fun j : Fin (5 * b) =>
        j.val / b = a.val ∧ x j = true)).card % 2 = 1)) → ∃ i, code i = x)
    (keep : Bool → Fin n → Finset (Fin (5 * b)))
    (hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    (D : Circuit) (hD_sz : D.size ≤ d)
    (hD_or2 : IsOr2 D)
    (hD_ev : ∀ i : Fin n, ∃ w : Nat, supp (5 * b) D w = targetWord code keep false i) :
    n + (u - 2 ^ (5 * b)) ≤ d := by
  let k := 5 * b
  let t := 3 * b - 1
  have hk2 : 2 ≤ k := by omega
  have hu_le : u ≤ 2 ^ k + 2 ^ t := u_le_two_pow_add_bound hb hmin
  have hex_out : ∀ i : Fin n, ∃ p : Nat, p < D.size ∧
      supp k D (2 * k + p) = targetWord code keep false i := by
    intro i
    rcases hD_ev i with ⟨w, hw⟩
    have hcard : 2 ≤ (supp k D w).card := by
      rw [hw, targetWord_card]
      exact card_keep_ge_two hb code hcode_odd keep hsep i
    have hbounds := wire_of_supp_card_ge_two hcard
    exact ⟨w - 2 * k, by omega, by simpa [Nat.add_sub_cancel' hbounds.1] using hw⟩
  let outVal : Fin n → Nat := fun i => Nat.find (hex_out i)
  have hout_lt : ∀ i : Fin n, outVal i < D.size := fun i => (Nat.find_spec (hex_out i)).1
  have hout_supp : ∀ i : Fin n, supp k D (2 * k + outVal i) = targetWord code keep false i :=
    fun i => (Nat.find_spec (hex_out i)).2
  have hout_min : ∀ (i : Fin n) (p : Nat), p < outVal i →
      supp k D (2 * k + p) ≠ targetWord code keep false i := by
    intro i p hp heq
    exact Nat.find_min (hex_out i) hp ⟨lt_trans hp (hout_lt i), heq⟩
  let outFin : Fin n → Fin D.size := fun i => ⟨outVal i, hout_lt i⟩
  have hout_inj : Function.Injective outFin := by
    intro i z h
    by_contra hne
    have hv : outVal i = outVal z := congrArg Fin.val h
    have heq : targetWord code keep false i = targetWord code keep false z := by
      rw [← hout_supp i, ← hout_supp z, hv]
    have hsub : targetWord code keep false i ⊆ word k (ofBits k (code z)) := by
      rw [heq]; exact targetWord_subset_word code keep false z
    exact not_targetWord_subset_word_of_ne code keep hsep hne hsub
  let OutSet : Finset (Fin D.size) := Finset.univ.image outFin
  have hOut_card : OutSet.card = n := by
    rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ, Fintype.card_fin]
  let Helpers : Finset (Fin D.size) := Finset.univ \ OutSet
  have hdisj_OH : Disjoint OutSet Helpers := Finset.disjoint_sdiff
  have hunion_OH : OutSet ∪ Helpers = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hD_split : n + Helpers.card = D.size := by
    rw [← hOut_card, ← Finset.card_union_of_disjoint hdisj_OH, hunion_OH, Finset.card_univ,
      Fintype.card_fin]
  have hcharge_ex : ∀ z : Fin n, 2 ≤ (oddBlocks b (code z)).card →
      ∃ ch : Fin D.size → Nat,
        u - 2 ^ k ≤ Helpers.sum ch ∧
        ∀ p ∈ Helpers, 0 < ch p →
          supp k D (2 * k + p.val) ⊆ word k (ofBits k (code z)) ∧
          ch p ≤ 2 ^ min (supp k D (2 * k + p.val)).card t := by
    intro z hz2
    let x := ofBits k (code z)
    have hkeep_univ : keep false z = Finset.univ :=
      keep_univ_of_two_odd code hcode_odd keep hsep z hz2
    have hout_z_word : supp k D (2 * k + outVal z) = word k x := by
      rw [hout_supp z, targetWord_univ_eq_word code keep false z hkeep_univ]
    have hcov : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        lit k x j ∈ supp k D (2 * k + outVal z) := by
      intro j _
      rw [hout_z_word]
      exact lit_mem_word k x j
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases trace_ltree hD_or2 x (2 * k + outVal z) Finset.univ huniv_ne
      (by rw [hout_z_word]) hcov with ⟨T, hT_univ, hT_val⟩
    have hproper_ge : u - 2 ^ k ≤ T.toBTree.properCost :=
      properCost_ge_of_min hk2 hmin T.toBTree (LTree.validFor_toBTree_valid hT_val) hT_univ
    cases T with
    | leaf j =>
      have hc : ({j} : Finset (Fin k)).card = (Finset.univ : Finset (Fin k)).card :=
        congrArg Finset.card hT_univ
      simp at hc
      omega
    | node p_root L R =>
      rcases hT_val with ⟨hproot_le, hproot_sub, hLR_disj, hproot_cov, w₁, hw₁, w₂, hw₂, hL_val, hR_val⟩
      have hproot_eq : p_root.val = outVal z := by
        have hsupp_eq : supp k D (2 * k + p_root.val) = targetWord code keep false z := by
          rw [targetWord_univ_eq_word code keep false z hkeep_univ]
          apply Finset.Subset.antisymm hproot_sub
          intro i hi
          rw [mem_word_iff_eq_lit] at hi
          rw [hi]
          apply hproot_cov (coord i)
          have : L.coords ∪ R.coords = Finset.univ := hT_univ
          rw [this]
          exact Finset.mem_univ _
        by_contra hne
        have hlt : p_root.val < outVal z := by omega
        exact hout_min z p_root.val hlt hsupp_eq
      let rawCh : Fin D.size → Nat := fun p => L.gateCost p + R.gateCost p
      have hraw_prop : ∀ p : Fin D.size, 0 < rawCh p →
          p ∈ Helpers ∧
          supp k D (2 * k + p.val) ⊆ word k x ∧
          rawCh p ≤ 2 ^ (supp k D (2 * k + p.val)).card := by
        intro p hpos
        have hbound_LR : 2 * k + p.val < 2 * k + outVal z ∧
            supp k D (2 * k + p.val) ⊆ word k x ∧
            rawCh p ≤ 2 ^ (supp k D (2 * k + p.val)).card := by
          set U := (supp k D (2 * k + p.val)).image coord
          have hcard_disj :
              (L.coords ∩ U).card + (R.coords ∩ U).card ≤ U.card := by
            rw [← Finset.card_union_of_disjoint
              (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hLR_disj)]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          by_cases hLp : 0 < L.gateCost p <;> by_cases hRp : 0 < R.gateCost p
          · rcases LTree.gateCost_bound p hL_val hLp with ⟨hp1, hsub, hm1, hb1⟩
            rcases LTree.gateCost_bound p hR_val hRp with ⟨_, _, hm2, hb2⟩
            have hUcard : U.card = (supp k D (2 * k + p.val)).card :=
              card_image_coord_of_subset_word hsub
            refine ⟨by omega, hsub, ?_⟩
            calc rawCh p = L.gateCost p + R.gateCost p := rfl
              _ ≤ 2 ^ (L.coords ∩ U).card + 2 ^ (R.coords ∩ U).card := Nat.add_le_add hb1 hb2
              _ ≤ 2 ^ ((L.coords ∩ U).card + (R.coords ∩ U).card) := two_pow_add_le hm1 hm2
              _ ≤ 2 ^ U.card := Nat.pow_le_pow_right (by omega) hcard_disj
              _ = 2 ^ (supp k D (2 * k + p.val)).card := by rw [hUcard]
          · have hR0 : R.gateCost p = 0 := by omega
            rcases LTree.gateCost_bound p hL_val hLp with ⟨hp1, hsub, _, hb1⟩
            have hUcard : U.card = (supp k D (2 * k + p.val)).card :=
              card_image_coord_of_subset_word hsub
            refine ⟨by omega, hsub, ?_⟩
            calc rawCh p = L.gateCost p := by simp [rawCh, hR0]
              _ ≤ 2 ^ (L.coords ∩ U).card := hb1
              _ ≤ 2 ^ U.card := Nat.pow_le_pow_right (by omega) (by omega)
              _ = 2 ^ (supp k D (2 * k + p.val)).card := by rw [hUcard]
          · have hL0 : L.gateCost p = 0 := by omega
            rcases LTree.gateCost_bound p hR_val hRp with ⟨hp2, hsub, _, hb2⟩
            have hUcard : U.card = (supp k D (2 * k + p.val)).card :=
              card_image_coord_of_subset_word hsub
            refine ⟨by omega, hsub, ?_⟩
            calc rawCh p = R.gateCost p := by simp [rawCh, hL0]
              _ ≤ 2 ^ (R.coords ∩ U).card := hb2
              _ ≤ 2 ^ U.card := Nat.pow_le_pow_right (by omega) (by omega)
              _ = 2 ^ (supp k D (2 * k + p.val)).card := by rw [hUcard]
          · exfalso; dsimp only [rawCh] at hpos; omega
        rcases hbound_LR with ⟨hp_lt, hpsub, hple⟩
        have hp_help : p ∈ Helpers := by
          simp only [Helpers, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hp_out
          simp only [OutSet, Finset.mem_image, Finset.mem_univ, true_and] at hp_out
          rcases hp_out with ⟨i, hi_eq⟩
          have hi_val : outVal i = p.val := congrArg Fin.val hi_eq
          have hsub_i : targetWord code keep false i ⊆ word k (ofBits k (code z)) := by
            rw [← hout_supp i, hi_val]
            exact hpsub
          by_cases hiz : i = z
          · subst hiz; omega
          · exact not_targetWord_subset_word_of_ne code keep hsep hiz hsub_i
        exact ⟨hp_help, hpsub, hple⟩
      by_cases hbig : ∃ p : Fin D.size, 0 < rawCh p ∧ t ≤ (supp k D (2 * k + p.val)).card
      · rcases hbig with ⟨p₀, hp₀_pos, hp₀_big⟩
        rcases hraw_prop p₀ hp₀_pos with ⟨hp₀_help, hp₀_sub, _⟩
        refine ⟨fun p => if p = p₀ then 2 ^ t else 0, ?_, ?_⟩
        · rw [Finset.sum_ite_eq']
          simp only [hp₀_help, ↓reduceIte]
          exact Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hu_le)
        · intro p _ hch
          by_cases hpp₀ : p = p₀
          · subst hpp₀
            simp only [↓reduceIte, Nat.min_eq_right hp₀_big]
            exact ⟨hp₀_sub, le_refl _⟩
          · simp [hpp₀] at hch
      · push Not at hbig
        refine ⟨rawCh, ?_, ?_⟩
        · have hsum_all : Helpers.sum rawCh = Finset.univ.sum rawCh := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro p _ hp_not
            by_contra hne
            exact hp_not (hraw_prop p (Nat.pos_of_ne_zero hne)).1
          rw [hsum_all]
          have hsum_LR : Finset.univ.sum rawCh = (LTree.node p_root L R).toBTree.properCost := by
            simp only [rawCh, Finset.sum_add_distrib, LTree.sum_gateCost, LTree.toBTree,
              BTree.properCost]
          rw [hsum_LR]
          exact hproper_ge
        · intro p _ hpos
          rcases hraw_prop p hpos with ⟨_, hpsub, hple⟩
          have hlt : (supp k D (2 * k + p.val)).card < t := hbig p hpos
          rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
          exact ⟨hpsub, hple⟩
  set S_samp := sampleSet b
  have hm_pos : 0 < S_samp.card := by
    rw [sampleSet_card (by omega)]
    positivity
  have hsamp_odd2 : ∀ s ∈ S_samp, 2 ≤ (oddBlocks b (toWord b s)).card := by
    intro s hs
    have hpar : ∀ a : Fin 5, blockPar b (s.2 a) = pat s.1 a := (Finset.mem_filter.mp hs).2
    have hfeq : oddBlocks b (toWord b s) = Finset.univ.filter (fun a : Fin 5 => pat s.1 a = true) := by
      ext a
      simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [block_card_toWord (by omega) s a]
      have hpa := hpar a
      simp only [blockPar] at hpa
      rw [← hpa]
      simp
    rw [hfeq]
    exact pat_weight_ge_two s.1
  have hsamp_code : ∀ s ∈ S_samp, ∃ z : Fin n, code z = toWord b s := by
    intro s hs
    have h2 := hsamp_odd2 s hs
    rcases Finset.card_pos.mp (by omega : 0 < (oddBlocks b (toWord b s)).card) with ⟨a, ha⟩
    exact hcode_odd (toWord b s) ⟨a, (Finset.mem_filter.mp ha).2⟩
  let zOf : ∀ s, s ∈ S_samp → Fin n := fun s hs => Classical.choose (hsamp_code s hs)
  have hzOf_eq : ∀ s (hs : s ∈ S_samp), code (zOf s hs) = toWord b s :=
    fun s hs => Classical.choose_spec (hsamp_code s hs)
  let ch : ∀ s, s ∈ S_samp → Fin D.size → Nat := fun s hs =>
    Classical.choose (hcharge_ex (zOf s hs) (by rw [hzOf_eq s hs]; exact hsamp_odd2 s hs))
  have hch_sum : ∀ s (hs : s ∈ S_samp), u - 2 ^ k ≤ Helpers.sum (ch s hs) :=
    fun s hs => (Classical.choose_spec (hcharge_ex (zOf s hs) (by rw [hzOf_eq s hs]; exact hsamp_odd2 s hs))).1
  have hch_pt : ∀ s (hs : s ∈ S_samp) (p : Fin D.size), p ∈ Helpers → 0 < ch s hs p →
      supp k D (2 * k + p.val) ⊆ word k (ofBits k (toWord b s)) ∧
      ch s hs p ≤ 2 ^ min (supp k D (2 * k + p.val)).card t := by
    intro s hs p hp hpos
    have h := (Classical.choose_spec (hcharge_ex (zOf s hs) (by rw [hzOf_eq s hs]; exact hsamp_odd2 s hs))).2 p hp hpos
    refine ⟨?_, h.2⟩
    rw [← hzOf_eq s hs]
    exact h.1
  let ch0 : (Fin 12 × (Fin 5 → Fin b → Bool)) → Fin D.size → Nat := fun s p =>
    if hs : s ∈ S_samp then ch s hs p else 0
  have hcol_bound : ∀ p ∈ Helpers, S_samp.sum (fun s => ch0 s p) ≤ S_samp.card := by
    intro p hp
    let Act := S_samp.filter (fun s => 0 < ch0 s p)
    by_cases hAct : Act.Nonempty
    · rcases hAct with ⟨s₀, hs₀⟩
      have hs₀_mem : s₀ ∈ S_samp := (Finset.mem_filter.mp hs₀).1
      have hs₀_pos : 0 < ch s₀ hs₀_mem p := by
        have h := (Finset.mem_filter.mp hs₀).2
        simpa [ch0, hs₀_mem] using h
      have hsub0 : supp k D (2 * k + p.val) ⊆ word k (ofBits k (toWord b s₀)) :=
        (hch_pt s₀ hs₀_mem p hp hs₀_pos).1
      set sz := (supp k D (2 * k + p.val)).card
      set r := min sz t
      have hr_le_card : r ≤ ((supp k D (2 * k + p.val)).image coord).card := by
        rw [card_image_coord_of_subset_word hsub0]
        exact Nat.min_le_left sz t
      rcases Finset.exists_subset_card_eq hr_le_card with ⟨J, hJ_sub, hJ_card⟩
      have hAct_sub : Act ⊆ S_samp.filter (fun s => ∀ j ∈ J, toWord b s j = toWord b s₀ j) := by
        intro s hs
        have hs_mem : s ∈ S_samp := (Finset.mem_filter.mp hs).1
        have hs_pos : 0 < ch s hs_mem p := by
          have h := (Finset.mem_filter.mp hs).2
          simpa [ch0, hs_mem] using h
        have hsub_s : supp k D (2 * k + p.val) ⊆ word k (ofBits k (toWord b s)) :=
          (hch_pt s hs_mem p hp hs_pos).1
        refine Finset.mem_filter.mpr ⟨hs_mem, fun j hjJ => ?_⟩
        have htb := testBit_eq_of_subset_word hsub0 hsub_s j (hJ_sub hjJ)
        simpa [testBit_ofBits] using htb
      have hAct_card : 2 ^ r * Act.card ≤ S_samp.card := by
        have hun := sampleSet_unif (by omega : 1 ≤ b) J (by rw [hJ_card]; exact Nat.min_le_right sz t)
          (toWord b s₀)
        rw [hJ_card] at hun
        calc 2 ^ r * Act.card
            ≤ 2 ^ r * (S_samp.filter (fun s => ∀ j ∈ J, toWord b s j = toWord b s₀ j)).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hAct_sub)
          _ = S_samp.card := hun
      have hsum_act : S_samp.sum (fun s => ch0 s p) = Act.sum (fun s => ch0 s p) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro s hs hs_not
        simp only [Finset.mem_filter, hs, true_and] at hs_not
        omega
      calc S_samp.sum (fun s => ch0 s p)
          = Act.sum (fun s => ch0 s p) := hsum_act
        _ ≤ Act.sum (fun _ => 2 ^ r) := by
            apply Finset.sum_le_sum
            intro s hs
            have hs_mem : s ∈ S_samp := (Finset.mem_filter.mp hs).1
            have hs_pos : 0 < ch s hs_mem p := by
              have h := (Finset.mem_filter.mp hs).2
              simpa [ch0, hs_mem] using h
            simp only [ch0, hs_mem, ↓reduceDIte]
            exact (hch_pt s hs_mem p hp hs_pos).2
        _ = Act.card * 2 ^ r := by simp
        _ = 2 ^ r * Act.card := by ring
        _ ≤ S_samp.card := hAct_card
    · have hall0 : ∀ s ∈ S_samp, ch0 s p = 0 := by
        intro s hs
        by_contra hne
        exact hAct ⟨s, Finset.mem_filter.mpr ⟨hs, Nat.pos_of_ne_zero hne⟩⟩
      rw [Finset.sum_eq_zero hall0]
      exact Nat.zero_le _
  have hdouble : S_samp.card * (u - 2 ^ k) ≤ Helpers.card * S_samp.card := by
    calc S_samp.card * (u - 2 ^ k)
        = S_samp.sum (fun _ => u - 2 ^ k) := by simp
      _ ≤ S_samp.sum (fun s => Helpers.sum (ch0 s)) := by
          apply Finset.sum_le_sum
          intro s hs
          have h1 : Helpers.sum (ch0 s) = Helpers.sum (ch s hs) := by
            apply Finset.sum_congr rfl
            intro p _; simp [ch0, hs]
          rw [h1]
          exact hch_sum s hs
      _ = Helpers.sum (fun p => S_samp.sum (fun s => ch0 s p)) := Finset.sum_comm
      _ ≤ Helpers.sum (fun _ => S_samp.card) := Finset.sum_le_sum hcol_bound
      _ = Helpers.card * S_samp.card := by simp
  have hhelp_ge : u - 2 ^ k ≤ Helpers.card := by
    have : (u - 2 ^ k) * S_samp.card ≤ Helpers.card * S_samp.card := by linarith
    exact Nat.le_of_mul_le_mul_right this hm_pos
  dsimp only [k] at hhelp_ge
  omega

end

end PEqualNP.Outside.L_lib_25653_aux

theorem PEqualNP.Outside.L_lib_25653 : (
  let dec := fun (r budget : ℕ) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ budget ∧
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
      ∀ x : Fin (2 ^ r), ∃ w : ℕ, ∀ i : Fin (2 * r),
        (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
          (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))
  let decoder := fun (q d : Nat) (targets : Finset (Finset (Fin (2*q)))) =>
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, D.size ≤ d ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*q) D ∧
      (∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ T ∈ targets, ∃ w < 2*q+D.size, ∀ l : Fin (2*q),
        (D.wires (List.ofFn (fun h : Fin (2*q) => decide (h = l)))).getD w false = decide (l ∈ T)
  ∀ b u : Nat, 6 ≤ b →
    let k := 5*b
    dec k u → (∀ v, dec k v → u ≤ v) →
    ∀ (n : Nat) (code : Fin n → Fin k → Bool), Function.Injective code →
      (∀ x : Fin k → Bool,
        (∃ a : Fin 5, ((Finset.univ.filter (fun j : Fin k =>
          j.val / b = a.val ∧ x j = true)).card % 2 = 1)) → ∃ i, code i = x) →
    let bank := fun (keep : Bool → Fin n → Finset (Fin k)) =>
      Finset.univ.image (fun entry : Bool × Fin n =>
        Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ keep entry.1 entry.2,
          l.val = 2*j.val + (if code entry.2 j then 1 else 0)))
    ∀ d : Nat, (∃ keep : Bool → Fin n → Finset (Fin k),
      (∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j) ∧
      decoder k d (bank keep)) ↔ n + (u - 2^k) ≤ d
  ) := by
  intro dec decoder b u hb k hdec hmin n code hcode_inj hcode_odd bank d
  have hdec_iff : ∀ s, dec k s ↔
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ s ∧
        PEqualNP.Outside.L_lib_25653_aux.IsOr2 C ∧
        ∀ x : Fin (2 ^ k), ∃ w : Nat, PEqualNP.Outside.L_lib_25653_aux.supp k C w =
          PEqualNP.Outside.L_lib_25653_aux.word k x := by
    intro s
    dsimp only [dec]
    constructor
    · rintro ⟨C, hsz, hor, hcomp⟩
      refine ⟨C, hsz, hor, fun x => ?_⟩
      rcases hcomp x with ⟨w, hw⟩
      exact ⟨w, (PEqualNP.Outside.L_lib_25653_aux.supp_eq_word_iff k C w x).mpr hw⟩
    · rintro ⟨C, hsz, hor, hcomp⟩
      refine ⟨C, hsz, hor, fun x => ?_⟩
      rcases hcomp x with ⟨w, hw⟩
      exact ⟨w, (PEqualNP.Outside.L_lib_25653_aux.supp_eq_word_iff k C w x).mp hw⟩
  constructor
  · rintro ⟨keep, hsep, D, hD_sz, _, hD_or, hD_ev⟩
    have hD_or2 : PEqualNP.Outside.L_lib_25653_aux.IsOr2 D :=
      fun g hg => ⟨(hD_or g hg).1, le_of_eq (hD_or g hg).2⟩
    have hD_ev' : ∀ i : Fin n, ∃ w : Nat, PEqualNP.Outside.L_lib_25653_aux.supp k D w =
        PEqualNP.Outside.L_lib_25653_aux.targetWord code keep false i := by
      intro i
      have hmem : PEqualNP.Outside.L_lib_25653_aux.targetWord code keep false i ∈ bank keep :=
        Finset.mem_image.mpr ⟨(false, i), Finset.mem_univ _, rfl⟩
      rcases hD_ev _ hmem with ⟨w, _, hw⟩
      exact ⟨w, (PEqualNP.Outside.L_lib_25653_aux.supp_eq_target_iff k D w _).mpr hw⟩
    exact PEqualNP.Outside.L_lib_25653_aux.lower_bound_main hb
      (fun s hs => hmin s ((hdec_iff s).mpr hs)) code hcode_odd keep hsep D hD_sz hD_or2 hD_ev'
  · intro hd
    let keep : Bool → Fin n → Finset (Fin k) := fun _ _ => Finset.univ
    have hsep : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j := by
      intro i z hne
      have hne_fn : code i ≠ code z := fun h => hne (hcode_inj h)
      rcases Function.ne_iff.mp hne_fn with ⟨j, hj⟩
      exact ⟨j, Finset.mem_univ j, Finset.mem_univ j, hj⟩
    let S : Finset (Fin (2 ^ k)) := Finset.univ.image (fun i : Fin n => PEqualNP.Outside.L_lib_25653_aux.ofBits k (code i))
    have hS_card : S.card = n := by
      have hinj : Function.Injective (fun i : Fin n => PEqualNP.Outside.L_lib_25653_aux.ofBits k (code i)) :=
        (PEqualNP.Outside.L_lib_25653_aux.ofBits_injective k).comp hcode_inj
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hd' : S.card + (u - 2 ^ k) ≤ d := by rw [hS_card]; exact hd
    rcases PEqualNP.Outside.L_lib_25653_aux.upper_bound_clean (by omega : 2 ≤ k)
      ((hdec_iff u).mp hdec) S hd' with ⟨D, hD_sz, hD_rb, hD_or, hD_ev⟩
    refine ⟨keep, hsep, D, hD_sz, hD_rb, hD_or, ?_⟩
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨⟨s, i⟩, _, rfl⟩
    have hxS : PEqualNP.Outside.L_lib_25653_aux.ofBits k (code i) ∈ S :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases hD_ev _ hxS with ⟨w, hw_lt, hw_supp⟩
    have hTeq : Finset.univ.filter (fun l : Fin (2 * k) =>
        ∃ j ∈ keep s i, l.val = 2 * j.val + (if code i j then 1 else 0)) =
        PEqualNP.Outside.L_lib_25653_aux.word k (PEqualNP.Outside.L_lib_25653_aux.ofBits k (code i)) :=
      PEqualNP.Outside.L_lib_25653_aux.targetWord_univ_eq_word code keep s i rfl
    refine ⟨w, hw_lt, ?_⟩
    rw [hTeq]
    exact (PEqualNP.Outside.L_lib_25653_aux.supp_eq_target_iff k D w _).mp hw_supp
