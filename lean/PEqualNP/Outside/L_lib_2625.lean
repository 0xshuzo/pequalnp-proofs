import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_lib_2625_aux

private def gate (C : Circuit) (j : ℕ) : Gate := C.gates.getD j ⟨GateOp.or, []⟩
private def pins (C : Circuit) : List ℕ := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
private def valid (m : ℕ) (C : Circuit) (w : ℕ) : Prop := m ≤ w ∧ w < m + C.size
private def pred (m : ℕ) (C : Circuit) (v : ℕ → Bool) (w : ℕ) : Bool :=
  (gate C (w-m)).op.eval ((gate C (w-m)).inputs.map v)
private def edge (m : ℕ) (C : Circuit) (a w : ℕ) : Prop :=
  valid m C w ∧ a ∈ (gate C (w-m)).inputs
private def run (gs : List Gate) (f : ℕ → Option Bool) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [(f w.length).getD
    (g.op.eval (g.inputs.map fun a => w.getD a false))]) x
private def val (C : Circuit) (f : ℕ → Option Bool) (x : List Bool) (a : ℕ) : Bool :=
  (run C.gates f x).getD a false

private theorem run_append (l r : List Gate) (f : ℕ → Option Bool) (x : List Bool) :
    run (l ++ r) f x = run r f (run l f x) := List.foldl_append

private theorem run_length (l : List Gate) (f : ℕ → Option Bool) (x : List Bool) :
    (run l f x).length = x.length + l.length := by
  induction l generalizing x with
  | nil => simp [run]
  | cons g l ih =>
    change (run l f (x ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem run_old (l : List Gate) (f : ℕ → Option Bool) (x : List Bool)
    {a : ℕ} (h : a < x.length) : (run l f x).getD a false = x.getD a false := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    change (run l f (x ++ [_])).getD a false = _
    rw [ih _ (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem gate_mem {C : Circuit} {j : ℕ} (h : j < C.size) : gate C j ∈ C.gates := by
  unfold gate
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem earlier {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {a w : ℕ} (h : edge m C a w) : a < w := by
  rcases h with ⟨⟨hm, hw⟩, ha⟩
  have hj : w-m < C.gates.length := by unfold Circuit.size at hw; omega
  have q := H.2.1 (w-m) hj a ha
  omega

private theorem val_gate {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    (f : ℕ → Option Bool) (x : List Bool) (hx : x.length = m) {w : ℕ}
    (hw : valid m C w) :
    val C f x w = (f w).getD (pred m C (val C f x) w) := by
  rcases hw with ⟨hm, hw⟩
  let j := w-m
  have hj : j < C.gates.length := by unfold Circuit.size at hw; dsimp [j]; omega
  let p := C.gates.take j
  let q := C.gates.drop (j+1)
  have he : C.gates = (p ++ [C.gates[j]]) ++ q := by
    dsimp [p,q]
    rw [← List.take_succ_eq_append_getElem hj, List.take_append_drop]
  let y := run p f x
  have hy : y.length = w := by
    simp [y, p, run_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), hx, j]
    omega
  have hg : gate C (w-m) = C.gates[j] := List.getD_eq_getElem _ _ hj
  let t := (f w).getD ((gate C (w-m)).op.eval ((gate C (w-m)).inputs.map
    fun a => y.getD a false))
  have whole : run C.gates f x = run q f (y ++ [t]) := by
    conv_lhs => rw [he, run_append, run_append]
    change run q f (y ++ [(f y.length).getD
      (C.gates[j].op.eval (C.gates[j].inputs.map fun a => y.getD a false))]) = _
    simp only [hy, ← hg, t]
  have at_old (a : ℕ) (ha : a < w) : val C f x a = y.getD a false := by
    unfold val
    rw [whole, run_old _ _ _ (by simp [hy]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show a < y.length by omega)]
  have at_w : val C f x w = t := by
    unfold val
    rw [whole, run_old _ _ _ (by simp [hy])]
    simp [List.getD_eq_getElem?_getD, hy]
  rw [at_w]
  unfold t pred
  congr 2
  apply List.map_congr_left
  intro a ha
  exact (at_old a (earlier H ⟨⟨hm, hw⟩, ha⟩)).symm

private theorem pred_mono {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {w : ℕ} (hw : valid m C w) {u v : ℕ → Bool}
    (h : ∀ a, edge m C a w → u a ≤ v a) : pred m C u w ≤ pred m C v w := by
  have hj : w-m < C.size := by obtain ⟨_,_⟩ := hw; omega
  rcases H.1 _ (gate_mem hj) with ho | ho
  · simp only [pred, ho, GateOp.eval, Bool.le_iff_imp, List.all_eq_true, List.mem_map]
    intro hu b hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact Bool.le_iff_imp.mp (h a ⟨hw,ha⟩) (hu _ ⟨a,ha,rfl⟩)
  · simp only [pred, ho, GateOp.eval, Bool.le_iff_imp, List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
    exact ⟨v a, ⟨a,ha,rfl⟩, Bool.le_iff_imp.mp (h a ⟨hw,ha⟩) hb⟩

private theorem val_mono {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {f g : ℕ → Option Bool} {x y : List Bool} (hx : x.length = m) (hy : y.length = m)
    (hr : ∀ a < m, x.getD a false ≤ y.getD a false)
    (hf : ∀ w, valid m C w → ∀ u v : Bool, u ≤ v → (f w).getD u ≤ (g w).getD v)
    {w : ℕ} (hw : w < m + C.size) :
    val C f x w ≤ val C g y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w < m
    · simpa only [val, run_old _ _ _ (by omega : w < x.length),
        run_old _ _ _ (by omega : w < y.length)] using hr w h
    · have h' : valid m C w := ⟨by omega, hw⟩
      rw [val_gate H f x hx h', val_gate H g y hy h']
      exact hf w h' _ _ (pred_mono H h' (fun a ha =>
        ih a (earlier H ha) (by have := earlier H ha; omega)))

private theorem val_eq {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {f : ℕ → Option Bool} {x : List Bool} (hx : x.length = m) {v : ℕ → Bool}
    (hr : ∀ a < m, x.getD a false = v a)
    (hg : ∀ w, valid m C w → v w = (f w).getD (pred m C v w))
    {w : ℕ} (hw : w < m + C.size) : val C f x w = v w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w < m
    · simpa only [val, run_old _ _ _ (by omega : w < x.length)] using hr w h
    · have h' : valid m C w := ⟨by omega, hw⟩
      rw [val_gate H f x hx h', hg w h']
      apply congrArg ((f w).getD)
      unfold pred
      apply congrArg (gate C (w-m)).op.eval
      apply List.map_congr_left
      intro a ha
      have hh := earlier H (show edge m C a w from ⟨h',ha⟩)
      exact ih a hh (by omega)


private theorem reads_counts (l : List Gate) (a : ℕ) {j : ℕ}
    (hj : j < l.length) (ha : a ∈ l[j].inputs) :
    0 < (l.flatMap fun g => g.inputs).count a :=
  List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨l[j], List.getElem_mem hj, ha⟩)

private theorem reads_unique (l : List Gate) (a : ℕ) {j k : ℕ}
    (hj : j < l.length) (hk : k < l.length)
    (haj : a ∈ l[j].inputs) (hak : a ∈ l[k].inputs)
    (h : (l.flatMap fun g => g.inputs).count a ≤ 1) : j = k := by
  induction l generalizing j k with
  | nil => simp at hj
  | cons g l ih =>
    simp only [List.flatMap_cons, List.count_append] at h
    cases j with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        have hj' : 0 < g.inputs.count a := List.count_pos_iff.mpr haj
        have hk' := reads_counts l a (j := k) (by simpa using hk) hak
        omega
    | succ j =>
      cases k with
      | zero =>
        have hk' : 0 < g.inputs.count a := List.count_pos_iff.mpr hak
        have hj' := reads_counts l a (j := j) (by simpa using hj) haj
        omega
      | succ k =>
        exact congrArg Nat.succ (ih (by simpa using hj) (by simpa using hk) haj hak (by omega))

private theorem edge_count {m : ℕ} {C : Circuit} {a w : ℕ} (h : edge m C a w) :
    0 < (C.gates.flatMap fun g => g.inputs).count a := by
  have hw := h.1
  have hj : w-m < C.gates.length := by obtain ⟨_,_⟩ := hw; unfold Circuit.size at *; omega
  apply reads_counts _ _ hj
  simpa only [gate, List.getD_eq_getElem _ _ hj] using h.2

private theorem edge_single {m : ℕ} {C : Circuit} {a u v : ℕ}
    (hl : (pins C).count a ≤ 1) (hu : edge m C a u) (hv : edge m C a v) : u = v := by
  have ⟨hu₁, hu₂⟩ := hu.1
  have ⟨hv₁, hv₂⟩ := hv.1
  unfold Circuit.size at hu₂ hv₂
  have hj : u-m < C.gates.length := by omega
  have hk : v-m < C.gates.length := by omega
  have h := reads_unique C.gates a hj hk
    (by simpa only [gate, List.getD_eq_getElem _ _ hj] using hu.2)
    (by simpa only [gate, List.getD_eq_getElem _ _ hk] using hv.2)
    (by simp only [pins, List.count_append] at hl; omega)
  omega

private theorem out_no_edge {m : ℕ} {C : Circuit} {v : ℕ}
    (hl : (pins C).count C.output ≤ 1) : ¬ edge m C C.output v := by
  intro h
  have hh := edge_count h
  simp [pins, List.count_append] at hl
  omega

private def path (m : ℕ) (C : Circuit) (P : ℕ → Prop) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (fun a w => P a ∧ edge m C a w)

private theorem follow {m : ℕ} {C : Circuit} {P Q : ℕ → Prop} {a u v : ℕ}
    (hl : ∀ a, P a → (pins C).count a ≤ 1)
    (hp : path m C P a u) (hq : path m C Q a v)
    (hv : ∀ b, ¬ (P v ∧ edge m C v b)) : path m C Q u v := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact hq
  | @head a b hab _ ih =>
    rcases hq.cases_head with rfl | ⟨c,hc,ht⟩
    · exact (hv b hab).elim
    · have he := edge_single (hl a hab.1) hab.2 hc.2
      subst c
      exact ih ht

private theorem path_start {m : ℕ} {C : Circuit} {P : ℕ → Prop} {a w : ℕ}
    (h : path m C P a w) (hw : P w) : P a := by
  rcases h.cases_head with rfl | ⟨_,h,_⟩
  · exact hw
  · exact h.1

private theorem trace {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    (P X : ℕ → Prop)
    (hr : ∀ a < m, P a → X a)
    (hg : ∀ w, valid m C w → P w → ∃ a, edge m C a w ∧ P a)
    {w : ℕ} (hw : w < m + C.size) (hp : P w) :
    ∃ a, X a ∧ path m C P a w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w < m
    · exact ⟨w, hr w h hp, .refl⟩
    · obtain ⟨a,ha,hd⟩ := hg w ⟨by omega, hw⟩ hp
      have hh := earlier H ha
      obtain ⟨b,hb,hp'⟩ := ih a hh (by omega) hd
      exact ⟨b,hb,hp'.tail ⟨hd,ha⟩⟩

private def diff (u v : ℕ → Bool) (a : ℕ) : Prop := u a = true ∧ v a = false

private theorem pred_diff {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {u v : ℕ → Bool} {w : ℕ} (hw : valid m C w)
    (he : diff (pred m C u) (pred m C v) w) :
    ∃ a, edge m C a w ∧ diff u v a := by
  classical
  by_contra! h
  have hm := pred_mono H hw (u := u) (v := v) (fun a ha => by
    have hh := h a ha
    unfold diff at hh
    cases h₁ : u a <;> cases h₂ : v a <;> simp_all)
  obtain ⟨h₁,h₂⟩ := he
  exact Bool.noConfusion (Bool.le_iff_imp.mp hm h₁ |>.symm.trans h₂)

private theorem val_diff {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {f : ℕ → Option Bool} {x y : List Bool} (hx : x.length = m) (hy : y.length = m)
    {w : ℕ} (hw : valid m C w) (hd : diff (val C f x) (val C f y) w) :
    ∃ a, edge m C a w ∧ diff (val C f x) (val C f y) a := by
  unfold diff at hd
  rw [val_gate H f x hx hw, val_gate H f y hy hw] at hd
  cases h : f w with
  | none => exact pred_diff H hw (by simpa [h, diff] using hd)
  | some b => simp [h] at hd

private def input (m : ℕ) (X : Finset ℕ) : List Bool :=
  List.ofFn (fun a : Fin m => decide (a.val ∈ X))

private theorem input_length (m : ℕ) (X : Finset ℕ) : (input m X).length = m := by
  simp [input]

private theorem input_bit (m : ℕ) (X : Finset ℕ) {a : ℕ} (ha : a < m) :
    (input m X).getD a false = decide (a ∈ X) := by
  simp [input, List.getD_eq_getElem?_getD, ha]

private theorem val_input (m : ℕ) (C : Circuit) (f : ℕ → Option Bool)
    (X : Finset ℕ) {a : ℕ} (ha : a < m) :
    val C f (input m X) a = decide (a ∈ X) := by
  rw [val, run_old _ _ _ (by simpa [input_length] using ha), input_bit _ _ ha]

private theorem vmono {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    (f : ℕ → Option Bool) {X Y : Finset ℕ} (h : X ⊆ Y)
    {w : ℕ} (hw : w < m + C.size) : val C f (input m X) w ≤ val C f (input m Y) w := by
  apply val_mono H (input_length ..) (input_length ..) _ _ hw
  · intro a ha
    rw [input_bit _ _ ha, input_bit _ _ ha]
    simpa [Bool.le_iff_imp] using fun ha => h (x := a) ha
  · intro w _ u v h
    cases f w <;> simp [h]

private theorem diff_trace {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    (f : ℕ → Option Bool) {X Y : Finset ℕ} {w : ℕ} (hw : w < m + C.size)
    (hd : diff (val C f (input m X)) (val C f (input m Y)) w) :
    ∃ a ∈ X, path m C (diff (val C f (input m X)) (val C f (input m Y))) a w := by
  apply trace H _ _ _ _ hw hd
  · intro a ha h
    exact of_decide_eq_true ((val_input m C f X ha).symm.trans h.1)
  · exact fun _ hv hd => val_diff H (input_length ..) (input_length ..) hv hd

private theorem input_pair {n : ℕ} (i j : Fin n) :
    input (n+n) {i.val, n+j.val} = PEqualNP.Represents.oneEach i j := by
  unfold PEqualNP.Represents.oneEach
  apply List.ext_getElem?
  intro a
  simp only [input, List.getElem?_ofFn, List.getElem?_append, List.length_ofFn]
  have hi := i.isLt
  have hj := j.isLt
  by_cases ha : a < n
  · have hh : a < n+n := by omega
    simp [ha, hh, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
      show a ≠ n+j.val by omega]
  · by_cases hh : a < n+n
    · have hhh : a-n < n := by omega
      simp [ha, hh, hhh, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        show a ≠ i.val by omega, show (a-n = j.val) ↔ a = n+j.val by omega]
    · have hhh : ¬ a-n < n := by omega
      simp [ha,hh,hhh]

private def forks (m : ℕ) (C : Circuit) : Finset ℕ :=
  (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (m+j))

private def force (m : ℕ) (D : Finset ℕ) (w : ℕ) : Option Bool :=
  if w-m ∈ D then some true else none

private def freeze (m : ℕ) (C : Circuit) (S : Finset ℕ) (w : ℕ) : Option Bool :=
  if w-m ∈ forks m C then some (decide (w-m ∈ S)) else none

private def V (m : ℕ) (C : Circuit) (D X : Finset ℕ) : ℕ → Bool :=
  val C (force m D) (input m X)

private def diag {n : ℕ} (C : Circuit) (i : Fin n) : ℕ → Bool :=
  val C (fun _ => none) (input (n+n) {i.val,n+i.val})

private def sig {n : ℕ} (C : Circuit) (i : Fin n) : Finset ℕ :=
  (forks (n+n) C).filter (fun j => diag C i (n+n+j) = true)

private def froz {n : ℕ} (C : Circuit) (i : Fin n) : ℕ → Bool :=
  val C (freeze (n+n) C (sig C i)) (input (n+n) ∅)

private def exc {n : ℕ} (C : Circuit) (i : Fin n) : Finset ℕ :=
  (sig C i).filter (fun j => pred (n+n) C (froz C i) (n+n+j) = false)

private theorem diag_out {n : ℕ} {C : Circuit} {A : Fin n → Fin n → Bool}
    (h : PEqualNP.Represents.Represents A C) (i : Fin n) :
    diag C i C.output = A i i := by
  simpa [diag, val, input_pair, run, Circuit.eval, Circuit.wires] using h i i

private theorem sig_bit {n : ℕ} {C : Circuit} {i : Fin n} {w : ℕ}
    (hw : n+n ≤ w) (hf : w-(n+n) ∈ forks (n+n) C) :
    decide (w-(n+n) ∈ sig C i) = diag C i w := by
  have he : n+n+(w-(n+n)) = w := by omega
  simp [sig, hf, he]

private theorem froz_le_diag {n : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) {w : ℕ} (hw : w < n+n+C.size) : froz C i w ≤ diag C i w := by
  let f := freeze (n+n) C (sig C i)
  have he : ∀ a < n+n+C.size,
      val C f (input (n+n) {i.val,n+i.val}) a = diag C i a := by
    intro a ha
    apply val_eq H (input_length ..) _ _ ha
    · intro b hb
      exact (run_old _ _ _ (by rw [input_length]; exact hb)).symm
    · intro b hb
      have hh := val_gate H (fun _ => none) (input (n+n) {i.val,n+i.val}) (input_length ..) hb
      by_cases h : b-(n+n) ∈ forks (n+n) C
      · simp [f, freeze, h, sig_bit hb.1 h]
      · simpa [f, freeze, h, diag] using hh
  rw [← he w hw]
  exact vmono H f (Finset.empty_subset _) hw

private theorem diag_force {n : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) {D : Finset ℕ} (hD : exc C i = D)
    {w : ℕ} (hw : w < n+n+C.size) : V (n+n) C D {i.val,n+i.val} w = diag C i w := by
  apply val_eq H (input_length ..) _ _ hw
  · intro b hb
    exact (run_old _ _ _ (by rw [input_length]; exact hb)).symm
  · intro b hb
    by_cases h : b-(n+n) ∈ D
    · rw [← hD] at h
      have hs := (Finset.mem_filter.mp h).1
      have hh := (Finset.mem_filter.mp hs).2
      have he : n+n+(b-(n+n)) = b := by obtain ⟨_,_⟩ := hb; omega
      rw [he] at hh
      simp [force, ← hD, h, hh]
    · have hh := val_gate H (fun _ => none) (input (n+n) {i.val,n+i.val}) (input_length ..) hb
      simpa [force, h, diag] using hh

private theorem baseline {n : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) {D : Finset ℕ} (hD : exc C i = D)
    {w : ℕ} (hw : w < n+n+C.size) : V (n+n) C D ∅ w = froz C i w := by
  apply val_eq H (input_length ..) _ _ hw
  · intro b hb
    exact (run_old _ _ _ (by rw [input_length]; exact hb)).symm
  · intro b hb
    have hge := hb.1
    have he : n+n+(b-(n+n)) = b := by omega
    have hh := val_gate H (freeze (n+n) C (sig C i)) (input (n+n) ∅) (input_length ..) hb
    change froz C i b = _ at hh
    by_cases h : b-(n+n) ∈ forks (n+n) C
    · have hbdiag : froz C i b = diag C i b := by simpa [freeze, h, sig_bit hb.1 h] using hh
      have hD' : b-(n+n) ∈ D ↔ diag C i b = true ∧ pred (n+n) C (froz C i) b = false := by
        simp [← hD, exc, sig, h, he]
      have hmono : pred (n+n) C (froz C i) b ≤ diag C i b := by
        have hg := val_gate H (fun _ => none) (input (n+n) {i.val,n+i.val}) (input_length ..) hb
        change diag C i b = pred (n+n) C (diag C i) b at hg
        rw [hg]
        exact pred_mono H hb (fun a ha => froz_le_diag H i (by have := earlier H ha; have := hb.2; omega))
      rw [hbdiag]
      simp only [force, hD']
      revert hmono
      cases diag C i b <;> cases pred (n+n) C (froz C i) b <;> decide
    · have hn : b-(n+n) ∉ D := by
        rw [← hD]
        intro hp
        exact h (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      simpa [freeze, h, force, hn, froz] using hh

private theorem froz_on_fork {n : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) {w : ℕ} (hw : valid (n+n) C w)
    (hf : w-(n+n) ∈ forks (n+n) C) : froz C i w = diag C i w := by
  have hh := val_gate H (freeze (n+n) C (sig C i)) (input (n+n) ∅) (input_length ..) hw
  simpa [froz, freeze, hf, sig_bit hw.1 hf] using hh

private theorem forced_edgelift {n : ℕ} {C : Circuit} {A : Fin n → Fin n → Bool}
    (H : PEqualNP.TopForm.IsAO2 (n+n) C) (h : PEqualNP.Represents.Represents A C)
    (ho : C.output < n+n+C.size) (D : Finset ℕ) (i j : Fin n) (ha : A i j = true) :
    V (n+n) C D {i.val,n+j.val} C.output = true := by
  have hm := val_mono H (f := fun _ => none) (g := force (n+n) D)
    (x := input (n+n) {i.val,n+j.val}) (y := input (n+n) {i.val,n+j.val})
    (input_length ..) (input_length ..) (fun _ _ => le_rfl) (by
      intro w _ u v hv
      unfold force
      split <;> simp [hv]) ho
  have hout : val C (fun _ => none) (input (n+n) {i.val,n+j.val}) C.output = true := by
    simpa [val, run, input_pair, Circuit.eval, Circuit.wires, ha] using h i j
  exact Bool.le_iff_imp.mp hm hout


private def low (C : Circuit) (w : ℕ) : Prop := (pins C).count w ≤ 1

private def I {n : ℕ} (i : Fin n) : Finset ℕ := {i.val,n+i.val}

private def delta (m : ℕ) (C : Circuit) (D : Finset ℕ) (a : ℕ) : ℕ → Prop :=
  diff (V m C D {a}) (V m C D ∅)

private theorem delta_low {n : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) {D : Finset ℕ} (hD : exc C i = D)
    {a : ℕ} (ha : a ∈ I i) (hl : low C a) {w : ℕ} (hw : w < n+n+C.size)
    (hd : delta (n+n) C D a w) : low C w := by
  by_cases hr : w < n+n
  · have hh := val_input (n+n) C (force (n+n) D) {a} hr
    change V (n+n) C D {a} w = _ at hh
    have := hh.symm.trans hd.1
    have he : w = a := by simpa using this
    simpa [he] using hl
  · by_contra hn
    have hv : valid (n+n) C w := ⟨by omega, hw⟩
    have hf : w-(n+n) ∈ forks (n+n) C := by
      unfold low at hn
      have he : n+n+(w-(n+n)) = w := by omega
      simp [forks, he, show w-(n+n) < C.size by omega, show 2 ≤ (pins C).count w by omega]
    have hm := vmono H (force (n+n) D) (Finset.singleton_subset_iff.mpr ha) hw
    change V (n+n) C D {a} w ≤ V (n+n) C D {i.val,n+i.val} w at hm
    rw [diag_force H i hD hw, ← froz_on_fork H i hv hf, ← baseline H i hD hw] at hm
    exact Bool.noConfusion (hd.2.symm.trans (Bool.le_iff_imp.mp hm hd.1))

private theorem delta_path {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    (D : Finset ℕ) {a w : ℕ} (hw : w < m+C.size) (hd : delta m C D a w) :
    path m C (delta m C D a) a w := by
  obtain ⟨b,hb,hp⟩ := diff_trace H (force m D) hw hd
  rw [Finset.mem_singleton.mp hb] at hp
  exact hp

private theorem pair_inputs {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {w : ℕ} (hw : valid m C w) :
    ∃ x y, (gate C (w-m)).inputs = [x,y] := by
  have hj : w-m < C.size := by obtain ⟨_,_⟩ := hw; omega
  exact List.length_eq_two.mp (H.2.2 _ (gate_mem hj))

private def operand (m : ℕ) (C : Circuit) (g : ℕ) (s : Bool) : ℕ :=
  (gate C (g-m)).inputs.getD (if s then 1 else 0) 0

private theorem operand_edge {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {g : ℕ} (hg : valid m C g) (s : Bool) : edge m C (operand m C g s) g := by
  obtain ⟨x,y,h⟩ := pair_inputs H hg
  exact ⟨hg, by cases s <;> simp [operand,h]⟩

private def event (m : ℕ) (C : Circuit) (D : Finset ℕ) (a g : ℕ) (s : Bool) : Prop :=
  valid m C g ∧ (gate C (g-m)).op = GateOp.and ∧ force m D g = none ∧
  V m C D {a} g = false ∧ delta m C D a (operand m C g s) ∧
  V m C D {a} (operand m C g (!s)) = false

private theorem event_path {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {D : Finset ℕ} {a g : ℕ} {s : Bool} (he : event m C D a g s) :
    path m C (delta m C D a) a g := by
  obtain ⟨hg,_,_,_,hd,_⟩ := he
  have ha := operand_edge H hg s
  have hh := earlier H ha
  have hu : operand m C g s < m+C.size := lt_trans hh hg.2
  exact (delta_path H D hu hd).tail ⟨hd,ha⟩

private theorem event_unique {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {D : Finset ℕ} {a g h : ℕ} {s t : Bool}
    (hl : ∀ w < m+C.size, delta m C D a w → low C w)
    (he : event m C D a g s) (hf : event m C D a h t) : g = h ∧ s = t := by
  let P := delta m C D a
  let Q := fun w => P w ∧ w < m+C.size
  have hp (u v : ℕ) (hv : valid m C v) (hh : path m C P u v) : path m C Q u v := by
    induction hh using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b hab ht ih =>
      have hbound : b < m+C.size := hab.2.1.2
      exact ih.head ⟨⟨hab.1, lt_trans (earlier H hab.2) hbound⟩,hab.2⟩
  have pg := hp a g he.1 (event_path H he)
  have ph := hp a h hf.1 (event_path H hf)
  have hnG : ¬ P g := fun d => Bool.noConfusion (d.1.symm.trans he.2.2.2.1)
  have hnH : ¬ P h := fun d => Bool.noConfusion (d.1.symm.trans hf.2.2.2.1)
  have hgh := follow (P := Q) (Q := Q) (fun w h => hl w h.2 h.1)
    pg ph (fun b h => hnH h.1.1)
  have hEq : g = h := by
    rcases hgh.cases_head with hh | ⟨_,hh,_⟩
    · exact hh
    · exact (hnG hh.1.1).elim
  subst h
  refine ⟨rfl, ?_⟩
  have hu := he.2.2.2.2.1.1
  have hv := hf.2.2.2.2.2
  cases s <;> cases t <;> first | rfl | exact Bool.noConfusion (hu.symm.trans hv)

private theorem bool_sides (a b c d : Bool) (hx : a || c) (hy : b || d)
    (hu : (a && b) = false) (hv : (c && d) = false) :
    (a = true ∧ b = false ∧ c = false ∧ d = true) ∨
    (a = false ∧ b = true ∧ c = true ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem collision {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {D : Finset ℕ} {a b : ℕ}
    (ho : C.output < m+C.size)
    (hab : V m C D {a,b} C.output = true)
    (ha : V m C D {a} C.output = false) (hb : V m C D {b} C.output = false) :
    ∃ g s, event m C D a g s ∧ event m C D b g (!s) := by
  classical
  let U := V m C D {a}
  let W := V m C D {b}
  let T := V m C D {a,b}
  let F := V m C D ∅
  let P := fun w => w < m+C.size ∧ T w = true ∧ U w = false ∧ W w = false
  have hex : ∃ w, P w := ⟨C.output,ho,hab,ha,hb⟩
  let g := Nat.find hex
  have ⟨hgb,ht,hu,hv⟩ := Nat.find_spec hex
  change g < m+C.size at hgb
  change T g = true at ht
  change U g = false at hu
  change W g = false at hv
  have hg : valid m C g := by
    refine ⟨?_,hgb⟩
    by_contra! hr
    rw [show T g = _ from val_input m C (force m D) {a,b} hr] at ht
    rw [show U g = _ from val_input m C (force m D) {a} hr] at hu
    rw [show W g = _ from val_input m C (force m D) {b} hr] at hv
    simp_all
  have he (z : ℕ) (hz : edge m C z g) (hzt : T z = true) : U z || W z := by
    have hlt : z < g := earlier H hz
    have hh := Nat.find_min hex hlt
    change ¬ (z < m+C.size ∧ T z = true ∧ U z = false ∧ W z = false) at hh
    cases h₁ : U z <;> cases h₂ : W z <;> simp
    exact hh ⟨by omega, hzt, h₁,h₂⟩
  have gt := val_gate H (force m D) (input m {a,b}) (input_length ..) hg
  have gu := val_gate H (force m D) (input m {a}) (input_length ..) hg
  have gv := val_gate H (force m D) (input m {b}) (input_length ..) hg
  change T g = (force m D g).getD (pred m C T g) at gt
  change U g = (force m D g).getD (pred m C U g) at gu
  change W g = (force m D g).getD (pred m C W g) at gv
  have hn : force m D g = none := by
    cases h : force m D g with
    | none => rfl
    | some z => simp [h,ht,hu] at gt gu; cases z <;> simp_all
  obtain ⟨x,y,hxy⟩ := pair_inputs H hg
  have ex : edge m C x g := ⟨hg,by simp [hxy]⟩
  have ey : edge m C y g := ⟨hg,by simp [hxy]⟩
  have hj : g-m < C.size := by obtain ⟨_,_⟩ := hg; omega
  have hop : (gate C (g-m)).op = GateOp.and := by
    rcases H.1 _ (gate_mem hj) with h | h
    · exact h
    · simp [hn, pred, h, hxy, GateOp.eval, ht, hu, hv] at gt gu gv
      rcases gt with hx | hy
      · have ho := he x ex hx
        simp [gu.1,gv.1] at ho
      · have ho := he y ey hy
        simp [gu.2,gv.2] at ho
  simp [hn, pred, hop, hxy, GateOp.eval, ht, hu, hv] at gt gu gv
  have sides := bool_sides (U x) (U y) (W x) (W y) (he x ex gt.1) (he y ey gt.2)
    (by simpa using gu) (by simpa using gv)
  have fu (z : ℕ) (hz : edge m C z g) (h : U z = false) : F z = false := by
    have hm := vmono H (force m D) (Finset.empty_subset ({a} : Finset ℕ))
      (lt_trans (earlier H hz) hgb)
    change F z ≤ U z at hm
    cases hh : F z <;> simp_all [Bool.le_iff_imp]
  have fv (z : ℕ) (hz : edge m C z g) (h : W z = false) : F z = false := by
    have hm := vmono H (force m D) (Finset.empty_subset ({b} : Finset ℕ))
      (lt_trans (earlier H hz) hgb)
    change F z ≤ W z at hm
    cases hh : F z <;> simp_all [Bool.le_iff_imp]
  rcases sides with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · refine ⟨g,false,⟨hg,hop,hn,hu,?_,?_⟩,⟨hg,hop,hn,hv,?_,?_⟩⟩
    · exact ⟨by simpa [operand,hxy] using h₁, by simpa [operand,hxy] using fv x ex h₃⟩
    · simpa [operand,hxy] using h₂
    · exact ⟨by simpa [operand,hxy] using h₄, by simpa [operand,hxy] using fu y ey h₂⟩
    · simpa [operand,hxy] using h₃
  · refine ⟨g,true,⟨hg,hop,hn,hu,?_,?_⟩,⟨hg,hop,hn,hv,?_,?_⟩⟩
    · exact ⟨by simpa [operand,hxy] using h₂, by simpa [operand,hxy] using fv y ey h₄⟩
    · simpa [operand,hxy] using h₁
    · exact ⟨by simpa [operand,hxy] using h₃, by simpa [operand,hxy] using fu x ex h₁⟩
    · simpa [operand,hxy] using h₄

private theorem follow_bounded {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {P Q : ℕ → Prop} {a u v : ℕ}
    (hl : ∀ a < m+C.size, P a → low C a)
    (hp : path m C P a u) (hq : path m C Q a v)
    (hv : ¬ P v) : path m C Q u v := by
  apply follow (P := fun a => P a ∧ a < m+C.size) (fun w h => hl w h.2 h.1) _ hq
    (fun b h => hv h.1.1)
  clear hq hv
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab _ ih =>
    exact ih.head ⟨⟨hab.1, lt_trans (earlier H hab.2) hab.2.1.2⟩,hab.2⟩

private theorem event_two_on {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {D Z : Finset ℕ} {a b g : ℕ} {s : Bool}
    (ha : a ∈ Z) (hb : b ∈ Z)
    (he : event m C D a g s) (hf : event m C D b g (!s)) :
    V m C D Z g = true := by
  obtain ⟨hg,hop,hn,_,hd,_⟩ := he
  have ea := operand_edge H hg s
  have eb := operand_edge H hg (!s)
  have qa := Bool.le_iff_imp.mp (vmono H (force m D) (Finset.singleton_subset_iff.mpr ha)
    (lt_trans (earlier H ea) hg.2)) hd.1
  have qb := Bool.le_iff_imp.mp (vmono H (force m D) (Finset.singleton_subset_iff.mpr hb)
    (lt_trans (earlier H eb) hg.2)) hf.2.2.2.2.1.1
  change V m C D Z _ = true at qa qb
  have hh := val_gate H (force m D) (input m Z) (input_length ..) hg
  change V m C D Z g = _ at hh
  rw [hh, hn]
  obtain ⟨x,y,hxy⟩ := pair_inputs H hg
  cases s <;> simp [operand,hxy] at qa qb <;>
    simp [pred,hop,hxy,GateOp.eval, show val C (force m D) (input m Z) x = V m C D Z x from rfl,
      show val C (force m D) (input m Z) y = V m C D Z y from rfl, qa, qb]

private theorem event_follow {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {D Z : Finset ℕ} {a b g : ℕ} {s : Bool}
    (ho : C.output < m+C.size)
    (hab : V m C D {a,b} C.output = true) (hz : V m C D Z C.output = false)
    (ha : V m C D {a} C.output = false) (hb : V m C D {b} C.output = false)
    (hla : ∀ w < m+C.size, delta m C D a w → low C w)
    (hlb : ∀ w < m+C.size, delta m C D b w → low C w)
    (he : event m C D a g s) (hf : event m C D b g (!s)) :
    path m C (diff (V m C D {a,b}) (V m C D Z)) g C.output := by
  have hd : diff (V m C D {a,b}) (V m C D Z) C.output := ⟨hab,hz⟩
  obtain ⟨c,hc,hp⟩ := diff_trace H (force m D) ho hd
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact follow_bounded H hla (event_path H he) hp
      (fun h => Bool.noConfusion (h.1.symm.trans ha))
  · have eq := Finset.mem_singleton.mp hc
    subst c
    exact follow_bounded H hlb (event_path H hf) hp
      (fun h => Bool.noConfusion (h.1.symm.trans hb))

private theorem path_mono {m : ℕ} {C : Circuit} {P Q : ℕ → Prop} {a b : ℕ}
    (hp : path m C P a b) (h : ∀ x y, P x ∧ edge m C x y → Q x) : path m C Q a b := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy _ ih => exact ih.head ⟨h x y hxy,hxy.2⟩

private theorem event_reaches {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {D : Finset ℕ} {a b g : ℕ} {s : Bool}
    (he : event m C D a g s) (hf : event m C D b g (!s))
    (hgo : path m C (diff (V m C D {a,b}) (V m C D ∅)) g C.output) :
    path m C (diff (V m C D {a,b}) (V m C D ∅)) a C.output ∧
    path m C (diff (V m C D {a,b}) (V m C D ∅)) b C.output := by
  have stem (c : ℕ) (hc : c ∈ ({a,b} : Finset ℕ)) (t : Bool)
      (hq : event m C D c g t) :
      path m C (diff (V m C D {a,b}) (V m C D ∅)) c g := by
    apply path_mono (event_path H hq)
    intro w v hw
    have hm := vmono H (force m D) (Finset.singleton_subset_iff.mpr hc)
      (lt_trans (earlier H hw.2) hw.2.1.2)
    exact ⟨Bool.le_iff_imp.mp hm hw.1.1, hw.1.2⟩
  exact ⟨(stem a (by simp) s he).trans hgo, (stem b (by simp) (!s) hf).trans hgo⟩

private theorem exception_data {n : ℕ} {C : Circuit} {i : Fin n} {D : Finset ℕ}
    (hD : exc C i = D) {j : ℕ} (hj : j ∈ D) :
    j < C.size ∧ ¬ low C (n+n+j) ∧ diag C i (n+n+j) = true ∧
      pred (n+n) C (froz C i) (n+n+j) = false := by
  rw [← hD] at hj
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hj
  obtain ⟨hf,hd⟩ := Finset.mem_filter.mp hs
  obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hf
  exact ⟨Finset.mem_range.mp hr, fun h => by unfold low at h; omega, hd,hp⟩

private theorem exception_path {n : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) {D : Finset ℕ} (hD : exc C i = D)
    (hl : low C i.val) (hr : low C (n+i.val)) {j : ℕ} (hj : j ∈ D) :
    ∃ a ∈ I i, path (n+n) C (low C) a (n+n+j) := by
  let m := n+n
  let f := freeze m C (sig C i)
  let u := val C f (input m (I i))
  let v := froz C i
  have hdiag : ∀ a < m+C.size, u a = diag C i a := by
    intro a ha
    apply val_eq H (input_length ..) _ _ ha
    · intro b hb
      exact (run_old _ _ _ (by rw [input_length]; exact hb)).symm
    · intro b hb
      have hh := val_gate H (fun _ => none) (input m {i.val,n+i.val}) (input_length ..) hb
      by_cases h : b-m ∈ forks m C
      · simp only [f, freeze, ite_eq_left h, Option.getD_some]
        exact (sig_bit hb.1 h).symm
      · simpa [f, freeze, h, diag] using hh
  obtain ⟨hj',_,ht,hp⟩ := exception_data hD hj
  have hw : valid m C (m+j) := by exact ⟨by omega,by omega⟩
  have hd : pred m C (diag C i) (m+j) = true := by
    have h := val_gate H (fun _ => none) (input m {i.val,n+i.val}) (input_length ..) hw
    change diag C i (m+j) = pred m C (diag C i) (m+j) at h
    exact h.symm.trans ht
  have hu : pred m C u (m+j) = pred m C (diag C i) (m+j) := by
    unfold pred
    apply congrArg (gate C (m+j-m)).op.eval
    apply List.map_congr_left
    intro a ha
    have hh := earlier H (show edge m C a (m+j) from ⟨hw,ha⟩)
    exact hdiag a (lt_trans hh hw.2)
  obtain ⟨b,hb,hb'⟩ := pred_diff H hw (show diff (pred m C u) (pred m C v) (m+j) from ⟨hu.trans hd,hp⟩)
  have hh := earlier H hb
  obtain ⟨a,ha,ha'⟩ := diff_trace H f (lt_trans hh hw.2) hb'
  have lows (x : ℕ) (hx : x < m+C.size) (hd : diff u v x) : low C x := by
    by_cases h : x < m
    · have hraw := val_input m C f (I i) h
      change u x = _ at hraw
      have hm := of_decide_eq_true (hraw.symm.trans hd.1)
      rcases Finset.mem_insert.mp hm with he | he
      · simpa [he] using hl
      · have he' := Finset.mem_singleton.mp he
        simpa [he'] using hr
    · by_contra hn
      have hx' : valid m C x := ⟨by omega,hx⟩
      have hf : x-m ∈ forks m C := by
        unfold low at hn
        have he : m+(x-m) = x := by omega
        simp [forks, he, show x-m < C.size by omega, show 2 ≤ (pins C).count x by omega]
      have he := (hdiag x hx).trans (froz_on_fork H i hx' hf).symm
      exact Bool.noConfusion (hd.1.symm.trans (he.trans hd.2))
  refine ⟨a,ha,?_⟩
  have hpath : path m C (low C) a b := by
    apply path_mono ha'
    intro x y he
    exact lows x (lt_trans (earlier H he.2) he.2.1.2) he.1
  exact hpath.tail ⟨lows b (lt_trans hh hw.2) hb',hb⟩

private theorem force_no_diff {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {D X Y : Finset ℕ} {j : ℕ} (hj : j ∈ D) (hw : j < C.size) :
    ¬ diff (V m C D X) (V m C D Y) (m+j) := by
  intro hd
  have hh := val_gate H (force m D) (input m Y) (input_length ..)
    (show valid m C (m+j) from ⟨by omega,by omega⟩)
  have he : V m C D Y (m+j) = true := by simpa [V, force, hj] using hh
  exact Bool.noConfusion (he.symm.trans hd.2)

private theorem active_excludes {m : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 m C)
    {D X : Finset ℕ} {a j : ℕ} (hj : j ∈ D) (hw : j < C.size)
    (ha : path m C (low C) a (m+j))
    (hb : path m C (diff (V m C D X) (V m C D ∅)) a C.output)
    (ho : diff (V m C D X) (V m C D ∅) C.output) : False := by
  have ht := follow (P := low C) (fun _ h => h) ha hb (fun _ h => out_no_edge h.1 h.2)
  exact force_no_diff H hj hw (path_start ht ho)

private theorem positive_path {m : ℕ} {C : Circuit} {a b : ℕ} {P : ℕ → Prop}
    (h : path m C P a b) (hne : a ≠ b) : 0 < (pins C).count a := by
  rcases h.cases_head with rfl | ⟨_,h₂,_⟩
  · exact (hne rfl).elim
  · have hh := edge_count h₂.2
    simp only [pins, List.count_append]
    omega

private theorem positive_output_path {m : ℕ} {C : Circuit} {a : ℕ} {P : ℕ → Prop}
    (h : path m C P a C.output) : 0 < (pins C).count a := by
  by_cases he : a = C.output
  · simp [pins,he,List.count_append]
  · exact positive_path h he

private theorem cell_budget {n : ℕ} {C : Circuit} (H : PEqualNP.TopForm.IsAO2 (n+n) C)
    (i : Fin n) {D : Finset ℕ} (hD : exc C i = D)
    (hl : low C i.val) (hr : low C (n+i.val))
    (L R : Prop) [Decidable L] [Decidable R]
    (hL : L → ∃ X, path (n+n) C (diff (V (n+n) C D X) (V (n+n) C D ∅)) i.val C.output ∧
      diff (V (n+n) C D X) (V (n+n) C D ∅) C.output)
    (hR : R → ∃ X, path (n+n) C (diff (V (n+n) C D X) (V (n+n) C D ∅)) (n+i.val) C.output ∧
      diff (V (n+n) C D X) (V (n+n) C D ∅) C.output) :
    D.card + (if L then 1 else 0) + (if R then 1 else 0) ≤
      (pins C).count i.val + (pins C).count (n+i.val) := by
  classical
  let m := n+n
  let a := i.val
  let b := n+i.val
  have hi := i.isLt
  have hab : a ≠ b := by dsimp [a,b]; omega
  have find (j : ℕ) : j ∈ D → ∃ c ∈ I i, path m C (low C) c (m+j) :=
    fun hj => exception_path H i hD hl hr hj
  let ch : ℕ → ℕ := fun j => if hj : j ∈ D then Classical.choose (find j hj) else 0
  have ch_mem {j : ℕ} (hj : j ∈ D) : ch j ∈ I i := by
    simpa only [ch, dite_eq_left hj] using (Classical.choose_spec (find j hj)).1
  have ch_path {j : ℕ} (hj : j ∈ D) : path m C (low C) (ch j) (m+j) := by
    simpa only [ch, dite_eq_left hj] using (Classical.choose_spec (find j hj)).2
  have ch_pos {j : ℕ} (hj : j ∈ D) : 0 < (pins C).count (ch j) := by
    refine positive_path (ch_path hj) ?_
    have hm := ch_mem hj
    change ch j ∈ ({a,b} : Finset ℕ) at hm
    have hh : ch j < m := by
      rcases Finset.mem_insert.mp hm with h | h
      · rw [h]; dsimp [a,m]; omega
      · rw [Finset.mem_singleton.mp h]; dsimp [b,m]; omega
    omega
  have hinj : Set.InjOn ch (↑D : Set ℕ) := by
    intro j hj k hk he
    change j ∈ D at hj
    change k ∈ D at hk
    have hp := ch_path hj
    have hq := ch_path hk
    rw [← he] at hq
    have h := follow (P := low C) (fun _ h => h) hp hq
      (fun _ h => (exception_data hD hk).2.1 h.1)
    rcases h.cases_head with hh | ⟨_,hh,_⟩
    · omega
    · exact ((exception_data hD hj).2.1 hh.1).elim
  let S : Finset ℕ := (if L then {a} else ∅) ∪ (if R then {b} else ∅)
  let OK := (I i).filter (fun x => 0 < (pins C).count x)
  have hdis : Disjoint (D.image ch) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hS
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hcases : (L ∧ ch j = a) ∨ (R ∧ ch j = b) := by
      by_cases h₁ : L <;> by_cases h₂ : R
      · simpa [S,h₁,h₂] using hS
      · simpa [S,h₁,h₂] using hS
      · simpa [S,h₁,h₂] using hS
      · simp [S,h₁,h₂] at hS
    have hd := (exception_data hD hj).1
    rcases hcases with ⟨h,he⟩ | ⟨h,he⟩
    · obtain ⟨X,hx,hout⟩ := hL h
      exact active_excludes H hj hd (ch_path hj) (he ▸ hx) hout
    · obtain ⟨X,hx,hout⟩ := hR h
      exact active_excludes H hj hd (ch_path hj) (he ▸ hx) hout
  have hsub : D.image ch ∪ S ⊆ OK := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨ch_mem hj,ch_pos hj⟩
    · have hcases : (L ∧ x = a) ∨ (R ∧ x = b) := by
        by_cases h₁ : L <;> by_cases h₂ : R
        · simpa [S,h₁,h₂] using hx
        · simpa [S,h₁,h₂] using hx
        · simpa [S,h₁,h₂] using hx
        · simp [S,h₁,h₂] at hx
      rcases hcases with ⟨h,rfl⟩ | ⟨h,rfl⟩
      · exact Finset.mem_filter.mpr ⟨by simp [I,a],positive_output_path (hL h).choose_spec.1⟩
      · exact Finset.mem_filter.mpr ⟨by simp [I,b],positive_output_path (hR h).choose_spec.1⟩
  have hSc : S.card = (if L then 1 else 0) + (if R then 1 else 0) := by
    by_cases h₁ : L <;> by_cases h₂ : R <;> simp [S,h₁,h₂,hab]
  have hOK : OK.card ≤ (pins C).count a + (pins C).count b := by
    change (({a,b} : Finset ℕ).filter (fun x => 0 < (pins C).count x)).card ≤ _
    by_cases h₁ : 0 < (pins C).count a <;> by_cases h₂ : 0 < (pins C).count b <;>
      simp only [Finset.filter_insert, Finset.filter_singleton, h₁,h₂, ite_true, ite_false]
    all_goals simp [hab]
    all_goals omega
  have hcard := (Finset.card_le_card hsub).trans hOK
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_iff.mpr hinj, hSc] at hcard
  simpa only [Nat.add_assoc] using hcard

private def code (g : ℕ) (s : Bool) : ℕ := 2+2*g+(if s then 1 else 0)

private theorem code_ge (g : ℕ) (s : Bool) : 2 ≤ code g s := by
  unfold code
  omega

private theorem code_inj {g h : ℕ} {s t : Bool} (he : code g s = code h t) : g = h ∧ s = t := by
  cases s <;> cases t <;> simp [code] at he ⊢ <;> omega

private theorem group_core {n : ℕ} {C : Circuit} {A : Fin n → Fin n → Bool}
    (H : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output < n+n+C.size)
    (hrep : PEqualNP.Represents.Represents A C) (hdiag : ∀ i, A i i = false)
    (D : Finset ℕ) (B : Finset (Fin n))
    (hB : ∀ i ∈ B, low C i.val ∧ low C (n+i.val) ∧ exc C i = D) :
    ∃ head tail : Fin n → ℕ,
      (∀ i ∈ B, head i ≠ tail i) ∧
      (∀ i ∈ B, ∀ j ∈ B, A i j = true → head i = tail j) ∧
      ∀ i ∈ B, D.card + (if (B.filter (fun j => A i j = true)).Nonempty then 1 else 0) +
        (if (B.filter (fun j => A j i = true)).Nonempty then 1 else 0) ≤
        (pins C).count i.val + (pins C).count (n+i.val) := by
  classical
  let m := n+n
  let W := V m C D
  let L := fun i => (B.filter (fun j => A i j = true)).Nonempty
  let R := fun i => (B.filter (fun j => A j i = true)).Nonempty
  have pair_off (i : Fin n) (hi : i ∈ B) : W (I i) C.output = false :=
    (diag_force H i (hB i hi).2.2 ho).trans ((diag_out hrep i).trans (hdiag i))
  have small_off (i : Fin n) (hi : i ∈ B) (X : Finset ℕ) (hx : X ⊆ I i) :
      W X C.output = false := by
    have hm := vmono H (force m D) hx ho
    change W X C.output ≤ W (I i) C.output at hm
    rw [pair_off i hi] at hm
    cases he : W X C.output <;> simp_all [Bool.le_iff_imp]
  have lowL (i : Fin n) (hi : i ∈ B) :
      ∀ w < m+C.size, delta m C D i.val w → low C w :=
    fun _ hw h => delta_low H i (hB i hi).2.2 (by simp [I]) (hB i hi).1 hw h
  have lowR (i : Fin n) (hi : i ∈ B) :
      ∀ w < m+C.size, delta m C D (n+i.val) w → low C w :=
    fun _ hw h => delta_low H i (hB i hi).2.2 (by simp [I]) (hB i hi).2.1 hw h
  have edgeInfo (i : Fin n) (hi : i ∈ B) (j : Fin n) (hj : j ∈ B) (hij : A i j = true) :
      ∃ g s, event m C D i.val g s ∧ event m C D (n+j.val) g (!s) ∧
        (∀ Z, W Z g = true → W Z C.output = true) ∧
        path m C (diff (W {i.val,n+j.val}) (W ∅)) i.val C.output ∧
        path m C (diff (W {i.val,n+j.val}) (W ∅)) (n+j.val) C.output ∧
        diff (W {i.val,n+j.val}) (W ∅) C.output := by
    have hab := forced_edgelift H hrep ho D i j hij
    have ha := small_off i hi {i.val} (by simp [I])
    have hb := small_off j hj {n+j.val} (by simp [I])
    have hz := small_off i hi ∅ (Finset.empty_subset _)
    obtain ⟨g,s,he,hf⟩ := collision H ho hab ha hb
    have pass (Z : Finset ℕ) (hg : W Z g = true) : W Z C.output = true := by
      cases hZ : W Z C.output with
      | true => rfl
      | false =>
        have ht := event_follow H ho hab hZ ha hb (lowL i hi) (lowR j hj) he hf
        have hd := path_start ht (show diff (W {i.val,n+j.val}) (W Z) C.output from ⟨hab,hZ⟩)
        exact Bool.noConfusion (hg.symm.trans hd.2)
    have ht := event_follow H ho hab hz ha hb (lowL i hi) (lowR j hj) he hf
    obtain ⟨hl,hr⟩ := event_reaches H he hf ht
    exact ⟨g,s,he,hf,pass,hl,hr,hab,hz⟩
  have Ldata (i : Fin n) (hi : i ∈ B) (h : L i) :
      ∃ p : ℕ × Bool, event m C D i.val p.1 p.2 := by
    obtain ⟨j,hj⟩ := h
    obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
    obtain ⟨g,s,he,_⟩ := edgeInfo i hi j hj hij
    exact ⟨(g,s),he⟩
  have Rdata (i : Fin n) (hi : i ∈ B) (h : R i) :
      ∃ p : ℕ × Bool, event m C D (n+i.val) p.1 (!p.2) := by
    obtain ⟨j,hj⟩ := h
    obtain ⟨hj,hji⟩ := Finset.mem_filter.mp hj
    obtain ⟨g,s,_,he,_⟩ := edgeInfo j hj i hi hji
    exact ⟨(g,s),he⟩
  let lp (i : Fin n) (h : i ∈ B ∧ L i) := Classical.choose (Ldata i h.1 h.2)
  let rp (i : Fin n) (h : i ∈ B ∧ R i) := Classical.choose (Rdata i h.1 h.2)
  let head (i : Fin n) := if h : i ∈ B ∧ L i then code (lp i h).1 (lp i h).2 else 0
  let tail (i : Fin n) := if h : i ∈ B ∧ R i then code (rp i h).1 (rp i h).2 else 1
  have lp_event (i : Fin n) (h : i ∈ B ∧ L i) :
      event m C D i.val (lp i h).1 (lp i h).2 := Classical.choose_spec (Ldata i h.1 h.2)
  have rp_event (i : Fin n) (h : i ∈ B ∧ R i) :
      event m C D (n+i.val) (rp i h).1 (!(rp i h).2) := Classical.choose_spec (Rdata i h.1 h.2)
  have head_eq (i : Fin n) (hi : i ∈ B) (hL : L i) {g s}
      (he : event m C D i.val g s) : head i = code g s := by
    have h : i ∈ B ∧ L i := ⟨hi,hL⟩
    obtain ⟨h₁,h₂⟩ := event_unique H (lowL i hi) (lp_event i h) he
    simp [head, h, h₁,h₂]
  have tail_eq (i : Fin n) (hi : i ∈ B) (hR : R i) {g s}
      (he : event m C D (n+i.val) g (!s)) : tail i = code g s := by
    have h : i ∈ B ∧ R i := ⟨hi,hR⟩
    obtain ⟨h₁,h₂⟩ := event_unique H (lowR i hi) (rp_event i h) he
    have h₂' := congrArg Bool.not h₂
    simp [tail, h, h₁, Bool.not_not] at h₂' ⊢
    rw [h₂']
  refine ⟨head,tail,?_,?_,?_⟩
  · intro i hi heq
    by_cases hL : L i <;> by_cases hR : R i
    · have hL' := hL
      obtain ⟨j,hj⟩ := hL'
      obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
      obtain ⟨g,s,he,_,hpass,_⟩ := edgeInfo i hi j hj hij
      let h : i ∈ B ∧ R i := ⟨hi,hR⟩
      rw [head_eq i hi hL he, show tail i = code (rp i h).1 (rp i h).2 by
        simp [tail, h]] at heq
      obtain ⟨h₁,h₂⟩ := code_inj heq
      have hh := rp_event i h
      rw [← h₁, ← h₂] at hh
      have hg := event_two_on H (Z := I i) (by simp [I]) (by simp [I]) he hh
      exact Bool.noConfusion ((pair_off i hi).symm.trans (hpass _ hg))
    · have h : i ∈ B ∧ L i := ⟨hi,hL⟩
      have hb := code_ge (lp i h).1 (lp i h).2
      simp [head,tail,h,hR] at heq
      omega
    · have h : i ∈ B ∧ R i := ⟨hi,hR⟩
      have hb := code_ge (rp i h).1 (rp i h).2
      simp [head,tail,h,hL] at heq
      omega
    · simp [head,tail,hL,hR] at heq
  · intro i hi j hj hij
    obtain ⟨g,s,he,hf,_⟩ := edgeInfo i hi j hj hij
    exact (head_eq i hi ⟨j,Finset.mem_filter.mpr ⟨hj,hij⟩⟩ he).trans
      (tail_eq j hj ⟨i,Finset.mem_filter.mpr ⟨hi,hij⟩⟩ hf).symm
  · intro i hi
    have hb := hB i hi
    apply cell_budget H i hb.2.2 hb.1 hb.2.1 (L i) (R i)
    · intro h
      obtain ⟨j,hj⟩ := h
      obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
      obtain ⟨_,_,_,_,_,hp,_,ho'⟩ := edgeInfo i hi j hj hij
      exact ⟨_,hp,ho'⟩
    · intro h
      obtain ⟨j,hj⟩ := h
      obtain ⟨hj,hji⟩ := Finset.mem_filter.mp hj
      obtain ⟨_,_,_,_,_,_,hp,ho'⟩ := edgeInfo j hj i hi hji
      exact ⟨_,hp,ho'⟩

private theorem diag_posted {n : ℕ} (C : Circuit) (i : Fin n) (w : ℕ) :
    diag C i w = (C.wires (PEqualNP.Represents.oneEach i i)).getD w false := by
  simp [diag, val, input_pair, run, Circuit.wires]

private theorem froz_posted {n : ℕ} (C : Circuit) (i : Fin n) :
    run C.gates (freeze (n+n) C (sig C i)) (input (n+n) ∅) =
    C.gates.foldl (fun (w : List Bool) g =>
      let j := w.length - (n+n)
      let b := if j ∈ forks (n+n) C then decide (j ∈ sig C i)
               else g.op.eval (g.inputs.map (fun a => w.getD a false))
      w ++ [b]) (List.replicate (n+n) false) := by
  have he : input (n+n) ∅ = List.replicate (n+n) false := by
    simp [input, List.ofFn_const]
  rw [he]
  unfold run
  congr 1
  funext w g
  unfold freeze
  split <;> simp_all

end PEqualNP.Outside.L_lib_2625_aux

open PEqualNP.Outside.L_lib_2625_aux

theorem PEqualNP.Outside.L_lib_2625 :
  let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  ∀ (n : ℕ) (A : Fin n → Fin n → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
    PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
    (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
    PEqualNP.Represents.Represents A C → (∀ i, A i i = false) →
    let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
    let sig := fun (i : Fin n) => forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
    let frozen := fun (S : Finset ℕ) =>
      C.gates.foldl (fun (w : List Bool) g =>
        let j := w.length - (n+n)
        let b := if j ∈ forks then decide (j ∈ S)
                 else g.op.eval (g.inputs.map (fun a => w.getD a false))
        w ++ [b]) (List.replicate (n+n) false)
    let exc := fun (i : Fin n) => (sig i).filter (fun j =>
      let g := C.gates.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
      g.op.eval (g.inputs.map (fun a => (frozen (sig i)).getD a false)) = false)
    ∀ D : Finset ℕ,
      let B := Finset.univ.filter (fun i : Fin n =>
        (pins C).count i.val ≤ 1 ∧ (pins C).count (n+i.val) ≤ 1 ∧ exc i = D)
      ∃ head tail : Fin n → ℕ,
        (∀ i ∈ B, head i ≠ tail i) ∧
        (∀ i ∈ B, ∀ j ∈ B, A i j = true → head i = tail j) ∧
        ∀ i ∈ B, D.card + (if (B.filter (fun j => A i j = true)).Nonempty then 1 else 0) +
          (if (B.filter (fun j => A j i = true)).Nonempty then 1 else 0) ≤
          (pins C).count i.val + (pins C).count (n+i.val) := by
  intro postedPins n A C _ H ho _ hrep hdiag postedForks postedSig postedFrozen postedExc D B
  have hf : postedForks = forks (n+n) C := rfl
  have hs : postedSig = sig C := by
    funext i
    change postedForks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true) = _
    simp only [hf, ← diag_posted]
    rfl
  have he (i : Fin n) : postedExc i = exc C i := by
    have hz : postedFrozen (postedSig i) =
        run C.gates (freeze (n+n) C (sig C i)) (input (n+n) ∅) := by
      change C.gates.foldl (fun (w : List Bool) g =>
        let j := w.length - (n+n)
        let b := if j ∈ postedForks then decide (j ∈ postedSig i)
                 else g.op.eval (g.inputs.map (fun a => w.getD a false))
        w ++ [b]) (List.replicate (n+n) false) = _
      rw [hf, hs]
      exact (froz_posted C i).symm
    change (postedSig i).filter (fun j =>
      (gate C j).op.eval ((gate C j).inputs.map (fun a => (postedFrozen (postedSig i)).getD a false)) = false) = _
    rw [hs] at hz
    simp only [hs, hz, exc, pred, Nat.add_sub_cancel_left, froz]
    rfl
  apply group_core H ho hrep hdiag D B
  intro i hi
  change i ∈ Finset.univ.filter (fun i : Fin n =>
    (postedPins C).count i.val ≤ 1 ∧ (postedPins C).count (n+i.val) ≤ 1 ∧ postedExc i = D) at hi
  obtain ⟨_,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hi
  exact ⟨h₁,h₂,(he i).symm.trans h₃⟩
