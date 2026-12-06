import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2659_aux

open PEqualNP.CircuitLowerBounds
def adj (p : ℕ) := fun (i j : Fin (2*p)) => decide (i.val / 2 = j.val / 2 ∧ (i.val % 2 = 0 ∨ j.val % 2 = 0))
abbrev Val := ℕ → Bool
def onW (z : Val) (i : ℕ) : Val := fun k => if k = i then true else z k
def putW (m : ℕ) (f : Val → Bool) (z : Val) : Val := fun k => if k = m then f z else z k
def Dep (F : List ℕ) (R : Val → Bool) : Prop := ∀ x y : Val, (∀ w ∈ F, x w = y w) → R x = R y
def Tests {p : ℕ} (S : Finset (Fin p)) (L R : Fin p → Bool → ℕ) (z : Val) (r : Val → Bool) : Prop :=
  r z = false ∧
  (∀ i ∈ S, ∀ a, r (onW z (L i a)) = false) ∧
  (∀ i ∈ S, ∀ a, r (onW z (R i a)) = false) ∧
  (∀ i ∈ S, ∀ j ∈ S, ∀ a b, r (onW (onW z (L i a)) (R j b)) = decide (i = j ∧ (a = false ∨ b = false)))
def moveW (m : ℕ) (I : List ℕ) (w : ℕ) := if w ∈ I then m else w

-- Follow only the pins that can affect the output, counting each live gate once.
open PEqualNP.CircuitLowerBounds

def scalar (m : ℕ) (g : Gate) (v : Val) : Bool :=
  g.op.eval (g.inputs.map fun i => if i < m then v i else false)

def run (m : ℕ) (gs : List Gate) (out : ℕ) (v : Val) : Bool :=
  match gs with
  | [] => if out < m then v out else false
  | g :: tail => run (m+1) tail out (putW m (scalar m g) v)

def live (m : ℕ) (gs : List Gate) (out : ℕ) : List ℕ :=
  match gs with
  | [] => [out].filter (· < m)
  | g :: tail =>
    let T := live (m+1) tail out
    if m ∈ T then g.inputs.filter (· < m) ++ T.filter (· != m) else T

lemma live_lt {m : ℕ} {gs : List Gate} {out i : ℕ} (hi : i ∈ live m gs out) : i < m := by
  induction gs generalizing m with
  | nil => simpa [live] using (List.mem_filter.mp hi).2
  | cons g gs ih =>
    rw [live] at hi
    split at hi
    · rcases List.mem_append.mp hi with hs | hs
      · exact of_decide_eq_true (List.mem_filter.mp hs).2
      · obtain ⟨h1,h2⟩ := List.mem_filter.mp hs
        have ne : i ≠ m := by simpa using h2
        have := ih h1
        omega
    · rename_i hn
      have ne : i ≠ m := by rintro rfl; contradiction
      have := ih hi
      omega

lemma live_count {m : ℕ} {gs : List Gate} {out i : ℕ} (hi : i < m) :
    (live m gs out).count i ≤ (gs.flatMap (fun g => g.inputs) ++ [out]).count i := by
  induction gs generalizing m with
  | nil =>
    rw [live]
    exact List.filter_sublist.count_le i
  | cons g gs ih =>
    have ht := ih (m := m+1) (by omega)
    rw [live, List.flatMap_cons, List.append_assoc, List.count_append]
    split
    · rw [List.count_append]
      exact Nat.add_le_add (List.filter_sublist.count_le _) ((List.filter_sublist.count_le _).trans ht)
    · omega

lemma scalar_congr {m : ℕ} {g : Gate} {v w : Val}
    (h : ∀ i ∈ g.inputs.filter (· < m), v i = w i) : scalar m g v = scalar m g w := by
  apply congrArg g.op.eval
  apply List.map_congr_left
  intro i hi
  by_cases e : i < m
  · simpa only [ite_eq_left e] using h i (List.mem_filter.mpr ⟨hi, decide_eq_true e⟩)
  · simp [e]

lemma scalar_dep (m : ℕ) (g : Gate) : Dep (g.inputs.filter (· < m)) (scalar m g) :=
  fun _ _ h => scalar_congr h

lemma run_congr {m : ℕ} {gs : List Gate} {out : ℕ} {v w : Val}
    (h : ∀ i ∈ live m gs out, v i = w i) : run m gs out v = run m gs out w := by
  induction gs generalizing m v w with
  | nil =>
    simp only [run]
    split
    · rename_i e; exact h out (by simp [live,e])
    · rfl
  | cons g gs ih =>
    rw [run, run]
    apply ih
    intro i hi
    by_cases e : i = m
    · subst i
      simp only [putW, ite_true]
      apply scalar_congr
      exact fun j hj => h j (by rw [live]; rw [ite_eq_left hi]; exact List.mem_append_left _ hj)
    · simp only [putW, ite_eq_right e]
      apply h
      rw [live]
      split
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hi, by simpa using e⟩)
      · exact hi

lemma run_dep (m : ℕ) (gs : List Gate) (out : ℕ) : Dep (live m gs out) (run m gs out) :=
  fun _ _ h => run_congr h

lemma scalar_mono (m : ℕ) {g : Gate} (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    Monotone (scalar m g) := by
  intro v w h
  have h' (i : ℕ) : (if i < m then v i else false) ≤ (if i < m then w i else false) := by
    split
    · exact h i
    · exact le_rfl
  change g.op = GateOp.and ∨ g.op = GateOp.or at hg
  apply Bool.le_iff_imp.mpr
  rcases hg with ha | ha
  · simp only [scalar, ha, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    exact fun hv i hi => Bool.le_iff_imp.mp (h' i) (hv i hi)
  · simp only [scalar, ha, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i,hi,hv⟩
    exact ⟨i,hi,Bool.le_iff_imp.mp (h' i) hv⟩

lemma run_mono (m : ℕ) {gs : List Gate} (out : ℕ)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    Monotone (run m gs out) := by
  induction gs generalizing m with
  | nil =>
    intro v w h'
    simp only [run]
    split
    · exact h' out
    · exact le_rfl
  | cons g gs ih =>
    intro v w h'
    rw [run, run]
    apply ih (m+1) (fun j hj => h j (List.mem_cons_of_mem _ hj))
    intro i
    simp only [putW]
    split
    · exact scalar_mono m (h g (by simp)).1 h'
    · exact h' i

lemma scalar_getD (g : Gate) (x : List Bool) :
    scalar x.length g (fun i => x.getD i false) = g.op.eval (g.inputs.map fun i => x.getD i false) := by
  apply congrArg g.op.eval
  apply List.map_congr_left
  intro i _
  split
  · rfl
  · rename_i hn
    exact (List.getD_eq_default x false (Nat.le_of_not_lt hn)).symm

lemma putW_getD (x : List Bool) (g : Gate) :
    putW x.length (scalar x.length g) (fun i => x.getD i false) =
      fun i => (x ++ [g.op.eval (g.inputs.map fun j => x.getD j false)]).getD i false := by
  funext i
  dsimp only [putW]
  split
  · rename_i e
    subst i
    rw [scalar_getD, List.getD_eq_getElem?_getD, List.getElem?_concat_length]
    rfl
  · rename_i e
    by_cases hi : i < x.length
    · exact (List.getD_append _ _ _ _ hi).symm
    · rw [List.getD_eq_default x false (by omega), List.getD_eq_default _ false (by simp; omega)]

lemma run_eq_eval (C : Circuit) (x : List Bool) :
    run x.length C.gates C.output (fun i => x.getD i false) = C.eval x := by
  rcases C with ⟨gs,out⟩
  simp only [Circuit.eval,Circuit.wires]
  induction gs generalizing x with
  | nil =>
    simp only [run, List.foldl_nil]
    split
    · rfl
    · rename_i hn
      exact (List.getD_eq_default x false (Nat.le_of_not_lt hn)).symm
  | cons g gs ih =>
    rw [run, putW_getD, List.foldl_cons]
    simpa only [List.length_append, List.length_singleton] using
      ih (x ++ [g.op.eval (g.inputs.map fun j => x.getD j false)])

-- If a gate erased one signal, it would erase every neighbor and hence the whole path.
private lemma not_three_in (I : List ℕ) (hlen : I.length ≤ 2)
    {x y z : ℕ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) : False := by
  have hs : ({x, y, z} : Finset ℕ) ⊆ I.toFinset := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> simp_all
  have hc := (Finset.card_le_card hs).trans I.toFinset_card_le
  simp [hxy,hyz,hxz] at hc
  omega

private lemma no_erased_block (I : List ℕ) (hlen : I.length ≤ 2)
    {a b c d : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (killed : ℕ → Prop) (hkill : ∀ x, killed x → x ∈ I)
    (he1 : killed a ↔ killed b) (he2 : killed c ↔ killed b) (he3 : killed a ↔ killed d) :
    ¬killed a ∧ ¬killed b ∧ ¬killed c ∧ ¬killed d := by
  have ha : ¬killed a := by
    intro ha
    have hb := he1.mp ha
    exact not_three_in I hlen hab hbc hac (hkill _ ha) (hkill _ hb) (hkill _ (he2.mpr hb))
  exact ⟨ha, mt he1.mpr ha, mt (fun h => he1.mpr (he2.mp h)) ha, mt he3.mpr ha⟩

private def erasedT (I : List ℕ) (f : Val → Bool) (z : Val) (x : ℕ) : Prop :=
  x ∈ I ∧ f (onW z x) = f z

private lemma onW_mono (z : Val) (x : ℕ) : z ≤ onW z x := by
  intro t
  simp only [onW]
  split
  · exact Bool.le_true _
  · exact le_rfl

private lemma onW_swap (z : Val) (x y : ℕ) :
    onW (onW z x) y = onW (onW z y) x := by
  funext w
  by_cases hx : w = x <;> by_cases hy : w = y <;> simp [onW,hx,hy]

private lemma onW_outside {I : List ℕ} {f : Val → Bool} (hf : Dep I f)
    {x : ℕ} (hx : x ∉ I) (v : Val) : f (onW v x) = f v := by
  apply hf
  intro w hw
  have hn : w ≠ x := by rintro rfl; exact hx hw
  simp [onW,hn]

private lemma onW_touched {I : List ℕ} {f : Val → Bool} {z : Val} (hm : Monotone f)
    {x : ℕ} (hx : x ∈ I) (hn : ¬erasedT I f z x)
    {v : Val} (hv : z ≤ v) : f (onW v x) = true := by
  have hlt : f z < f (onW z x) :=
    lt_of_le_of_ne (hm (onW_mono _ _)) (fun he => hn ⟨hx, he.symm⟩)
  have hs : f (onW z x) = true := by
    by_contra h
    rw [Bool.eq_false_of_not_eq_true h] at hlt
    exact (not_lt_of_ge (Bool.false_le _)) hlt
  have hle : onW z x ≤ onW v x := by
    intro w
    by_cases hw : w = x
    · simp [onW,hw]
    · simpa [onW,hw] using hv w
  exact Bool.le_iff_imp.mp (hm hle) hs

private lemma erased_next {I T : List ℕ} {f r : Val → Bool} {z : Val} {m x y : ℕ}
    (hf : Dep I f) (hm : Monotone f) (hr : Dep T r)
    (hclean : x ∈ I → x ∉ T)
    (hedge : r (putW m f (onW (onW z x) y)) = true)
    (hs : r (putW m f (onW z y)) = false)
    (hx : erasedT I f z x) : erasedT I f z y := by
  by_contra hy
  have he : f (onW (onW z x) y) = f (onW z y) := by
    by_cases h : y ∈ I
    · rw [onW_touched hm h hy (onW_mono z x), onW_touched hm h hy le_rfl]
    · rw [onW_outside hf h, onW_outside hf h, hx.2]
  have hh : r (putW m f (onW (onW z x) y)) = r (putW m f (onW z y)) := by
    apply hr
    intro w hw
    have hn : w ≠ x := by rintro rfl; exact hclean hx.1 hw
    simp only [putW,he]
    by_cases hy' : w = y <;> simp [onW,hy',hn]
  rw [hedge,hs] at hh
  contradiction

private lemma move_signal {I T : List ℕ} {f : Val → Bool} {z v : Val} {m x : ℕ}
    (hf : Dep I f) (hm : Monotone f) (hx : x < m)
    (hclean : x ∈ I → x ∉ T) (hn : ¬erasedT I f z x)
    (hv : z ≤ v) (w : ℕ) (hw : w ∈ T) :
    putW m f (onW v x) w = onW (putW m f v) (moveW m I x) w := by
  by_cases h : x ∈ I
  · have hn' : w ≠ x := by rintro rfl; exact hclean h hw
    have he := onW_touched hm h hn hv
    simp only [putW,he,moveW,ite_eq_left h]
    by_cases h' : w = m <;> simp [onW,putW,h',hn']
  · have he := onW_outside hf h v
    simp only [putW,he,moveW,ite_eq_right h]
    by_cases h' : w = m
    · subst w
      simp [onW,putW,ne_of_gt hx]
    · simp [onW,putW,h']

private lemma onW_same (z : Val) (x : ℕ) : onW (onW z x) x = onW z x := by
  funext w; by_cases h : w = x <;> simp [onW,h]

lemma trans {p m : ℕ} {I T : List ℕ} {S : Finset (Fin p)} {L R : Fin p → Bool → ℕ}
    {z : Val} {r f : Val → Bool}
    (hI : I.length ≤ 2) (_hlt : ∀ w ∈ I, w < m) (hf : Dep I f) (hm : Monotone f) (hr : Dep T r)
    (hclean : ∀ i ∈ S, ∀ a, (L i a ∈ I → L i a ∉ T) ∧ (R i a ∈ I → R i a ∉ T))
    (hw : ∀ i ∈ S, ∀ a, L i a < m ∧ R i a < m)
    (ht : Tests S L R z (fun v => r (putW m f v))) :
    Tests S (fun i a => moveW m I (L i a)) (fun i a => moveW m I (R i a)) (putW m f z) r
    := by
  obtain ⟨hzero,hL,hR,hLR⟩ := ht
  have safe : ∀ i ∈ S, ∀ a, (¬ erasedT I f z (L i a)) ∧ (¬ erasedT I f z (R i a)) := by
    intro i hi
    have edge : ∀ a b, a = false ∨ b = false →
        r (putW m f (onW (onW z (L i a)) (R i b))) = true := by
      intro a b hab
      simpa [hab] using hLR i hi i hi a b
    have both : ∀ a b, a = false ∨ b = false →
        (erasedT I f z (L i a) ↔ erasedT I f z (R i b)) := by
      intro a b hab
      have he := edge a b hab
      constructor
      · exact erased_next hf hm hr (hclean i hi a).1 he (hR i hi b)
      · rw [onW_swap] at he
        exact erased_next hf hm hr (hclean i hi b).2 he (hL i hi a)
    have ne : ∀ a, L i a ≠ R i false := by
      intro a ha
      have he := edge a false (Or.inr rfl)
      rw [ha,onW_same] at he
      exact Bool.false_ne_true ((hR i hi false).symm.trans he)
    have neL : L i false ≠ L i true := by
      intro he
      have ee := edge false true (Or.inl rfl)
      rw [he] at ee
      have hh : r (putW m f (onW (onW z (L i true)) (R i true))) = false :=
        by simpa using hLR i hi i hi true true
      exact Bool.false_ne_true (hh.symm.trans ee)
    obtain ⟨ha,hb,hc,hd⟩ := no_erased_block I hI (ne false) (Ne.symm (ne true)) neL
      (erasedT I f z) (fun _ h => h.1) (both false false (Or.inl rfl))
      (both true false (Or.inr rfl)) (both false true (Or.inl rfl))
    rintro (_ | _)
    · exact ⟨ha,hb⟩
    · exact ⟨hc,hd⟩
  refine ⟨hzero,?_,?_,?_⟩
  · intro i hi a
    exact (hr _ _ (move_signal hf hm (hw i hi a).1 (hclean i hi a).1
      (safe i hi a).1 le_rfl)).symm.trans (hL i hi a)
  · intro i hi b
    exact (hr _ _ (move_signal hf hm (hw i hi b).2 (hclean i hi b).2
      (safe i hi b).2 le_rfl)).symm.trans (hR i hi b)
  · intro i hi j hj a b
    refine Eq.trans ?_ (hLR i hi j hj a b)
    symm
    apply hr
    intro w hw'
    rw [move_signal hf hm (hw j hj b).2 (hclean j hj b).2 (safe j hj b).2
      (onW_mono z (L i a)) w hw']
    have eq := move_signal hf hm (hw i hi a).1 (hclean i hi a).1
      (safe i hi a).1 le_rfl w hw'
    change (if w = moveW m I (R j b) then true else
      putW m f (onW z (L i a)) w) = _
    rw [eq]
    rfl

open PEqualNP.CircuitLowerBounds

def raw (gs : List Gate) (out : ℕ) := gs.flatMap (fun g => g.inputs) ++ [out]

def budget (m : ℕ) (gs : List Gate) (out : ℕ) :=
  ((Finset.range gs.length).filter (fun j => 2 ≤ (raw gs out).count (m+j))).card

lemma budget_step (m : ℕ) (g : Gate) (gs : List Gate) (out : ℕ) :
    budget (m+1) gs out + (if 2 ≤ (raw gs out).count m then 1 else 0) ≤ budget m (g::gs) out := by
  have hraw : raw (g :: gs) out = g.inputs ++ raw gs out := by
    simp only [raw, List.flatMap_cons, List.append_assoc]
  simp only [budget, Finset.card_filter, List.length_cons]
  rw [Finset.sum_range_succ']
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro j _
    rw [hraw, List.count_append, show m + (j + 1) = m + 1 + j by omega]
    split_ifs <;> omega
  · rw [hraw, List.count_append, Nat.add_zero]
    split_ifs <;> omega

lemma total_pins {n : ℕ} {F : List ℕ} (hlt : ∀ w ∈ F, w < n) :
    ∑ w ∈ Finset.range n, F.count w = F.length := by
  induction F with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ Finset.range n := Finset.mem_range.mpr (hlt x List.mem_cons_self)
    have hs := ih (fun w hw => hlt w (List.mem_cons_of_mem x hw))
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, hs, List.length_cons]
    rw [Finset.sum_ite_eq, ite_eq_left hx]

lemma initial_pins {p : ℕ} {F : List ℕ} (h : ∀ w < 2*p+2*p, w ∈ F)
    (hlt : ∀ w ∈ F, w < 2*p+2*p) :
    2*p+2*p + ((Finset.range (2*p+2*p)).filter (fun w => 2 ≤ F.count w)).card ≤ F.length := by
  have hsum : (∑ _w ∈ Finset.range (2*p+2*p), (1 : ℕ)) = 2*p+2*p := by simp
  rw [Finset.card_filter, ← total_pins hlt]
  conv => lhs; lhs; rw [← hsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hw
  have hw' := List.count_pos_iff.mpr (h w (Finset.mem_range.mp hw))
  split_ifs <;> omega

-- Different blocks have different rows and columns. One wire can serve at most one of each.
section SignalCounts
variable {p : ℕ} {S : Finset (Fin p)} {L R : Fin p → Bool → ℕ} {z : Val} {r : Val → Bool} {F : List ℕ}
lemma tests_sub (ht : Tests S L R z r) {U : Finset (Fin p)} (hu : U ⊆ S) : Tests U L R z r :=
  ⟨ht.1, fun i hi => ht.2.1 i (hu hi), fun i hi => ht.2.2.1 i (hu hi),
   fun i hi j hj => ht.2.2.2 i (hu hi) j (hu hj)⟩

lemma tests_mem (ht : Tests S L R z r) (d : Dep F r) (i : Fin p) (hi : i ∈ S) (a : Bool) :
    L i a ∈ F ∧ R i a ∈ F := by
  constructor
  · by_contra ha
    have he := d (onW (onW z (L i a)) (R i false)) (onW z (R i false)) (by
      intro w hw
      have h : w ≠ L i a := by rintro rfl; contradiction
      simp [onW, h])
    rw [ht.2.2.2 i hi i hi, ht.2.2.1 i hi] at he
    simp at he
  · by_contra ha
    have he := d (onW (onW z (L i false)) (R i a)) (onW z (L i false)) (by
      intro w hw
      have h : w ≠ R i a := by rintro rfl; contradiction
      simp [onW, h])
    rw [ht.2.2.2 i hi i hi, ht.2.1 i hi] at he
    simp at he

lemma tests_cap (ht : Tests S L R z r) (m : ℕ) :
    (S.filter (fun i => ∃ a, L i a = m ∨ R i a = m)).card ≤ 2 := by
  let A := S.filter (fun i => ∃ a, L i a = m)
  let B := S.filter (fun i => ∃ a, R i a = m)
  have hA : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi', a, ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', b, hb⟩ := Finset.mem_filter.mp hj
    have h₁ := ht.2.2.2 i hi' j hj' a false
    have h₂ := ht.2.2.2 j hj' j hj' b false
    rw [ha] at h₁
    rw [hb] at h₂
    have h := h₁.symm.trans h₂
    simpa using h
  have hB : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi', a, ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', b, hb⟩ := Finset.mem_filter.mp hj
    have h₁ := ht.2.2.2 i hi' j hj' false b
    have h₂ := ht.2.2.2 i hi' i hi' false a
    rw [hb] at h₁
    rw [ha] at h₂
    have h := h₁.symm.trans h₂
    simpa using h
  refine le_trans (Finset.card_le_card (t := A ∪ B) ?_) ((Finset.card_union_le _ _).trans (by omega))
  intro i hi
  obtain ⟨hi', a, ha⟩ := Finset.mem_filter.mp hi
  rcases ha with ha | ha
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hi', a, ha⟩))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hi', a, ha⟩))

def Single (S : Finset (Fin p)) (L R : Fin p → Bool → ℕ) (F : List ℕ) : Prop :=
  ∀ i ∈ S, ∀ a, F.count (L i a) ≤ 1 ∧ F.count (R i a) ≤ 1

lemma next_clean {I T : List ℕ} {m w : ℕ} (hw : w < m)
    (hc : (I ++ T.filter (· != m)).count w ≤ 1) :
    (w ∈ I → w ∉ T) ∧ (moveW m I w ≠ m → T.count (moveW m I w) ≤ 1) := by
  rw [List.count_append, List.count_filter (by simp [Nat.ne_of_lt hw])] at hc
  constructor
  · intro ha hb
    have := List.count_pos_iff.mpr ha
    have := List.count_pos_iff.mpr hb
    omega
  · simp only [moveW]
    split <;> simp_all; omega

lemma pin_len (T : List ℕ) (m : ℕ) :
    (T.filter (· != m)).length + T.count m = T.length := by
  induction T with
  | nil => simp
  | cons a T ih =>
    by_cases h : a = m
    · subst a; simp; omega
    · simp [h]; omega

lemma after_charge (ht : Tests S L R z r) (T : List ℕ) (m : ℕ)
    (hc : ∀ i ∈ S, ∀ a, (L i a ≠ m → T.count (L i a) ≤ 1) ∧ (R i a ≠ m → T.count (R i a) ≤ 1)) :
    ∃ U ⊆ S, Single U L R T ∧ S.card ≤ U.card + 2*(if 2 ≤ T.count m then 1 else 0) := by
  by_cases h : 2 ≤ T.count m
  · let Q := fun i => ∃ a, L i a = m ∨ R i a = m
    have eq := Finset.card_filter_add_card_filter_not (s:=S) Q
    have hl : (S.filter Q).card ≤ 2 := tests_cap ht m
    refine ⟨S.filter (fun i => ¬ Q i), Finset.filter_subset _ _, ?_, ?_⟩
    · intro i hi a
      obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hi
      exact ⟨(hc i hs a).1 (fun hh => hn ⟨a,Or.inl hh⟩), (hc i hs a).2 (fun hh => hn ⟨a,Or.inr hh⟩)⟩
    · rw [ite_eq_left h]; omega
  · refine ⟨S, by exact fun _ h => h, ?_, by omega⟩
    intro i hi a
    specialize hc i hi a
    by_cases hl : L i a = m <;> by_cases hr : R i a = m <;> simp_all
end SignalCounts

def side (p : ℕ) (i : Fin p) (a : Bool) : ℕ := 2*i.val + a.toNat

lemma side_lt {p : ℕ} (i : Fin p) (a : Bool) : side p i a < 2*p := by
  unfold side
  have := Bool.toNat_le a
  omega

lemma side_inj {p : ℕ} {i j : Fin p} {a b : Bool} (h : side p i a = side p j b) : i = j := by
  unfold side at h
  have := Bool.toNat_le a
  have := Bool.toNat_le b
  apply Fin.ext
  omega

lemma side_all {p w : ℕ} (h : w < 2*p + 2*p) :
    ∃ i : Fin p, ∃ a : Bool, w = side p i a ∨ w = 2*p + side p i a := by
  have part : ∀ x : ℕ, x < 2*p → ∃ i : Fin p, ∃ a : Bool, x = side p i a := by
    intro x hx
    refine ⟨⟨x / 2, by omega⟩, ?_⟩
    by_cases h0 : x % 2 = 0
    · exact ⟨false, by simp [side]; omega⟩
    · exact ⟨true, by simp [side]; omega⟩
  by_cases hw : w < 2*p
  · obtain ⟨i, a, ha⟩ := part w hw
    exact ⟨i, a, Or.inl ha⟩
  · obtain ⟨i, a, ha⟩ := part (w - 2*p) (by omega)
    exact ⟨i, a, Or.inr (by omega)⟩

lemma readOneEachW {n : ℕ} (u v : Fin n) :
    (fun k => (PEqualNP.Represents.oneEach u v).getD k false) =
      onW (onW (fun _ => false) u.val) (n + v.val) := by
  funext k
  unfold PEqualNP.Represents.oneEach onW
  rw [List.getD_eq_getElem?_getD]
  by_cases hl : k < n
  · rw [List.getElem?_append_left (by simpa using hl)]
    have ho : k ≠ n + v.val := by omega
    simp [hl, ho, Fin.ext_iff]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hl), List.length_ofFn]
    have hu : k ≠ u.val := by omega
    by_cases hr : k - n < n
    · have he : k - n = v.val ↔ k = n + v.val := by omega
      simp [hr, hu, Fin.ext_iff, he]
    · have ho : k ≠ n + v.val := by omega
      simp [hr, hu, ho]

lemma initial {p : ℕ} (hp : 2 ≤ p) {r : Val → Bool} (hm : Monotone r)
    (hr : ∀ i j : Fin (2*p), r (fun k => (PEqualNP.Represents.oneEach i j).getD k false) = adj p i j) :
    Tests Finset.univ (side p) (fun i a => 2*p + side p i a) (fun _ => false) r := by
  have pairs : ∀ (i j : Fin p) (a b : Bool),
      r (onW (onW (fun _ => false) (side p i a)) (2*p + side p j b)) =
        decide (i = j ∧ (a = false ∨ b = false)) := by
    intro i j a b
    have hb := hr ⟨side p i a, side_lt i a⟩ ⟨side p j b, side_lt j b⟩
    rw [readOneEachW] at hb
    refine hb.trans ?_
    simp only [adj, side, Fin.ext_iff]
    cases a <;> cases b <;> simp <;> omega
  have diff : ∀ i : Fin p, ∃ j : Fin p, i ≠ j := by
    intro i
    by_cases hj : i.val = 0
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, hj]⟩
    · exact ⟨⟨0, by omega⟩, by simpa [Fin.ext_iff]⟩
  have singleL : ∀ i : Fin p, ∀ a, r (onW (fun _ => false) (side p i a)) = false := by
    intro i a
    obtain ⟨j, hj⟩ := diff i
    have h := pairs i j a false
    simp [hj] at h
    refine le_antisymm (le_trans (hm ?_) h.le) (Bool.false_le _)
    intro k
    simp only [onW]
    split <;> simp
  have singleR : ∀ j : Fin p, ∀ b, r (onW (fun _ => false) (2*p + side p j b)) = false := by
    intro j b
    obtain ⟨i, hi⟩ := diff j
    have h := pairs i j false b
    simp [Ne.symm hi] at h
    refine le_antisymm (le_trans (hm ?_) h.le) (Bool.false_le _)
    intro k
    simp only [onW]
    split <;> simp
  refine ⟨?_, fun i _ => singleL i, fun j _ => singleR j, fun i _ j _ => pairs i j⟩
  exact le_antisymm (le_trans (hm (fun _ => Bool.false_le _)) (singleL ⟨0, by omega⟩ false).le)
    (Bool.false_le _)

-- A repeated input pin can pay for one block before any gates are evaluated.
lemma start {p : ℕ} (F : List ℕ) (h : ∀ w < 2*p+2*p, w ∈ F)
    (hlt : ∀ w ∈ F, w < 2*p+2*p) :
    ∃ S : Finset (Fin p), Single S (side p) (fun i a => 2*p + side p i a) F ∧
      2*p+2*p + (p - S.card) ≤ F.length := by
  let D := (Finset.range (2*p+2*p)).filter (fun w => 2 ≤ F.count w)
  let block := fun w : ℕ => if w < 2*p then w / 2 else (w - 2*p) / 2
  let Q := fun i : Fin p => i.val ∈ D.image block
  have hb : (Finset.univ.filter Q).card ≤ D.card := by
    refine le_trans ?_ (Finset.card_image_le (s := D) (f := block))
    apply Finset.card_le_card_of_injOn Fin.val
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · exact fun _ _ _ _ he => Fin.ext he
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) Q
  rw [Finset.card_univ, Fintype.card_fin] at he
  have hc : 2*p+2*p + D.card ≤ F.length := initial_pins h hlt
  refine ⟨Finset.univ.filter (fun i => ¬ Q i), ?_, by omega⟩
  intro i hi a
  have hi' : i.val ∉ D.image block := (Finset.mem_filter.mp hi).2
  have hs := side_lt i a
  have hd : side p i a / 2 = i.val := by
    unfold side
    have := Bool.toNat_le a
    omega
  constructor
  · by_contra! hbad
    apply hi'
    refine Finset.mem_image.mpr ⟨side p i a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbad⟩, ?_⟩
    simp [block, hs, hd]
  · by_contra! hbad
    apply hi'
    refine Finset.mem_image.mpr ⟨2*p + side p i a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbad⟩, ?_⟩
    simp [block, hd]

-- Each repeated internal wire pays for at most two blocks and costs at least one extra pin.
open PEqualNP.CircuitLowerBounds
lemma tally_empty {p m out : ℕ} {S : Finset (Fin p)} {L R : Fin p → Bool → ℕ} {z : Val}
    (ht : Tests S L R z (run m [] out)) : S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hh := ht.2.2.2 i hi i hi false false
  have hl := ht.2.1 i hi false
  have hr := ht.2.2.1 i hi false
  simp only [run, onW] at hh hl hr
  split_ifs at hh hl hr <;> simp_all

set_option maxHeartbeats 1400000 in
lemma residual {p : ℕ} (gs : List Gate) (out m : ℕ) (S : Finset (Fin p))
    (L R : Fin p → Bool → ℕ) (z : Val)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (ht : Tests S L R z (run m gs out)) (hc : Single S L R (live m gs out)) :
    2 * (live m gs out).length + S.card ≤ 2 * (gs.length + 1) ∧
    (live m gs out).length + S.card ≤ gs.length + 1 + budget m gs out := by
  induction gs generalizing m S L R z with
  | nil =>
    have hb : (live m [] out).length ≤ 1 := List.length_filter_le _ [out]
    rw [tally_empty ht, Finset.card_empty, List.length_nil]
    omega
  | cons g gs ih =>
    let T := live (m+1) gs out
    let I := g.inputs.filter (· < m)
    have hg' := hg g (by simp)
    have rest : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 :=
      fun a ha => hg a (List.mem_cons_of_mem _ ha)
    have hb := budget_step m g gs out
    by_cases h : m ∈ T
    · have hF : live m (g :: gs) out = I ++ T.filter (· != m) := by
        rw [live]; exact ite_eq_left h
      have hw : ∀ i ∈ S, ∀ a, L i a < m ∧ R i a < m := by
        intro i hi a
        obtain ⟨hl,hr⟩ := tests_mem ht (run_dep _ _ _) i hi a
        exact ⟨live_lt hl,live_lt hr⟩
      rw [hF] at hc ⊢
      have hI : I.length ≤ 2 := (List.length_filter_le _ _).trans hg'.2
      have hlt : ∀ w ∈ I, w < m := fun _ hw' => of_decide_eq_true (List.mem_filter.mp hw').2
      have ht' := PEqualNP.Outside.L_lib_2659_aux.trans (m:=m) (L:=L) (R:=R) (z:=z) (S:=S) hI hlt (scalar_dep m g)
        (scalar_mono m hg'.1) (run_dep (m+1) gs out)
        (fun i hi a => ⟨(next_clean (hw i hi a).1 (hc i hi a).1).1,
                        (next_clean (hw i hi a).2 (hc i hi a).2).1⟩) hw ht
      obtain ⟨U,hu,hs,hb'⟩ := after_charge ht' T m
        (fun i hi a => ⟨(next_clean (hw i hi a).1 (hc i hi a).1).2,
                        (next_clean (hw i hi a).2 (hc i hi a).2).2⟩)
      obtain ⟨hi1,hi2⟩ := ih (m+1) U _ _ _ rest (tests_sub ht' hu) hs
      have he := pin_len T m
      have hpos : 0 < T.count m := List.count_pos_iff.mpr h
      have hcount : T.count m ≤ (raw gs out).count m := live_count (Nat.lt_succ_self m)
      change 2 * T.length + U.card ≤ _ at hi1
      change T.length + U.card ≤ _ at hi2
      rw [List.length_append, List.length_cons]
      split_ifs at hb' hb <;> omega
    · have hF : live m (g :: gs) out = T := by rw [live]; exact ite_eq_right h
      have he : run m (g :: gs) out = run (m+1) gs out := by
        funext v
        rw [run]
        apply run_congr
        intro w hw
        have hn : w ≠ m := by rintro rfl; exact h hw
        simp [putW,hn]
      rw [he] at ht
      rw [hF] at hc ⊢
      obtain ⟨hi1,hi2⟩ := ih (m+1) S L R z rest ht hc
      rw [List.length_cons]
      unfold T
      omega

lemma lower {p : ℕ} (hp : 2 ≤ p) (C : Circuit) (hc : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (adj p) C) :
    5*p ≤ C.size + 1 + min (budget (2*p+2*p) C.gates C.output) (p/2) := by
  have ht := initial hp (run_mono (2*p+2*p) (gs:=C.gates) C.output hc) (by
    intro i j
    have h := run_eq_eval C (PEqualNP.Represents.oneEach i j)
    rw [show (PEqualNP.Represents.oneEach i j).length = 2*p + 2*p by
      simp [PEqualNP.Represents.oneEach]] at h
    exact h.trans (hr i j))
  let F := live (2*p+2*p) C.gates C.output
  have hv : ∀ w < 2*p+2*p, w ∈ F := by
    intro w hw
    obtain ⟨i,a,h⟩ := side_all hw
    have he := tests_mem ht (run_dep _ _ _) i (Finset.mem_univ _) a
    rcases h with h|h
    · rw [h]; exact he.1
    · rw [h]; exact he.2
  obtain ⟨S,hs,hb⟩ := start (p:=p) F hv (fun _ h => live_lt h)
  have hi := residual C.gates C.output (2*p+2*p) S _ _ _ hc
    (tests_sub ht (Finset.subset_univ _)) hs
  unfold F at hb
  unfold Circuit.size
  omega

-- Build pairs of paths using one shared disjunction, then join their outputs.
open PEqualNP.CircuitLowerBounds

def uOr (a b : ℕ) : Gate := ⟨.or, [a,b]⟩
def uAnd (a b : ℕ) : Gate := ⟨.and, [a,b]⟩

def sing (n k m : ℕ) : List Gate := [
  uOr (2*k) (2*k+1),
  uAnd m (n+2*k),
  uAnd (2*k) (n+2*k+1),
  uOr (m+1) (m+2)]

def pair (n k m : ℕ) : List Gate := [
  uOr (2*k) (n+2*k+2),
  uOr m (n+2*k+3),
  uOr (n+2*k+1) (2*k+2),
  uAnd (m+1) (m+2),
  uOr m (2*k+1),
  uOr (n+2*k) (2*k+3),
  uAnd (m+4) (m+5),
  uOr (m+3) (m+6)]

def addChunk (n : ℕ) (G L : List Gate) : List Gate :=
  if G.length = 0 then L else
    G ++ L ++ [uOr (n+n+G.length-1) (n+n+G.length+L.length-1)]

def shared (n : ℕ) (G : List Gate) : ℕ :=
  let pins := G.flatMap (fun g => g.inputs) ++ [n+n+G.length-1]
  ((Finset.range G.length).filter (fun j => 2 ≤ pins.count (n+n+j))).card

open PEqualNP.Represents

def stepB (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma stepLen (w : List Bool) (g : Gate) : (stepB w g).length = w.length + 1 := by
  simp [stepB]

lemma blockLen (G : List Gate) (w : List Bool) : (G.foldl stepB w).length = w.length + G.length := by
  induction G generalizing w with
  | nil => simp
  | cons g G ih => simp only [List.foldl_cons, ih, stepLen, List.length_cons]; omega

lemma blockBefore (G : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (G.foldl stepB w).getD i false = w.getD i false := by
  induction G generalizing w with
  | nil => rfl
  | cons g G ih =>
    rw [List.foldl_cons, ih _ (by rw [stepLen]; omega)]
    exact List.getD_append _ _ _ _ hi

lemma stepBefore (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (stepB w g).getD i false = w.getD i false := List.getD_append _ _ _ _ hi

lemma stepAt (w : List Bool) (g : Gate) (i : ℕ) (hi : i = w.length) :
    (stepB w g).getD i false = g.op.eval (g.inputs.map fun j => w.getD j false) := by
  subst i
  rw [stepB, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

lemma stepOr (w : List Bool) (a b i : ℕ) (hi : i = w.length) :
    (stepB w (uOr a b)).getD i false = (w.getD a false || w.getD b false) := by
  rw [stepAt w _ _ hi]; simp [uOr, GateOp.eval]

lemma stepAnd (w : List Bool) (a b i : ℕ) (hi : i = w.length) :
    (stepB w (uAnd a b)).getD i false = (w.getD a false && w.getD b false) := by
  rw [stepAt w _ _ hi]; simp [uAnd, GateOp.eval]

lemma readLeft {n : ℕ} (i j : Fin n) (k : ℕ) (hk : k < n) :
    (oneEach i j).getD k false = decide (k = i.val) := by
  rw [oneEach, List.getD_append _ _ _ _ (by simpa using hk),
    List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
  simp [Fin.ext_iff]

lemma readRight {n : ℕ} (i j : Fin n) (k : ℕ) (hk : k < n) :
    (oneEach i j).getD (n+k) false = decide (k = j.val) := by
  rw [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [hk, Fin.ext_iff]

lemma singEval {n : ℕ} (i j : Fin n) (k : ℕ) (hk : 2*k+1<n) (G : List Gate) :
    let m := n+n+G.length
    ((sing n k m).foldl stepB (G.foldl stepB (oneEach i j))).getD (m+3) false = true ↔
      i.val / 2 = j.val / 2 ∧ (i.val % 2 = 0 ∨ j.val % 2 = 0) ∧ i.val/2=k := by
  have hlen : (oneEach i j).length = n+n := by simp [oneEach]
  dsimp only [sing]
  simp (disch := (first | simp only [stepLen, blockLen, hlen] <;> omega | omega)) only [
    List.foldl_cons, List.foldl_nil, stepOr, stepAnd, stepBefore, blockBefore,
    show n+2*k+1=n+(2*k+1) by omega, readLeft, readRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

set_option maxHeartbeats 1000000 in
lemma pairEval {n : ℕ} (i j : Fin n) (k : ℕ) (hk : 2*k+3<n) (G : List Gate) :
    let m := n+n+G.length
    ((pair n k m).foldl stepB (G.foldl stepB (oneEach i j))).getD (m+7) false = true ↔
      i.val / 2 = j.val / 2 ∧ (i.val % 2 = 0 ∨ j.val % 2 = 0) ∧ k ≤ i.val/2 ∧ i.val/2 < k+2 := by
  have hlen : (oneEach i j).length = n+n := by simp [oneEach]
  dsimp only [pair]
  simp (disch := (first | simp only [stepLen, blockLen, hlen] <;> omega | omega)) only [
    List.foldl_cons, List.foldl_nil, stepOr, stepAnd, stepBefore, blockBefore,
    show n+2*k+1=n+(2*k+1) by omega, show n+2*k+2=n+(2*k+2) by omega,
    show n+2*k+3=n+(2*k+3) by omega, readLeft, readRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

def readOut (n : ℕ) (G : List Gate) (i j : Fin n) : Prop :=
  G.length ≠ 0 ∧ (G.foldl stepB (oneEach i j)).getD (n+n+G.length-1) false = true

lemma readJoin (n : ℕ) (G L : List Gate) (hl : 0 < L.length) (i j : Fin n) :
    readOut n (addChunk n G L) i j ↔ readOut n G i j ∨
      (L.foldl stepB (G.foldl stepB (oneEach i j))).getD (n+n+G.length+L.length-1) false = true := by
  have hx : (oneEach i j).length = n+n := by simp [oneEach]
  by_cases he : G.length = 0
  · have hg := List.length_eq_zero_iff.mp he
    subst G
    simp [readOut, addChunk, hl.ne']
  rw [addChunk, ite_eq_right he, readOut, readOut, and_iff_right he, and_iff_right (by simp)]
  simp only [List.foldl_append, List.length_append, List.length_cons, List.length_nil,
    List.foldl_cons, List.foldl_nil]
  rw [stepOr _ _ _ _ (by rw [blockLen, blockLen, hx]; omega), Bool.or_eq_true,
    blockBefore L _ _ (by rw [blockLen, hx]; omega)]

def works (n k : ℕ) (G : List Gate) : Prop :=
  ∀ i j : Fin n, readOut n G i j ↔ i.val / 2 = j.val / 2 ∧ (i.val % 2 = 0 ∨ j.val % 2 = 0) ∧ i.val/2 < k

lemma worksSing (n k : ℕ) (G : List Gate) (hg : works n k G) (hk : 2*k+1 < n) :
    works n (k+1) (addChunk n G (sing n k (n+n+G.length))) := by
  intro i j
  rw [readJoin _ _ _ (by simp [sing]), hg]
  rw [show n+n+G.length+(sing n k (n+n+G.length)).length-1=n+n+G.length+3 by simp [sing]]
  have H := singEval i j k hk G
  dsimp only at H
  rw [H]
  omega

lemma worksPair (n k : ℕ) (G : List Gate) (hg : works n k G) (hk : 2*k+3 < n) :
    works n (k+2) (addChunk n G (pair n k (n+n+G.length))) := by
  intro i j
  rw [readJoin _ _ _ (by simp [pair]), hg]
  rw [show n+n+G.length+(pair n k (n+n+G.length)).length-1=n+n+G.length+7 by simp [pair]]
  have H := pairEval i j k hk G
  dsimp only at H
  rw [H]
  omega

def uValid : ℕ → List Gate → Prop
  | _, [] => True
  | m, g :: gs =>
      (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      g.inputs.length = 2 ∧ (∀ i ∈ g.inputs, i < m) ∧ uValid (m+1) gs

lemma uValidAO {m : ℕ} {G : List Gate} {a : ℕ} (hg : uValid m G) :
    PEqualNP.TopForm.IsAO2 m ⟨G,a⟩ := by
  induction G generalizing m with
  | nil =>
    exact ⟨by simp [PEqualNP.EdgeOwnership.AndOrOnly],
      by simp [PEqualNP.MetaComplexity.NestedCover.ReadsBack], by simp⟩
  | cons g G ih =>
    rw [uValid] at hg
    obtain ⟨hop,h2,hr,ht⟩ := hg
    obtain ⟨h1',hr',h2'⟩ := ih ht
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact hop
      · exact h1' _ h
    · intro j hj i hi
      cases j with
      | zero => exact hr i hi
      | succ j =>
        have h := hr' j (Nat.lt_of_succ_lt_succ hj) i hi
        omega
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact h2
      · exact h2' _ h

lemma uJoinAO {m a b c : ℕ} {G L : List Gate}
    (hg : PEqualNP.TopForm.IsAO2 m ⟨G,a⟩)
    (hl : PEqualNP.TopForm.IsAO2 (m+G.length) ⟨L,b⟩) :
    PEqualNP.TopForm.IsAO2 m ⟨G ++ L,c⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    exact (List.mem_append.mp h).elim (hg.1 g) (hl.1 g)
  · intro j hj i hi
    change j < (G ++ L).length at hj
    rw [List.length_append] at hj
    change i ∈ ((G ++ L).getD j ⟨.or, []⟩).inputs at hi
    by_cases h : j < G.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hg.2.1 j h i hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      have hp := hl.2.1 (j-G.length) (show j-G.length < L.length by omega) i hi
      omega
  · intro g h
    exact (List.mem_append.mp h).elim (hg.2.2 g) (hl.2.2 g)

lemma uChunkAO {n c : ℕ} {G L : List Gate}
    (hg : PEqualNP.TopForm.IsAO2 (n+n) ⟨G,n+n+G.length-1⟩)
    (hl : uValid (n+n+G.length) L) (hL : 0 < L.length) :
    PEqualNP.TopForm.IsAO2 (n+n) ⟨addChunk n G L,c⟩ := by
  unfold addChunk
  split
  · rename_i h
    rw [h, Nat.add_zero] at hl
    exact uValidAO hl
  · apply uJoinAO (a := 0) (b := 0)
    · exact uJoinAO hg (uValidAO (a := 0) hl)
    · apply uValidAO
      simp [uValid, uOr]
      omega

lemma validSing (n k : ℕ) (G : List Gate)
    (hg : PEqualNP.TopForm.IsAO2 (n+n) ⟨G,n+n+G.length-1⟩)
    (hk : 2*k+1 < n) :
    PEqualNP.TopForm.IsAO2 (n+n) ⟨addChunk n G (sing n k (n+n+G.length)),
      n+n+(addChunk n G (sing n k (n+n+G.length))).length-1⟩ := by
  apply uChunkAO hg
  · simp [sing, uValid, uOr, uAnd]
    omega
  · simp [sing]

lemma validPair (n k : ℕ) (G : List Gate)
    (hg : PEqualNP.TopForm.IsAO2 (n+n) ⟨G,n+n+G.length-1⟩)
    (hk : 2*k+3 < n) :
    PEqualNP.TopForm.IsAO2 (n+n) ⟨addChunk n G (pair n k (n+n+G.length)),
      n+n+(addChunk n G (pair n k (n+n+G.length))).length-1⟩ := by
  apply uChunkAO hg
  · simp [pair, uValid, uOr, uAnd]
    omega
  · simp [pair]
private def shSet (n : ℕ) (G : List Gate) : Finset ℕ :=
  (Finset.range G.length).filter fun j =>
    2 ≤ (G.flatMap (fun g => g.inputs) ++ [n+n+G.length-1]).count (n+n+j)

private lemma oldZero (n : ℕ) (G : List Gate)
    (hg : PEqualNP.TopForm.IsAO2 (n+n) ⟨G,n+n+G.length-1⟩)
    (h : G.length ≠ 0) (j : ℕ) (hj : G.length ≤ j) :
    (G.flatMap (fun g => g.inputs) ++ [n+n+G.length-1]).count (n+n+j) = 0 := by
  rw [List.count_eq_zero, List.mem_append, List.mem_flatMap, List.mem_singleton]
  rintro (⟨g, hm, hgmem⟩|he)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hh := hg.2.1 i hi (n+n+j)
    simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem _ _ hi] at hh
    have := hh hgmem
    omega
  · omega

private lemma shSubset (n : ℕ) (G L : List Gate)
    (hg : PEqualNP.TopForm.IsAO2 (n+n) ⟨G,n+n+G.length-1⟩)
    (j : ℕ) (hj : j ∈ shSet n (addChunk n G L))
    (hc : (L.flatMap (fun g => g.inputs) ++ [n+n+G.length+L.length-1]).count (n+n+j) ≤
        if G.length ≤ j ∧ j < G.length + L.length then 1 else 0) :
    j ∈ shSet n G := by
  simp only [shSet, Finset.mem_filter, Finset.mem_range] at hj ⊢
  unfold addChunk at hj
  split at hj
  next h =>
    rw [h] at hc
    simp only [Nat.add_zero] at hc
    split at hc <;> omega
  next h =>
    have hz := oldZero n G hg h j
    simp only [List.length_append, List.length_cons, List.length_nil, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, uOr, List.append_nil, List.count_append,
      List.count_cons, List.count_nil, beq_iff_eq] at hj hc hz ⊢
    by_cases hlt : j < G.length
    · rw [ite_eq_right (by omega : ¬ (G.length ≤ j ∧ j < G.length + L.length))] at hc
      rw [ite_eq_right (by omega : n+n+(G.length+L.length+(0+1))-1 ≠ n+n+j)] at hj
      omega
    · specialize hz (by omega)
      by_cases he : G.length ≤ j ∧ j < G.length + L.length
      · rw [ite_eq_left he] at hc
        rw [ite_eq_right (by omega : n+n+(G.length+L.length+(0+1))-1 ≠ n+n+j)] at hj
        omega
      · rw [ite_eq_right he] at hc
        by_cases hm : n+n+(G.length+L.length+(0+1))-1 = n+n+j
        · rw [ite_eq_left hm] at hj; omega
        · rw [ite_eq_right hm] at hj; omega

set_option maxHeartbeats 2000000 in
lemma shareSing (n k : ℕ) (G : List Gate)
    (hg : PEqualNP.TopForm.IsAO2 (n+n) ⟨G,n+n+G.length-1⟩)
    (hk : 2*k+1 < n) :
    shared n (addChunk n G (sing n k (n+n+G.length))) ≤ shared n G := by
  change (shSet n _).card ≤ (shSet n G).card
  apply Finset.card_le_card
  intro j hj
  apply shSubset n G _ hg j hj
  rw [show (sing n k (n+n+G.length)).length = 4 from rfl]
  split <;> simp only [sing, uOr, uAnd, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.count_cons,
    List.count_nil, beq_iff_eq]
  all_goals repeat' first | omega | split

set_option maxHeartbeats 2000000 in
lemma sharePair (n k : ℕ) (G : List Gate)
    (hg : PEqualNP.TopForm.IsAO2 (n+n) ⟨G,n+n+G.length-1⟩)
    (hk : 2*k+3 < n) :
    shared n (addChunk n G (pair n k (n+n+G.length))) ≤ shared n G + 1 := by
  change (shSet n _).card ≤ (shSet n G).card + 1
  apply le_trans _ (Finset.card_insert_le G.length (shSet n G))
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_insert]
  by_cases h : j = G.length
  · exact Or.inl h
  right
  apply shSubset n G _ hg j hj
  rw [show (pair n k (n+n+G.length)).length = 8 from rfl]
  split <;> simp only [pair, uOr, uAnd, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.count_cons,
    List.count_nil, beq_iff_eq]
  all_goals repeat' first | omega | split

lemma uLength (n : ℕ) (G L : List Gate) :
    (addChunk n G L).length = G.length + L.length + (if G.length = 0 then 0 else 1) := by
  unfold addChunk
  split <;> simp_all [Nat.add_assoc]

lemma uExist (n k t : ℕ) (hk : 2*k ≤ n) (ht : 2*t ≤ k) :
    ∃ G : List Gate, PEqualNP.TopForm.IsAO2 (n+n) ⟨G,n+n+G.length-1⟩ ∧
      works n k G ∧ shared n G ≤ t ∧ G.length + t + (if k=0 then 0 else 1) = 5*k := by
  induction k using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    by_cases he : k=0
    · subst k
      have : t=0 := by omega
      subst t
      refine ⟨[], uValidAO (by trivial), ?_, ?_, ?_⟩
      · simp [works, readOut]
      · simp [shared]
      · simp
    by_cases hz : t=0
    · subst t
      obtain ⟨G,hG,hw,hs,hl⟩ := ih (k-1) (by omega) 0 (by omega) (by omega)
      have hk' : 2*(k-1)+1 < n := by omega
      refine ⟨_, validSing n (k-1) G hG hk', ?_, le_trans (shareSing n (k-1) G hG hk') hs, ?_⟩
      · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using worksSing n (k-1) G hw hk'
      · rw [uLength, show (sing n (k-1) (n+n+G.length)).length = 4 from rfl]
        split_ifs at * <;> omega
    · obtain ⟨G,hG,hw,hs,hl⟩ := ih (k-2) (by omega) (t-1) (by omega) (by omega)
      have hk' : 2*(k-2)+3 < n := by omega
      refine ⟨_, validPair n (k-2) G hG hk', ?_, le_trans (sharePair n (k-2) G hG hk') (by omega), ?_⟩
      · simpa only [Nat.sub_add_cancel (by omega : 2 ≤ k)] using worksPair n (k-2) G hw hk'
      · rw [uLength, show (pair n (k-2) (n+n+G.length)).length = 8 from rfl]
        split_ifs at * <;> omega

lemma upper (p h : ℕ) (hp : 2 ≤ p) :
    ∃ C : Circuit, PEqualNP.TopForm.IsAO2 (2*p+2*p) C ∧ C.output < 2*p+2*p+C.size ∧
    PEqualNP.Represents.Represents (adj p) C ∧ C.size + min h (p/2) + 1 ≤ 5*p ∧
    (let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
     ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (2*p+2*p+j))).card ≤ h) := by
  obtain ⟨G,hG,hw,hs,hl⟩ := uExist (2*p) p (min h (p/2)) (le_refl _) (by omega)
  rw [ite_eq_right (by omega : p ≠ 0)] at hl
  have hn : G.length ≠ 0 := by omega
  refine ⟨⟨G,2*p+2*p+G.length-1⟩, hG, ?_, ?_, hl.le, le_trans hs (min_le_left _ _)⟩
  · simp only [Circuit.size]; omega
  · intro i j
    apply Bool.eq_iff_iff.mpr
    have H := hw i j
    rw [readOut, and_iff_right hn, and_iff_left (by omega : i.val/2 < p)] at H
    rw [adj, decide_eq_true_eq]
    exact H

end PEqualNP.Outside.L_lib_2659_aux

open PEqualNP.Outside.L_lib_2659_aux

theorem PEqualNP.Outside.L_lib_2659 :
∀ p : ℕ, 2 ≤ p →
  let n := 2*p
  let A := fun (i j : Fin n) => decide (i.val / 2 = j.val / 2 ∧
    (i.val % 2 = 0 ∨ j.val % 2 = 0))
  (∀ h s : ℕ,
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.TopForm.IsAO2 (n+n) C ∧ C.output < n+n+C.size ∧
      PEqualNP.Represents.Represents A C ∧ C.size ≤ s ∧
      let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
      ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (n+n+j))).card ≤ h) ↔
    5*p ≤ s + 1 + min h (p/2)) ∧
  ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost A s ↔ 5*p ≤ s + 1 + p/2 := by
  intro p hp
  dsimp only
  have mono {C : PEqualNP.CircuitLowerBounds.Circuit}
      (hc : PEqualNP.TopForm.IsAO2 (2*p+2*p) C) : PEqualNP.MetaComplexity.Monotone2 C := by
    intro g hg
    exact ⟨hc.1 g hg, (hc.2.2 g hg).le⟩
  constructor
  · intro h s
    constructor
    · rintro ⟨C,hc,_,hr,hs,hh⟩
      change budget (2*p+2*p) C.gates C.output ≤ h at hh
      have hlo := lower hp C (mono hc) hr
      omega
    · intro hs
      obtain ⟨C,hc,ho,hr,hz,hh⟩ := upper p h hp
      exact ⟨C,hc,ho,hr,by omega,hh⟩
  · intro s
    constructor
    · rintro ⟨C,hc,hs,hr⟩
      have hlo := lower hp C hc hr
      omega
    · intro hs
      obtain ⟨C,hc,_,hr,hz,_⟩ := upper p (p/2) hp
      exact ⟨C,mono hc,by omega,hr⟩
