import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_762

open PEqualNP.CircuitLowerBounds

abbrev V (n : ℕ) := Finset (Fin n)
abbrev Sig (n : ℕ) := V n → Bool

def idx {n : ℕ} (a b : Fin n) := b.val.choose 2 + a.val

lemma row_lt {a b c : ℕ} (h : a < b) (h' : b < c) :
    b.choose 2 + a < c.choose 2 := by
  calc
    _ < b.choose 2 + b := by omega
    _ = (b+1).choose 2 := by simp [Nat.choose_succ_succ, Nat.add_comm]
    _ ≤ _ := Nat.choose_le_choose 2 h'

lemma idx_inj {n} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : idx a b = idx c d) : a = c ∧ b = d := by
  unfold idx at h
  have hbd : b.val = d.val := by
    rcases lt_trichotomy b.val d.val with hl | he | hg
    · have := row_lt hab hl; omega
    · exact he
    · have := row_lt hcd hg; omega
  exact ⟨Fin.ext (by rw [hbd] at h; omega), Fin.ext hbd⟩

def edge {n} (p : ℕ) (S : V n) : Bool :=
  decide (∃ a ∈ S, ∃ b ∈ S, a < b ∧ idx a b = p)

lemma edge_at {n} (S : V n) {a b : Fin n} (h : a < b) :
    edge (idx a b) S = true ↔ a ∈ S ∧ b ∈ S := by
  simp only [edge, decide_eq_true_eq]
  constructor
  · rintro ⟨c,hc,d,hd,hcd,he⟩
    obtain ⟨rfl,rfl⟩ := idx_inj hcd h he
    exact ⟨hc,hd⟩
  · rintro ⟨ha,hb⟩; exact ⟨a,ha,b,hb,h,rfl⟩

def bits {n} (S : V n) := List.ofFn (fun p : Fin (n.choose 2) => edge p.val S)

lemma read_bits {n} (S : V n) {p : ℕ} (hp : p < n.choose 2) :
    (bits S).getD p false = edge p S := by simp [bits,List.getD_eq_getElem?_getD,hp]

def input {n} (S : V n) := bits S ++ (bits S).map (!·)

lemma clen {n} (S : V n) : (input S).length = 2 * n.choose 2 := by
  simp [input,bits,two_mul]

def Local {n} (f : Sig n) (T : V n) :=
  ∀ S V' : V n, (∀ a ∈ T, a ∈ S ↔ a ∈ V') → f S = f V'

lemma edge_local {n} (p : ℕ) : ∃ T : V n, T.card ≤ 2 ∧ Local (edge p) T := by
  classical
  by_cases h : ∃ a b : Fin n, a < b ∧ idx a b = p
  · obtain ⟨a,b,hab,rfl⟩ := h
    refine ⟨{a,b}, Finset.card_insert_le _ _ |>.trans (by simp), ?_⟩
    intro S V' he
    apply Bool.eq_iff_iff.mpr
    simp only [edge_at _ hab]
    rw [he a (by simp), he b (by simp)]
  · exact ⟨∅,by simp,fun S V' _ => by
      have hh (R : V n) : edge p R = false := by
        simp only [edge,decide_eq_false_iff_not]
        rintro ⟨a,_,b,_,ha,hb⟩; exact h ⟨a,b,ha,hb⟩
      rw [hh,hh]⟩

lemma input_local {n} (p : ℕ) :
    ∃ T : V n, T.card ≤ 2 ∧ Local (fun S => (input S).getD p false) T := by
  by_cases hp : p < n.choose 2
  · obtain ⟨T,hT,h⟩ := edge_local (n := n) p
    exact ⟨T,hT,fun S V' he => by simpa [input,List.getD_append,bits,
      List.getD_eq_getElem?_getD,List.getElem?_append,hp] using h S V' he⟩
  · by_cases hq : p - n.choose 2 < n.choose 2
    · obtain ⟨T,hT,h⟩ := edge_local (n := n) (p - n.choose 2)
      exact ⟨T,hT,fun S V' he => by
        simpa [input,bits,List.getD_eq_getElem?_getD,List.getElem?_append,hp,hq]
          using congrArg (!·) (h S V' he)⟩
    · exact ⟨∅,by simp,fun S V' _ => by
        simp [input,bits,List.getD_eq_getElem?_getD,List.getElem?_append,hp,hq]⟩

def Safe {n} (k : ℕ) (f : Sig n) := ∀ S, S.card < k → f S = false

lemma count_tree {n k b : ℕ} (F : Finset (V n)) (hist : ∀ S ∈ F, S.card = k)
    (split : ∀ V' : V n, V'.card < k → ∃ T : V n, T.card ≤ b ∧
      ∀ S ∈ F, V' ⊆ S → ∃ a ∈ T, a ∈ S ∧ a ∉ V') : F.card ≤ b^k := by
  classical
  let ext (R : V n) := F.filter (R ⊆ ·)
  have aux (d : ℕ) (R : V n) (hd : R.card + d = k) : (ext R).card ≤ b^d := by
    induction d generalizing R with
    | zero =>
      rw [pow_zero,Finset.card_le_one]
      intro A hA B hB
      obtain ⟨ha,hra⟩ := Finset.mem_filter.mp hA
      obtain ⟨hb,hrb⟩ := Finset.mem_filter.mp hB
      have eA := Finset.eq_of_subset_of_card_le hra (by rw [hist A ha]; omega)
      have eB := Finset.eq_of_subset_of_card_le hrb (by rw [hist B hb]; omega)
      exact eA.symm.trans eB
    | succ d ih =>
      obtain ⟨T,ht,hs⟩ := split R (by omega)
      let U := T.filter (· ∉ R)
      have cov : ext R ⊆ U.biUnion (fun a => ext (insert a R)) := by
        intro S hS
        obtain ⟨hf,hr⟩ := Finset.mem_filter.mp hS
        obtain ⟨a,ha,has,har⟩ := hs S hf hr
        exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,har⟩,
          Finset.mem_filter.mpr ⟨hf,Finset.insert_subset has hr⟩⟩
      calc
        _ ≤ _ := Finset.card_le_card cov
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ U, b^d := Finset.sum_le_sum fun a ha =>
          ih _ (by rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp ha).2]; omega)
        _ ≤ b^(d+1) := by
          simp only [Finset.sum_const,smul_eq_mul,pow_succ']
          exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans ht)
  simpa [ext] using aux k ∅ (by simp)

def family {n} (k : ℕ) (f : Sig n) := (Finset.univ.powersetCard k).filter (f ·)

def applyG {n} (g : Gate) (f : ℕ → Sig n) : Sig n :=
  fun S => g.op.eval (g.inputs.map fun i => f i S)

def height (g : Gate) (d : ℕ → ℕ) := (g.inputs.map d).foldr max 0 + 1

lemma child_lt (g : Gate) (d : ℕ → ℕ) {i} (hi : i ∈ g.inputs) : d i < height g d := by
  have aux (l : List ℕ) {v} (h : v ∈ l) : v ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at h
    | cons a l ih =>
      rcases List.mem_cons.mp h with rfl|ht
      · exact le_max_left ..
      · exact (ih ht).trans (le_max_right ..)
  exact Nat.lt_succ_of_le (aux _ (List.mem_map.mpr ⟨_,hi,rfl⟩))

def HasLocal {n} (f : Sig n) (b : ℕ) := ∃ T : V n, T.card ≤ b ∧ Local f T

lemma local_gate {n} (g : Gate) (f : ℕ → Sig n) (w : ℕ) (hw : g.inputs.length ≤ w)
    (hs : ∀ i ∈ g.inputs, HasLocal (f i) 2) : HasLocal (applyG g f) (2*w) := by
  classical
  let U := g.inputs.toFinset
  have h (i : ℕ) : ∃ T : V n, T.card ≤ 2 ∧ (i ∈ U → Local (f i) T) := by
    by_cases hi : i ∈ g.inputs
    · obtain ⟨T,ht,hl⟩ := hs i hi; exact ⟨T,ht,fun _ => hl⟩
    · exact ⟨∅,by simp,by simp [U,hi]⟩
  choose t ht hl using h
  refine ⟨U.biUnion t,?_,?_⟩
  · calc
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ U, 2 := Finset.sum_le_sum fun i _ => ht i
      _ ≤ 2*w := by
        simp only [Finset.sum_const,smul_eq_mul,Nat.mul_comm _ 2]
        exact Nat.mul_le_mul_left _ (g.inputs.toFinset_card_le.trans hw)
  · intro S R he
    apply congrArg g.op.eval
    apply List.map_congr_left
    intro i hi
    have hi' : i ∈ U := List.mem_toFinset.mpr hi
    exact hl i hi' S R fun a ha => he a (Finset.mem_biUnion.mpr ⟨i,hi',ha⟩)

lemma and_bound {n k w} (g : Gate) (f : ℕ → Sig n) (hop : g.op = .and)
    (hs : Safe k (applyG g f)) (hl : ∀ i ∈ g.inputs, HasLocal (f i) (2*w)) :
    (family k (applyG g f)).card ≤ (2*w)^k := by
  classical
  have ev (S : V n) : applyG g f S = true ↔ ∀ i ∈ g.inputs, f i S = true := by
    simp [applyG,hop,GateOp.eval]
  apply count_tree _ (fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2)
  intro R hR
  have bad : ¬ ∀ i ∈ g.inputs, f i R = true := fun h => by
    have := ev R |>.mpr h; rw [hs R hR] at this; contradiction
  push Not at bad
  obtain ⟨i,hi,hn⟩ := bad
  obtain ⟨T,ht,hlocal⟩ := hl i hi
  refine ⟨T,ht,?_⟩
  intro S hS hrs
  by_contra! h
  have e := hlocal S R fun a ha => ⟨h a ha,fun hr => hrs hr⟩
  have yes := (ev S).mp (Finset.mem_filter.mp hS).2 i hi
  simp_all

def Covered {n} (k : ℕ) (U : Finset (V n)) (f : Sig n) :=
  Safe k f → ∀ S, S.card = k → f S = true → S ∈ U

structure Info {n} (k w out : ℕ) (U : Finset (V n)) (i d : ℕ) (f : Sig n) : Prop where
  raw : d = 0 → HasLocal f 2
  low : d ≤ 1 → HasLocal f (2*w)
  cov : (d ≤ 2 ∨ (i = out ∧ d ≤ 3)) → Covered k U f

lemma info_mono {n k w out U U' i d} {f : Sig n} (h : Info k w out U i d f)
    (hu : U ⊆ U') : Info k w out U' i d f :=
  ⟨h.raw,h.low,fun hd hs S hS hf => hu (h.cov hd hs S hS hf)⟩

lemma info_input {n k w out} (hw : 1 ≤ w) (hk : 3 ≤ k) (i d : ℕ) (f : Sig n)
    (h : HasLocal f 2) : Info k w out ∅ i d f := by
  obtain ⟨T,ht,hl⟩ := h
  refine ⟨fun _ => ⟨T,ht,hl⟩,fun _ => ⟨T,by omega,hl⟩,?_⟩
  intro _ hs S _ hf
  have he := hl S (S ∩ T) (by simp +contextual)
  have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
  rw [hs (S ∩ T) (by omega),hf] at he
  contradiction

lemma info_gate {n k w out m U} (g : Gate) (f : ℕ → Sig n) (d : ℕ → ℕ)
    (old : ∀ i, Info k w out U i (d i) (f i))
    (ops : g.op = .and ∨ g.op = .or) (top : m = out → g.op = .or)
    (width : height g d = 1 → g.inputs.length ≤ w) :
    ∃ W : Finset (V n), W.card ≤ (2*w)^k ∧
      Info k w out (U ∪ W) m (height g d) (applyG g f) := by
  classical
  let new := applyG g f
  let W := if height g d ≤ 2 ∧ g.op = .and ∧ Safe k new then family k new else ∅
  have hlow (hd : height g d ≤ 1) : HasLocal new (2*w) := by
    have hp : 0 < height g d := Nat.zero_lt_succ _
    exact local_gate g f w (width (by omega)) fun i hi =>
      (old i).raw (by have := child_lt g d hi; omega)
  refine ⟨W,?_,fun hz => by simp [height] at hz,hlow,?_⟩
  · dsimp only [W]
    split_ifs with h
    · exact and_bound g f h.2.1 h.2.2 fun i hi => (old i).low (by
        have := child_lt g d hi; omega)
    · simp
  · intro hd hs S hc hv
    rcases ops with ha|ho
    · have hdep : height g d ≤ 2 := hd.elim id fun h => by
        have := top h.1; simp_all
      apply Finset.mem_union_right
      simp only [W,ite_eq_left (show height g d ≤ 2 ∧ g.op = .and ∧ Safe k new from ⟨hdep,ha,hs⟩)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,hv⟩
    · have ev (R : V n) : new R = true ↔ ∃ i ∈ g.inputs, f i R = true := by
        simp [new,applyG,ho,GateOp.eval]
      obtain ⟨i,hi,hit⟩ := (ev S).mp hv
      have dep := child_lt g d hi
      apply Finset.mem_union_left
      apply (old i).cov (Or.inl (by rcases hd with h|⟨_,h⟩ <;> omega)) _ S hc hit
      intro R hr
      cases he : f i R with
      | false => rfl
      | true =>
        have hy := (ev R).mpr ⟨i,hi,he⟩
        have hn := hs R hr
        exact Bool.noConfusion (hy.symm.trans hn)

def dep (N : ℕ) (gs : List Gate) (i : ℕ) :=
  ((Circuit.mk gs 0).depths N).getD i 0

def sig {n} (gs : List Gate) (i : ℕ) : Sig n :=
  fun S => ((Circuit.mk gs 0).wires (input S)).getD i false

lemma append_read {α} (l : List α) (x z : α) (i : ℕ) :
    (l ++ [x]).getD i z = if i = l.length then x else l.getD i z := by
  by_cases h : i < l.length
  · rw [List.getD_append _ _ _ _ h,ite_eq_right (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have hz : l.getD i z = z := List.getD_eq_default l z (by omega)
    rw [hz]
    by_cases he : i = l.length
    · simp [he]
    · rw [ite_eq_right he]
      exact List.getD_eq_default [x] z (by simp; omega)

lemma dlen (N : ℕ) (gs : List Gate) :
    ((Circuit.mk gs 0).depths N).length = N + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih => simp [Circuit.depths,List.foldl_append] at *; omega

lemma slen {n} (S : V n) (gs : List Gate) :
    ((Circuit.mk gs 0).wires (input S)).length = 2*n.choose 2 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires,clen]
  | append_singleton gs g ih => simp [Circuit.wires,List.foldl_append] at *; omega

lemma dep_step (N : ℕ) (gs : List Gate) (g : Gate) (i : ℕ) :
    dep N (gs ++ [g]) i = if i = N+gs.length then height g (dep N gs) else dep N gs i := by
  unfold dep Circuit.depths
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,append_read]
  have hl := dlen N gs
  unfold Circuit.depths at hl
  rw [hl]
  rfl

lemma sig_step {n} (gs : List Gate) (g : Gate) (i : ℕ) :
    sig (n := n) (gs ++ [g]) i =
      if i = 2*n.choose 2 + gs.length then applyG g (sig gs) else sig gs i := by
  funext S
  unfold sig Circuit.wires
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,append_read]
  have hl := slen S gs
  unfold Circuit.wires at hl
  rw [hl]
  split <;> rfl

lemma dep_keep (N : ℕ) (gs tail : List Gate) (i : ℕ) (hi : i < N+gs.length) :
    dep N (gs ++ tail) i = dep N gs i := by
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton ts g ih =>
    rw [← List.append_assoc,dep_step,ite_eq_right (by simp; omega),ih]

lemma circuit_cover {n k w} (C : Circuit) (hw : 1 ≤ w) (hk : 3 ≤ k)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (top : ∃ g : Gate, C.gates[C.output - 2*n.choose 2]? = some g ∧ g.op = .or)
    (width : ∀ j g, C.gates[j]? = some g → dep (2*n.choose 2) C.gates (2*n.choose 2+j) = 1 →
      g.inputs.length ≤ w) :
    ∃ U : Finset (V n), U.card ≤ C.size*(2*w)^k ∧
      ∀ i, Info k w C.output U i (dep (2*n.choose 2) C.gates i) (sig C.gates i) := by
  let N := 2*n.choose 2
  have aux (gs tail : List Gate) (he : C.gates = gs ++ tail) :
      ∃ U : Finset (V n), U.card ≤ gs.length*(2*w)^k ∧
        ∀ i, Info k w C.output U i (dep N gs i) (sig gs i) := by
    induction gs using List.reverseRecOn generalizing tail with
    | nil =>
      exact ⟨∅,by simp,fun i => info_input hw hk i _ _ (input_local i)⟩
    | append_singleton gs g ih =>
      have he' : C.gates = gs ++ g :: tail := by simpa using he
      obtain ⟨U,hu,old⟩ := ih (g :: tail) he'
      have hj : C.gates[gs.length]? = some g := by simp [he']
      have hg := ops g (List.mem_of_getElem? hj)
      have ht (eq : N+gs.length = C.output) : g.op = .or := by
        obtain ⟨g',hj',hop⟩ := top
        have e : C.output - 2*n.choose 2 = gs.length := by dsimp [N] at eq; omega
        rw [e,hj] at hj'
        cases hj'; exact hop
      have hd : dep N C.gates (N+gs.length) = height g (dep N gs) := by
        rw [he,dep_keep _ _ _ _ (by simp),dep_step,ite_eq_left rfl]
      obtain ⟨W,hw',new⟩ := info_gate g (sig gs) (dep N gs) old hg ht
        (fun h => width _ g hj (hd.trans h))
      refine ⟨U ∪ W,?_,?_⟩
      · have hcard := Finset.card_union_le U W
        simp only [List.length_append,List.length_singleton,Nat.add_mul,one_mul]; omega
      · intro i
        rw [dep_step,sig_step]
        change Info _ _ _ _ i (if i = N+gs.length then _ else _) (if i = N+gs.length then _ else _)
        split_ifs with e
        · subst i; exact new
        · exact info_mono (old i) Finset.subset_union_left
  exact aux C.gates [] (by simp)

lemma bit_pair {n} (R : V n) {a b : Fin n} (hab : a < b) :
    (bits R).getD (b.val * (b.val-1)/2 + a.val) false = true ↔ a ∈ R ∧ b ∈ R := by
  rw [← Nat.choose_two_right]
  exact (read_bits R (row_lt hab b.isLt)).symm ▸ edge_at R hab

end PEqualNP.Outside.L_clb_762

theorem PEqualNP.Outside.L_clb_762 : (∀ (n k w : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ w → 3 ≤ k → k ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (C.depths (2 * n.choose 2)).getD (2 * n.choose 2 + j) 0 = 1 → g.inputs.length ≤ w) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  n.choose k ≤ C.size * (2 * w) ^ k) := by
  classical
  intro n k w C hw hk _ ops hdepth htop hwidth hspec
  obtain ⟨U,hu,info⟩ := L_clb_762.circuit_cover (n := n) C hw hk ops htop.2 hwidth
  let f := L_clb_762.sig (n := n) C.gates C.output
  have ev (R : L_clb_762.V n) : f R = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ S ⊆ R := by
    change C.eval (L_clb_762.input R) = true ↔ _
    rw [L_clb_762.input,hspec _ (by simp [L_clb_762.bits])]
    constructor
    · rintro ⟨S,hS,he⟩
      refine ⟨S,hS,?_⟩
      intro a ha
      obtain ⟨b,hb,hba⟩ := S.exists_mem_ne (by omega) a
      rcases lt_or_gt_of_ne hba with hl|hl
      · exact ((L_clb_762.bit_pair R hl).mp (he b hb a ha hl)).2
      · exact ((L_clb_762.bit_pair R hl).mp (he a ha b hb hl)).1
    · rintro ⟨S,hS,hsub⟩
      exact ⟨S,hS,fun a ha b hb hl => (L_clb_762.bit_pair R hl).mpr ⟨hsub ha,hsub hb⟩⟩
  have safe : L_clb_762.Safe k f := by
    intro R hr
    cases hf : f R with
    | false => rfl
    | true =>
      obtain ⟨S,hS,hsub⟩ := (ev R).mp hf
      have := Finset.card_le_card hsub; omega
  have sub : (Finset.univ : Finset (Fin n)).powersetCard k ⊆ U := by
    intro S h
    have hs := (Finset.mem_powersetCard.mp h).2
    exact (info C.output).cov (Or.inr ⟨rfl,hdepth⟩) safe S hs ((ev S).mpr ⟨S,hs,by rfl⟩)
  simpa using (Finset.card_le_card sub).trans hu
