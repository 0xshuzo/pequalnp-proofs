import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_733_aux

open PEqualNP.CircuitLowerBounds

def edgeWire (n : ℕ) (u v : Fin n) : ℕ := u.val * n + v.val

theorem edgeWire_lt {n : ℕ} (u v : Fin n) : edgeWire n u v < n * n := by
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  have : u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left hv _
  have : u.val * n + n = (u.val + 1) * n := by ring
  have : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
  dsimp [edgeWire]; omega

theorem edgeWire_inj {n : ℕ} (u1 v1 u2 v2 : Fin n)
    (h : edgeWire n u1 v1 = edgeWire n u2 v2) : u1 = u2 ∧ v1 = v2 := by
  dsimp [edgeWire] at h
  have hu1 := u1.isLt; have hv1 := v1.isLt; have hu2 := u2.isLt; have hv2 := v2.isLt
  have h1 : u1.val = u2.val := by
    by_contra hne
    wlog hlt : u1.val < u2.val generalizing u1 v1 u2 v2
    · exact this u2 v2 u1 v1 h.symm hu2 hv2 hu1 hv1 (Ne.symm hne)
        (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
    have : (u1.val + 1) * n ≤ u2.val * n := Nat.mul_le_mul_right n hlt
    nlinarith
  have hv : v1.val = v2.val := by rw [h1] at h; omega
  exact ⟨Fin.ext h1, Fin.ext hv⟩

def cliqueEdges (n : ℕ) (S : Finset (Fin n)) : Finset ℕ :=
  (S.offDiag.filter fun p => p.1 < p.2).image fun p => edgeWire n p.1 p.2

theorem mem_cliqueEdges {n : ℕ} {S : Finset (Fin n)} {w : ℕ} :
    w ∈ cliqueEdges n S ↔ ∃ u ∈ S, ∃ v ∈ S, u < v ∧ edgeWire n u v = w := by
  simp only [cliqueEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv, _⟩, huv⟩, rfl⟩
    exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨(u, v), ⟨⟨hu, hv, ne_of_lt huv⟩, huv⟩, rfl⟩

theorem cliqueEdges_subset_range {n : ℕ} (S : Finset (Fin n)) :
    cliqueEdges n S ⊆ Finset.range (n * n) := by
  intro w hw
  rcases mem_cliqueEdges.mp hw with ⟨u, _, v, _, _, rfl⟩
  exact Finset.mem_range.mpr (edgeWire_lt u v)

theorem cliqueEdges_card_ge {n k : ℕ} {S : Finset (Fin n)} (hk : 3 ≤ k) (hS : S.card = k) :
    3 ≤ (cliqueEdges n S).card := by
  have hk_le : 3 ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hk_le
  obtain ⟨a, T1, haT1, hT, hT1card⟩ := Finset.card_eq_succ.mp hTcard
  have hT1c : T1.card = 2 := by omega
  obtain ⟨b, T2, hbT2, hT1, hT2card⟩ := Finset.card_eq_succ.mp hT1c
  have hT2c : T2.card = 1 := by omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hT2c
  have haS : a ∈ S := hTS (by rw [← hT]; simp)
  have hbS : b ∈ S := hTS (by rw [← hT, ← hT1]; simp)
  have hcS : c ∈ S := hTS (by rw [← hT, ← hT1, hc]; simp)
  have hab : a ≠ b := fun heq => haT1 (by rw [heq, ← hT1]; simp)
  have hac : a ≠ c := fun heq => haT1 (by rw [heq, ← hT1, hc]; simp)
  have hbc : b ≠ c := fun heq => hbT2 (by rw [heq, hc]; simp)
  let mkE : Fin n → Fin n → ℕ := fun x y => if x < y then edgeWire n x y else edgeWire n y x
  have hmem : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → mkE x y ∈ cliqueEdges n S := by
    intro x hx y hy hxy
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · simp only [mkE, if_pos hlt]; exact mem_cliqueEdges.mpr ⟨x, hx, y, hy, hlt, rfl⟩
    · simp only [mkE, if_neg (not_lt_of_gt hlt)]; exact mem_cliqueEdges.mpr ⟨y, hy, x, hx, hlt, rfl⟩
  have e1 := hmem a haS b hbS hab
  have e2 := hmem a haS c hcS hac
  have e3 := hmem b hbS c hcS hbc
  have h12 : mkE a b ≠ mkE a c := by
    intro h; dsimp [mkE] at h
    split_ifs at h <;> rcases edgeWire_inj _ _ _ _ h with ⟨h1, h2⟩ <;>
      first | exact hab h1 | exact hab h1.symm | exact hac h1 | exact hac h1.symm |
              exact hbc h2 | exact hbc h2.symm | exact hab h2 | exact hab h2.symm |
              exact hac h2 | exact hac h2.symm | exact hbc h1 | exact hbc h1.symm
  have h13 : mkE a b ≠ mkE b c := by
    intro h; dsimp [mkE] at h
    split_ifs at h <;> rcases edgeWire_inj _ _ _ _ h with ⟨h1, h2⟩ <;>
      first | exact hab h1 | exact hab h1.symm | exact hac h1 | exact hac h1.symm |
              exact hbc h2 | exact hbc h2.symm | exact hab h2 | exact hab h2.symm |
              exact hac h2 | exact hac h2.symm | exact hbc h1 | exact hbc h1.symm
  have h23 : mkE a c ≠ mkE b c := by
    intro h; dsimp [mkE] at h
    split_ifs at h <;> rcases edgeWire_inj _ _ _ _ h with ⟨h1, h2⟩ <;>
      first | exact hab h1 | exact hab h1.symm | exact hac h1 | exact hac h1.symm |
              exact hbc h2 | exact hbc h2.symm | exact hab h2 | exact hab h2.symm |
              exact hac h2 | exact hac h2.symm | exact hbc h1 | exact hbc h1.symm
  have hsub : {mkE a b, mkE a c, mkE b c} ⊆ cliqueEdges n S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({mkE a b, mkE a c, mkE b c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  calc 3 = ({mkE a b, mkE a c, mkE b c} : Finset ℕ).card := hcard3.symm
    _ ≤ (cliqueEdges n S).card := Finset.card_le_card hsub

theorem cliqueEdges_inj {n k : ℕ} (hk : 2 ≤ k) {S1 S2 : Finset (Fin n)}
    (h1 : S1.card = k) (h2 : S2.card = k) (heq : cliqueEdges n S1 = cliqueEdges n S2) : S1 = S2 := by
  suffices hsub : S1 ⊆ S2 from Finset.eq_of_subset_of_card_le hsub (by omega)
  intro u hu
  have hne : (S1.erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega
  obtain ⟨v, hv⟩ := hne
  have hvS1 : v ∈ S1 := Finset.mem_of_mem_erase hv
  have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · have hm : edgeWire n u v ∈ cliqueEdges n S2 := by
      rw [← heq]; exact mem_cliqueEdges.mpr ⟨u, hu, v, hvS1, hlt, rfl⟩
    rcases mem_cliqueEdges.mp hm with ⟨u', hu', v', _, _, hew⟩
    rcases edgeWire_inj _ _ _ _ hew with ⟨rfl, _⟩
    exact hu'
  · have hm : edgeWire n v u ∈ cliqueEdges n S2 := by
      rw [← heq]; exact mem_cliqueEdges.mpr ⟨v, hvS1, u, hu, hlt, rfl⟩
    rcases mem_cliqueEdges.mp hm with ⟨u', _, v', hv', _, hew⟩
    rcases edgeWire_inj _ _ _ _ hew with ⟨_, rfl⟩
    exact hv'

def graphVec (n : ℕ) (T : Finset ℕ) : List Bool :=
  List.ofFn fun i : Fin (n * n) => decide (i.val ∈ T)

theorem graphVec_length (n : ℕ) (T : Finset ℕ) : (graphVec n T).length = n * n := by
  simp [graphVec]

theorem graphVec_getD (n : ℕ) (T : Finset ℕ) (i : ℕ) :
    (graphVec n T).getD i false = decide (i ∈ T ∧ i < n * n) := by
  by_cases hi : i < n * n
  · simp [graphVec, List.getD_eq_getElem?_getD, hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [graphVec]; omega)]
    simp [hi]

theorem graphVec_clique_iff {n k : ℕ} (hk : 2 ≤ k) {S : Finset (Fin n)} {T : Finset ℕ} (hS : S.card = k)
    (hT : T ⊆ cliqueEdges n S) :
    (∃ K : Finset (Fin n), K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u < v →
      (graphVec n T).getD (u.val * n + v.val) false = true) ↔
    T = cliqueEdges n S := by
  constructor
  · rintro ⟨K, hKcard, hKedge⟩
    have hKsub : K ⊆ S := by
      intro u hu
      have hne : (K.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega
      obtain ⟨v, hv⟩ := hne
      have hvK : v ∈ K := Finset.mem_of_mem_erase hv
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · have hg := hKedge u hu v hvK hlt
        rw [graphVec_getD, decide_eq_true_eq] at hg
        rcases mem_cliqueEdges.mp (hT hg.1) with ⟨u', hu', _, _, _, hew⟩
        rcases edgeWire_inj _ _ _ _ hew with ⟨rfl, _⟩; exact hu'
      · have hg := hKedge v hvK u hu hlt
        rw [graphVec_getD, decide_eq_true_eq] at hg
        rcases mem_cliqueEdges.mp (hT hg.1) with ⟨_, _, v', hv', _, hew⟩
        rcases edgeWire_inj _ _ _ _ hew with ⟨_, rfl⟩; exact hv'
    have hKS : K = S := Finset.eq_of_subset_of_card_le hKsub (by omega)
    subst hKS
    apply Finset.Subset.antisymm hT
    intro w hw
    rcases mem_cliqueEdges.mp hw with ⟨u, hu, v, hv, huv, rfl⟩
    have hg := hKedge u hu v hv huv
    rw [graphVec_getD, decide_eq_true_eq] at hg
    exact hg.1
  · rintro rfl
    refine ⟨S, hS, fun u hu v hv huv => ?_⟩
    rw [graphVec_getD, decide_eq_true_eq]
    exact ⟨mem_cliqueEdges.mpr ⟨u, hu, v, hv, huv, rfl⟩, edgeWire_lt u v⟩

theorem zmod2_pow_ite (m : ℕ) : (2 : ZMod 2) ^ m = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]

theorem sum_powerset_subset_zmod2 (E B : Finset ℕ) :
    (∑ T ∈ E.powerset, if B ⊆ T then (1 : ZMod 2) else 0) = if B = E then 1 else 0 := by
  by_cases hBE : B ⊆ E
  · have hfilter : (E.powerset.filter (fun T => B ⊆ T)).card = 2 ^ (E \ B).card := by
      have hbi : E.powerset.filter (fun T => B ⊆ T) = (E \ B).powerset.image (fun R => B ∪ R) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨hTE, hBT⟩
          refine ⟨T \ B, Finset.sdiff_subset_sdiff hTE le_rfl, ?_⟩
          exact Finset.union_sdiff_of_subset hBT
        · rintro ⟨R, hR, rfl⟩
          refine ⟨Finset.union_subset hBE (hR.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      rw [hbi, Finset.card_image_of_injOn, Finset.card_powerset]
      intro R1 hR1 R2 hR2 heq
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff] at hR1 hR2
      have hd1 : Disjoint B R1 := Finset.disjoint_left.mpr fun x hxB hxR => (Finset.mem_sdiff.mp (hR1 hxR)).2 hxB
      have hd2 : Disjoint B R2 := Finset.disjoint_left.mpr fun x hxB hxR => (Finset.mem_sdiff.mp (hR2 hxR)).2 hxB
      have := congrArg (fun X => X \ B) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
    rw [Finset.sum_boole, hfilter, Nat.cast_pow, Nat.cast_ofNat, zmod2_pow_ite]
    by_cases heq : B = E
    · subst heq; simp
    · have hne0 : (E \ B).card ≠ 0 := by
        intro hc
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hc
        exact heq (Finset.Subset.antisymm hBE hc)
      simp [hne0, heq]
  · have hnone : ∀ T ∈ E.powerset, ¬ B ⊆ T := fun T hT hBT => hBE (hBT.trans (Finset.mem_powerset.mp hT))
    have heq0 : ∑ T ∈ E.powerset, (if B ⊆ T then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun T hT => if_neg (hnone T hT)
    have hne : B ≠ E := fun h => hBE (by rw [h])
    simp [heq0, hne]

theorem foldl_append_getD (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD i false =
      w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlt : i < (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length := by simp; omega
    rw [List.foldl_cons, ih _ hlt]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

theorem mod2_eval_zmod2 (l : List Bool) :
    (if GateOp.eval (GateOp.mod 2) l then (1 : ZMod 2) else 0) =
      1 + (l.map fun b => if b then (1 : ZMod 2) else 0).sum := by
  rw [GateOp.eval]
  have hc : (l.map fun b : Bool => if b then (1 : ZMod 2) else 0).sum = (l.count true : ZMod 2) := by
    induction l with
    | nil => simp
    | cons b bs ih =>
      cases b <;> simp [ih, add_comm]
  rw [hc]
  by_cases hdiv : l.count true % 2 = 0
  · have hz : (l.count true : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff (l.count true) 2).mpr (Nat.dvd_of_mod_eq_zero hdiv)
    simp [hdiv, hz]
  · have hmod1 : l.count true % 2 = 1 := by omega
    have h1 : (l.count true : ZMod 2) = 1 := by
      rw [← Nat.div_add_mod (l.count true) 2, hmod1]
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    have : (1 + 1 : ZMod 2) = 0 := by decide
    simp [hdiv, h1, this]

theorem main_proof :
  ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
    3 ≤ k → k ≤ n →
    (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
      (n * n + j = C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.mod 2) ∧
      (n * n + j ≠ C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∀ i ∈ g.inputs, i < n * n)) →
    C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n) →
    n.choose k ≤ C.size := by
  intro n k C hk hkn hstruct hdec

  have hOutGe : n * n ≤ C.output := by
    by_contra hlt
    have hlt' : C.output < n * n := Nat.lt_of_not_le hlt
    let x1 := graphVec n {C.output}
    have hx1_true : C.eval x1 = true := by
      rw [Circuit.eval, Circuit.wires, foldl_append_getD _ _ _ (by rw [graphVec_length]; exact hlt')]
      rw [graphVec_getD, decide_eq_true_eq]
      exact ⟨Finset.mem_singleton_self _, hlt'⟩
    have hclique := (hdec x1 (graphVec_length n _)).mp hx1_true
    rcases hclique with ⟨K, hKcard, hKedge⟩
    have hKge3 : 3 ≤ K.card := by omega
    have hKE : 3 ≤ (cliqueEdges n K).card := cliqueEdges_card_ge hk hKcard
    have hsub : cliqueEdges n K ⊆ {C.output} := by
      intro w hw
      rcases mem_cliqueEdges.mp hw with ⟨u, hu, v, hv, huv, rfl⟩
      have := hKedge u hu v hv huv
      rw [graphVec_getD, decide_eq_true_eq] at this
      exact this.1
    have := Finset.card_le_card hsub
    simp at this; omega
  have hOutLt : C.output < n * n + C.gates.length := by
    by_contra hge
    have hge' : n * n + C.gates.length ≤ C.output := Nat.le_of_not_lt hge
    let xAll := graphVec n (Finset.range (n * n))
    have hxAll_false : C.eval xAll = false := by
      rw [Circuit.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · rw [Circuit.wires, foldl_length, graphVec_length]; exact hge'
    obtain ⟨K, _, hKcard⟩ := Finset.exists_subset_card_eq (by simpa using hkn : k ≤ (Finset.univ : Finset (Fin n)).card)
    have hcl : ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → xAll.getD (u.val * n + v.val) false = true :=
      ⟨K, hKcard, fun u _ v _ _ => by rw [graphVec_getD, decide_eq_true_eq]; exact ⟨Finset.mem_range.mpr (edgeWire_lt u v), edgeWire_lt u v⟩⟩
    have := (hdec xAll (graphVec_length n _)).mpr hcl
    rw [this] at hxAll_false; cases hxAll_false
  let jOut := C.output - n * n
  have hjOut_lt : jOut < C.gates.length := by omega
  let gOut : Gate := C.gates[jOut]
  have hgOut : C.gates[jOut]? = some gOut := List.getElem?_eq_getElem hjOut_lt
  have hgOut_op : gOut.op = GateOp.mod 2 := (hstruct jOut gOut hgOut).1 (by omega)

  have hfold_base : ∀ (gs : List Gate) (base : List Bool) (i : ℕ), i < base.length →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) base).getD i false =
        base.getD i false :=
    fun gs base i hi => foldl_append_getD gs base i hi
  have hsplit_gate : ∀ (gs : List Gate) (base : List Bool), base.length = n * n →
      ∀ (k : ℕ) (gk : Gate), gs[k]? = some gk → gk.op = GateOp.and → (∀ i ∈ gk.inputs, i < n * n) →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) base).getD (n * n + k) false =
        decide (∀ i ∈ gk.inputs, base.getD i false = true) := by
    intro gs base hblen k gk hgk hgop hgin
    have hklt : k < gs.length := (List.getElem?_eq_some_iff.mp hgk).1
    have hgk_eq : gs[k] = gk := (List.getElem?_eq_some_iff.mp hgk).2
    let xs := gs.take k
    let ys := gs.drop (k + 1)
    have hgs : gs = xs ++ gk :: ys := by
      have h1 : xs ++ [gs[k]] = gs.take (k + 1) := List.take_append_getElem hklt
      rw [hgk_eq] at h1
      have h2 := List.take_append_drop (k + 1) gs
      rw [← h1, List.append_assoc, List.singleton_append] at h2
      exact h2.symm
    let wXs := xs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) base
    have hwXs_len : wXs.length = n * n + k := by
      rw [foldl_length, hblen]; simp [xs, Nat.min_eq_left (Nat.le_of_lt hklt)]
    have hwXs_low : ∀ i < n * n, wXs.getD i false = base.getD i false :=
      fun i hi => hfold_base xs base i (by rw [hblen]; exact hi)
    have hmap : gk.inputs.map (fun i => wXs.getD i false) = gk.inputs.map (fun i => base.getD i false) :=
      List.map_congr_left fun i hi => hwXs_low i (hgin i hi)
    have hnext : (wXs ++ [gk.op.eval (gk.inputs.map fun i => wXs.getD i false)]).getD (n * n + k) false =
        decide (∀ i ∈ gk.inputs, base.getD i false = true) := by
      rw [← hwXs_len, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, hgop, GateOp.eval, hmap]
      by_cases h : ∀ i ∈ gk.inputs, base.getD i false = true
      · have h1 : (List.map (fun i => base.getD i false) gk.inputs).all id = true := by
          simpa [List.all_eq_true] using h
        rw [h1, decide_eq_true h]
      · have h1 : (List.map (fun i => base.getD i false) gk.inputs).all id = false := by
          rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
          simpa using h
        rw [h1, decide_eq_false h]
    rw [hgs, List.foldl_append, List.foldl_cons]
    rw [foldl_append_getD ys _ (n * n + k) (by rw [List.length_append, List.length_singleton, hwXs_len]; omega)]
    exact hnext

  let xsOut := C.gates.take jOut
  let ysOut := C.gates.drop (jOut + 1)
  have hxsOut_len : xsOut.length = jOut := by simp [xsOut, Nat.min_eq_left (Nat.le_of_lt hjOut_lt)]
  have hC_split : C.gates = xsOut ++ gOut :: ysOut := by
    have hg_eq : C.gates[jOut] = gOut := (List.getElem?_eq_some_iff.mp hgOut).2
    have h1 : xsOut ++ [C.gates[jOut]] = C.gates.take (jOut + 1) := List.take_append_getElem hjOut_lt
    rw [hg_eq] at h1
    have h2 := List.take_append_drop (jOut + 1) C.gates
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    exact h2.symm
  let gWireSet : ℕ → Option (Finset ℕ) := fun w =>
    if w < n * n then some {w}
    else if w < n * n + jOut then
      match C.gates[w - n * n]? with
      | some g => some g.inputs.toFinset
      | none => none
    else none
  have hEval_mod2 : ∀ (T : Finset ℕ),
      C.eval (graphVec n T) =
        GateOp.eval (GateOp.mod 2) (gOut.inputs.map fun w =>
          match gWireSet w with
          | some B => decide (B ⊆ T)
          | none => false) := by
    intro T
    let wXs := xsOut.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (graphVec n T)
    have hwXs_len : wXs.length = n * n + jOut := by
      rw [foldl_length, graphVec_length, hxsOut_len]
    have hCe : C.eval (graphVec n T) = gOut.op.eval (gOut.inputs.map fun i => wXs.getD i false) := by
      rw [Circuit.eval, Circuit.wires, hC_split, List.foldl_append, List.foldl_cons]
      have hlen : C.output < (wXs ++ [gOut.op.eval (gOut.inputs.map fun i => wXs.getD i false)]).length := by
        rw [List.length_append, List.length_singleton, hwXs_len]; omega
      rw [foldl_append_getD ysOut _ C.output hlen]
      have hCo : C.output = wXs.length := by rw [hwXs_len]; omega
      rw [hCo, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    rw [hCe, hgOut_op]
    congr 1
    apply List.map_congr_left
    intro w _
    by_cases h1 : w < n * n
    · have hget : wXs.getD w false = decide (w ∈ T) := by
        rw [hfold_base xsOut (graphVec n T) w (by rw [graphVec_length]; exact h1), graphVec_getD]
        simp [h1]
      simp only [gWireSet, h1, ↓reduceIte]
      simpa [Finset.singleton_subset_iff] using hget
    · by_cases h2 : w < n * n + jOut
      · have hwj : w - n * n < jOut := by omega
        have hxs_get : xsOut[w - n * n]? = C.gates[w - n * n]? := by
          dsimp only [xsOut]
          rw [List.getElem?_take_of_lt hwj]
        let gk : Gate := C.gates[w - n * n]
        have hgk : C.gates[w - n * n]? = some gk := List.getElem?_eq_getElem (by omega)
        have hgk_xs : xsOut[w - n * n]? = some gk := by rw [hxs_get, hgk]
        have hne : n * n + (w - n * n) ≠ C.output := by omega
        have hgk_spec := (hstruct (w - n * n) gk hgk).2 hne
        have hval := hsplit_gate xsOut (graphVec n T) (graphVec_length n T) (w - n * n) gk hgk_xs hgk_spec.1 hgk_spec.2
        rw [show n * n + (w - n * n) = w by omega] at hval
        have heq_sub : decide (∀ i ∈ gk.inputs, (graphVec n T).getD i false = true) = decide (gk.inputs.toFinset ⊆ T) := by
          simp only [decide_eq_decide]
          constructor
          · intro h i hi
            have hg := h i (List.mem_toFinset.mp hi)
            rw [graphVec_getD, decide_eq_true_eq] at hg
            exact hg.1
          · intro h i hi
            rw [graphVec_getD, decide_eq_true_eq]
            exact ⟨h (List.mem_toFinset.mpr hi), hgk_spec.2 i hi⟩
        simp only [gWireSet, h1, h2, ↓reduceIte, hgk]
        exact hval.trans heq_sub
      · have hnone : wXs.getD w false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hwXs_len]; omega)]; rfl
        simp only [gWireSet, h1, h2, ↓reduceIte]
        exact hnone

  have hGateForClique : ∀ S : Finset (Fin n), S.card = k →
      ∃ j : Fin C.gates.length, ∃ g : Gate, C.gates[j.val]? = some g ∧ g.inputs.toFinset = cliqueEdges n S := by
    intro S hS
    let E := cliqueEdges n S
    have hEcard : 3 ≤ E.card := cliqueEdges_card_ge hk hS
    have hLHS : (∑ T ∈ E.powerset, if C.eval (graphVec n T) then (1 : ZMod 2) else 0) = 1 := by
      have hterm : ∀ T ∈ E.powerset, (if C.eval (graphVec n T) then (1 : ZMod 2) else 0) =
          if T = E then 1 else 0 := by
        intro T hT
        have hTE : T ⊆ E := Finset.mem_powerset.mp hT
        have hev : C.eval (graphVec n T) = true ↔ T = E := by
          rw [hdec (graphVec n T) (graphVec_length n T)]
          exact graphVec_clique_iff (by omega) hS hTE
        by_cases hteq : T = E
        · have hevE : C.eval (graphVec n E) = true := by simpa [hteq] using hev.mpr hteq
          simp [hteq, hevE]
        · have hnf : C.eval (graphVec n T) = false := Bool.eq_false_of_not_eq_true (fun h => hteq (hev.mp h))
          simp [hteq, hnf]
      rw [Finset.sum_congr rfl hterm]
      simp
    have hRHS_sum : ∀ (l : List ℕ),
        (∑ T ∈ E.powerset, (l.map fun w => if (match gWireSet w with | some B => decide (B ⊆ T) | none => false) then (1 : ZMod 2) else 0).sum) =
        (l.map fun w => match gWireSet w with
          | some B => if B = E then (1 : ZMod 2) else 0
          | none => 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        congr 1
        cases hw : gWireSet w with
        | none => simp
        | some B => simpa using sum_powerset_subset_zmod2 E B
    have hones : (∑ _T ∈ E.powerset, (1 : ZMod 2)) = 0 := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
        zmod2_pow_ite, if_neg (by omega)]
    have hsum1 : (∑ T ∈ E.powerset, (if C.eval (graphVec n T) then (1 : ZMod 2) else 0)) =
        (gOut.inputs.map fun w => match gWireSet w with
          | some B => if B = E then (1 : ZMod 2) else 0
          | none => 0).sum := by
      have hcongr : ∀ T ∈ E.powerset, (if C.eval (graphVec n T) then (1 : ZMod 2) else 0) =
          1 + (gOut.inputs.map fun w => if (match gWireSet w with | some B => decide (B ⊆ T) | none => false) then (1 : ZMod 2) else 0).sum := by
        intro T _
        rw [hEval_mod2 T, mod2_eval_zmod2, List.map_map]
        rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, hones, zero_add, hRHS_sum]
    rw [hLHS] at hsum1
    by_contra hnone
    have hall0 : ∀ w ∈ gOut.inputs, (match gWireSet w with | some B => if B = E then (1 : ZMod 2) else 0 | none => 0) = 0 := by
      intro w _
      dsimp only [gWireSet]
      split_ifs with h1 h2
      · have hne : ({w} : Finset ℕ) ≠ E := by
          intro h
          have hc := congrArg Finset.card h
          simp at hc; omega
        simp [hne]
      · cases hget : C.gates[w - n * n]? with
        | none => rfl
        | some gk =>
          have hne : gk.inputs.toFinset ≠ E := fun h => hnone ⟨⟨w - n * n, by omega⟩, gk, hget, h⟩
          simp [hne]
      · rfl
    have hlist0 : ∀ (l : List ℕ),
        (∀ w ∈ l, (match gWireSet w with | some B => if B = E then (1 : ZMod 2) else 0 | none => 0) = 0) →
        (l.map fun w => match gWireSet w with | some B => if B = E then (1 : ZMod 2) else 0 | none => 0).sum = 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons w ws ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        rw [hl w List.mem_cons_self, ih (fun x hx => hl x (List.mem_cons_of_mem w hx)), add_zero]
    rw [hlist0 gOut.inputs hall0] at hsum1
    exact absurd hsum1 (by decide)

  let pick : Finset (Fin n) → Fin C.gates.length := fun S =>
    if hS : S.card = k then Classical.choose (hGateForClique S hS) else ⟨0, by
      have : 0 < n.choose k := Nat.choose_pos hkn
      have huniq : (Finset.univ : Finset (Fin n)).powersetCard k |>.Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact this
      obtain ⟨S0, hS0⟩ := huniq
      exact Nat.zero_lt_of_lt (Classical.choose (hGateForClique S0 (Finset.mem_powersetCard.mp hS0).2)).isLt⟩
  have hinj : Set.InjOn pick (Finset.univ.powersetCard k : Finset (Finset (Fin n))) := by
    intro S1 hS1 S2 hS2 heq
    have hc1 : S1.card = k := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS1)).2
    have hc2 : S2.card = k := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS2)).2
    have hsp1 := Classical.choose_spec (hGateForClique S1 hc1)
    have hsp2 := Classical.choose_spec (hGateForClique S2 hc2)
    simp only [pick, dif_pos hc1, dif_pos hc2] at heq
    rcases hsp1 with ⟨g1, hg1, he1⟩
    rcases hsp2 with ⟨g2, hg2, he2⟩
    have hidx_eq : (Classical.choose (hGateForClique S1 hc1)).val = (Classical.choose (hGateForClique S2 hc2)).val :=
      congrArg Fin.val heq
    rw [hidx_eq, hg2] at hg1
    have hg_eq : g2 = g1 := Option.some.inj hg1
    subst hg_eq
    exact cliqueEdges_inj (by omega) hc1 hc2 (he1.symm.trans he2)
  have hle := Finset.card_le_card_of_injOn pick (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  simpa [Circuit.size, Finset.card_powersetCard] using hle

end PEqualNP.Outside.L_clb_733_aux

theorem PEqualNP.Outside.L_clb_733 : (
  ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
    3 ≤ k → k ≤ n →
    (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
      (n * n + j = C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.mod 2) ∧
      (n * n + j ≠ C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∀ i ∈ g.inputs, i < n * n)) →
    C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n) →
    n.choose k ≤ C.size
  ) :=
  PEqualNP.Outside.L_clb_733_aux.main_proof
