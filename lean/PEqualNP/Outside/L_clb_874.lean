import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_874_aux

open PEqualNP.CircuitLowerBounds

def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

theorem edgeIdx_lt {i j n : ℕ} (hij : i < j) (hjn : j < n) : edgeIdx i j < n.choose 2 := by
  rw [edgeIdx, Nat.choose_two_right]
  have h1 : j * (j - 1) / 2 + i < j * (j - 1) / 2 + j := Nat.add_lt_add_left hij _
  have h2 : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
    have hmul : j * (j - 1) + 2 * j = (j + 1) * j := by
      cases j with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one]; ring
    rw [← hmul, Nat.add_mul_div_left _ _ (by omega)]
  have h3 : (j + 1) * j ≤ n * (n - 1) := Nat.mul_le_mul hjn (by omega)
  have h4 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := Nat.div_le_div_right h3
  omega

theorem edgeIdx_ge {i j n : ℕ} (hnj : n ≤ j) : n.choose 2 ≤ edgeIdx i j := by
  rw [edgeIdx, Nat.choose_two_right]
  have h1 : n * (n - 1) ≤ j * (j - 1) := Nat.mul_le_mul hnj (by omega)
  have h2 : n * (n - 1) / 2 ≤ j * (j - 1) / 2 := Nat.div_le_div_right h1
  omega

def pad (n m : ℕ) (x : List Bool) : List Bool :=
  x ++ List.replicate ((n + m).choose 2 - n.choose 2) true

theorem pad_length {n m : ℕ} {x : List Bool} (hx : x.length = n.choose 2) :
    (pad n m x).length = (n + m).choose 2 := by
  have hle : n.choose 2 ≤ (n + m).choose 2 := Nat.choose_le_choose 2 (Nat.le_add_right n m)
  simp [pad, hx, hle]

theorem pad_clique_iff {n k m : ℕ} (hk : 1 ≤ k) {x : List Bool} (hx : x.length = n.choose 2) :
    (∃ S : Finset (Fin (n + m)), S.card = k + m ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (pad n m x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor
  · rintro ⟨S, hcard, hedge⟩
    let S0 : Finset (Fin (n + m)) := S.filter (fun v => (v : ℕ) < n)
    let S1 : Finset (Fin (n + m)) := S.filter (fun v => n ≤ (v : ℕ))
    have hS1card : S1.card ≤ m := by
      have hsub : S1 ⊆ Finset.univ.image (Fin.natAdd n) := by
        intro v hv
        have hvlt : (v : ℕ) < n + m := v.isLt
        have hnv : n ≤ (v : ℕ) := (Finset.mem_filter.mp hv).2
        simp only [S1, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨(v : ℕ) - n, by omega⟩, Fin.ext ?_⟩
        simp; omega
      calc S1.card ≤ (Finset.univ.image (Fin.natAdd n)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Fintype.card_fin m
    have hunion : S0.card + S1.card = S.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v
        rcases Nat.lt_or_ge (v : ℕ) n with h | h <;> simp [S0, S1, h, Nat.not_le_of_lt, Nat.not_lt_of_ge]
      · rw [Finset.disjoint_left]; intro v h1 h2; simp only [S0, S1, Finset.mem_filter] at h1 h2; omega
    have hk_le : k ≤ S0.card := by omega
    obtain ⟨T, hTS0, hTcard⟩ := Finset.exists_subset_card_eq hk_le
    let f : Fin (n + m) → Fin n := fun v => if hv : (v : ℕ) < n then ⟨v, hv⟩ else ⟨0, by
      rcases Finset.card_pos.mp (by omega : 0 < S0.card) with ⟨z, hz⟩
      exact Nat.zero_lt_of_lt ((Finset.mem_filter.mp hz).2)⟩
    have hinj : Set.InjOn f T := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp (hTS0 ha)).2
      have hb' := (Finset.mem_filter.mp (hTS0 hb)).2
      simp only [f, dif_pos ha', dif_pos hb'] at hab
      exact Fin.ext (Fin.mk.inj hab)
    refine ⟨T.image f, by rw [Finset.card_image_of_injOn hinj, hTcard], ?_⟩
    intro i hi j hj hij
    simp only [Finset.mem_image] at hi hj
    rcases hi with ⟨a, ha, rfl⟩
    rcases hj with ⟨b, hb, rfl⟩
    have haS := hTS0 ha
    have hbS := hTS0 hb
    have ha_lt : (a : ℕ) < n := (Finset.mem_filter.mp haS).2
    have hb_lt : (b : ℕ) < n := (Finset.mem_filter.mp hbS).2
    have hfa : (f a : ℕ) = (a : ℕ) := by simp [f, ha_lt]
    have hfb : (f b : ℕ) = (b : ℕ) := by simp [f, hb_lt]
    have hab_lt : (a : ℕ) < (b : ℕ) := by rwa [hfa, hfb] at hij
    have hpad := hedge a (Finset.mem_filter.mp haS).1 b (Finset.mem_filter.mp hbS).1 hab_lt
    have hidx : (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) < x.length := by
      rw [hx]; exact edgeIdx_lt hab_lt hb_lt
    have heq : (pad n m x).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false =
        x.getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false := by
      simp [pad, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
    rw [hfa, hfb, ← heq]
    exact hpad
  · rintro ⟨S, hcard, hedge⟩
    let S0 := S.image (Fin.castAdd m)
    let S1 := (Finset.univ : Finset (Fin m)).image (Fin.natAdd n)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      simp only [S0, S1, Finset.mem_image, Finset.mem_univ, true_and] at hv0 hv1
      rcases hv0 with ⟨a, _, rfl⟩
      rcases hv1 with ⟨b, hbeq⟩
      have hval := congrArg Fin.val hbeq
      simp at hval; omega
    have hcard0 : S0.card = k := by
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n m), hcard]
    have hcard1 : S1.card = m := by
      rw [Finset.card_image_of_injective _ (Fin.natAdd_injective m n), Finset.card_univ, Fintype.card_fin]
    refine ⟨S0 ∪ S1, by rw [Finset.card_union_of_disjoint hdisj, hcard0, hcard1], ?_⟩
    intro i hi j hj hij
    by_cases hjn : (j : ℕ) < n
    · have hi0 : i ∈ S0 := by
        rcases Finset.mem_union.mp hi with h | h
        · exact h
        · simp only [S1, Finset.mem_image] at h; rcases h with ⟨b, _, rfl⟩
          exfalso; have : n + (b : ℕ) < n := by simpa using hij.trans hjn
          omega
      have hj0 : j ∈ S0 := by
        rcases Finset.mem_union.mp hj with h | h
        · exact h
        · simp only [S1, Finset.mem_image] at h; rcases h with ⟨b, _, rfl⟩
          exfalso; have : n + (b : ℕ) < n := by simpa using hjn
          omega
      rcases Finset.mem_image.mp hi0 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hj0 with ⟨b, hb, rfl⟩
      have hab : (a : ℕ) < (b : ℕ) := by simpa using hij
      have hxget := hedge a ha b hb hab
      have hidx : (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) < x.length := by
        rw [hx]; exact edgeIdx_lt hab b.isLt
      simpa [pad, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx] using hxget
    · have hge : n.choose 2 ≤ (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) := edgeIdx_ge (Nat.le_of_not_lt hjn)
      have hltM : (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) < (n + m).choose 2 := edgeIdx_lt hij j.isLt
      have hxle : x.length ≤ (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) := by rw [hx]; exact hge
      rw [pad, List.getD_eq_getElem?_getD, List.getElem?_append_right hxle, hx,
        List.getElem?_replicate, if_pos (by omega)]
      rfl

def mapWire (N M dead t w : ℕ) : ℕ :=
  if w < N then w
  else if w < M then dead
  else if w < M + N then N + (w - M)
  else if w < 2 * M then dead
  else if w < 2 * M + t then 2 * N + (w - 2 * M)
  else dead

def mapGate (N M dead t : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      ⟨GateOp.and, g.inputs.filterMap fun w =>
        if N ≤ w ∧ w < M then none else some (mapWire N M dead t w)⟩
  | GateOp.or =>
      if g.inputs.any fun w => decide (N ≤ w ∧ w < M) then ⟨GateOp.and, []⟩
      else ⟨GateOp.or, g.inputs.map (mapWire N M dead t)⟩
  | op => ⟨op, g.inputs⟩

def transGates (N M dead : ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | t, g :: gs => mapGate N M dead t g :: transGates N M dead (t + 1) gs

theorem transGates_length (N M dead t : ℕ) (gs : List Gate) :
    (transGates N M dead t gs).length = gs.length := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih => simp [transGates, ih]

theorem transGates_getElem? (N M dead t : ℕ) (gs : List Gate) (i : ℕ) :
    (transGates N M dead t gs)[i]? = (gs[i]?).map (mapGate N M dead (t + i)) := by
  induction gs generalizing t i with
  | nil => simp [transGates]
  | cons g gs ih =>
    cases i with
    | zero => simp [transGates]
    | succ i =>
      simp only [transGates, List.getElem?_cons_succ]
      rw [ih (t + 1) i, Nat.add_assoc, Nat.add_comm 1 i]

theorem transGates_op_ok (N M dead t : ℕ) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ g ∈ transGates N M dead t gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  induction gs generalizing t with
  | nil => intro g hg; simp [transGates] at hg
  | cons g gs ih =>
    intro g' hg'
    simp only [transGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · rcases h g List.mem_cons_self with hop | hop <;> simp [mapGate, hop]
      split_ifs <;> simp
    · exact ih (t + 1) (fun x hx => h x (List.mem_cons_of_mem g hx)) g' hg'

structure Inv (N M dead t : ℕ) (wC wP : List Bool) (dC dP : List ℕ) : Prop where
  lenWC : wC.length = 2 * M + t
  lenWP : wP.length = 2 * N + t
  lenDC : dC.length = 2 * M + t
  lenDP : dP.length = 2 * N + t
  leDead : 2 * N + t ≤ dead
  low : ∀ w < N, wC.getD w false = wP.getD w false ∧ dP.getD w 0 ≤ dC.getD w 0
  padTrue : ∀ w, N ≤ w → w < M → wC.getD w false = true
  negLow : ∀ w, M ≤ w → w < M + N → wC.getD w false = wP.getD (N + (w - M)) false ∧ dP.getD (N + (w - M)) 0 ≤ dC.getD w 0
  padFalse : ∀ w, M + N ≤ w → w < 2 * M → wC.getD w false = false
  gateMatch : ∀ j < t, wC.getD (2 * M + j) false = wP.getD (2 * N + j) false ∧ dP.getD (2 * N + j) 0 ≤ dC.getD (2 * M + j) 0

theorem foldr_max_le {l1 l2 : List ℕ} (h : ∀ a ∈ l1, ∃ b ∈ l2, a ≤ b) :
    l1.foldr max 0 ≤ l2.foldr max 0 := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hx : ∃ b ∈ l2, x ≤ b := h x List.mem_cons_self
    rcases hx with ⟨b, hb, hxb⟩
    have hble : b ≤ l2.foldr max 0 := by
      clear h ih hxb x xs
      induction l2 with
      | nil => simp at hb
      | cons y ys ihy =>
        simp only [List.mem_cons] at hb
        simp only [List.foldr_cons]
        rcases hb with rfl | hb
        · exact le_max_left _ _
        · exact le_trans (ihy hb) (le_max_right _ _)
    exact max_le (le_trans hxb hble) (ih fun a ha => h a (List.mem_cons_of_mem x ha))

theorem wire_rel {N M dead t : ℕ} {wC wP : List Bool} {dC dP : List ℕ}
    (hinv : Inv N M dead t wC wP dC dP) (w : ℕ) (hnot : ¬ (N ≤ w ∧ w < M)) :
    wP.getD (mapWire N M dead t w) false = wC.getD w false ∧
      dP.getD (mapWire N M dead t w) 0 ≤ dC.getD w 0 := by
  have hdeadP : wP.getD dead false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hinv.lenWP]; exact hinv.leDead)]; rfl
  have hddeadP : dP.getD dead 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hinv.lenDP]; exact hinv.leDead)]; rfl
  unfold mapWire
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨(hinv.low w h1).1.symm, (hinv.low w h1).2⟩
  · exact absurd ⟨Nat.le_of_not_lt h1, h2⟩ hnot
  · exact ⟨(hinv.negLow w (Nat.le_of_not_lt h2) h3).1.symm, (hinv.negLow w (Nat.le_of_not_lt h2) h3).2⟩
  · exact ⟨hdeadP.trans (hinv.padFalse w (Nat.le_of_not_lt h3) h4).symm, by rw [hddeadP]; exact Nat.zero_le _⟩
  · have hm := hinv.gateMatch (w - 2 * M) (by omega)
    rw [show 2 * M + (w - 2 * M) = w by omega] at hm
    exact ⟨hm.1.symm, hm.2⟩
  · have hwC : wC.getD w false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hinv.lenWC]; omega)]; rfl
    exact ⟨hdeadP.trans hwC.symm, by rw [hddeadP]; exact Nat.zero_le _⟩

theorem step_and_eval (N M dead t : ℕ) (wC wP : List Bool) (dC dP : List ℕ) (hinv : Inv N M dead t wC wP dC dP)
    (ins : List ℕ) :
    ((ins.filterMap fun w => if N ≤ w ∧ w < M then none else some (mapWire N M dead t w)).map
      fun i => wP.getD i false).all id =
    (ins.map fun i => wC.getD i false).all id := by
  induction ins with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : N ≤ w ∧ w < M
    · have htrue : wC.getD w false = true := hinv.padTrue w hw.1 hw.2
      rw [List.filterMap_cons, if_pos hw, List.map_cons, List.all_cons, id_eq, htrue, Bool.true_and, ih]
    · have hwrel := (wire_rel hinv w hw).1
      rw [List.filterMap_cons, if_neg hw, List.map_cons, List.map_cons, List.all_cons, List.all_cons,
        id_eq, id_eq, hwrel, ih]

theorem step_or_eval (N M dead t : ℕ) (wC wP : List Bool) (dC dP : List ℕ) (hinv : Inv N M dead t wC wP dC dP)
    (ins : List ℕ) :
    (if ins.any (fun w => decide (N ≤ w ∧ w < M)) then true
     else ((ins.map (mapWire N M dead t)).map (fun i => wP.getD i false)).any id) =
    (ins.map fun i => wC.getD i false).any id := by
  induction ins with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : N ≤ w ∧ w < M
    · have htrue : wC.getD w false = true := hinv.padTrue w hw.1 hw.2
      have hany : ((w :: ws).any fun w => decide (N ≤ w ∧ w < M)) = true := by simp [hw]
      rw [if_pos hany, List.map_cons, List.any_cons, id_eq, htrue, Bool.true_or]
    · have hany : ((w :: ws).any fun w => decide (N ≤ w ∧ w < M)) =
          (ws.any fun w => decide (N ≤ w ∧ w < M)) := by simp [hw]
      rw [hany]
      have hwrel := (wire_rel hinv w hw).1
      by_cases hws : (ws.any fun w => decide (N ≤ w ∧ w < M)) = true
      · rw [if_pos hws] at ih ⊢
        rw [List.map_cons, List.any_cons, id_eq, ← ih, Bool.or_true]
      · have hwsf : (ws.any fun w => decide (N ≤ w ∧ w < M)) = false := Bool.eq_false_of_not_eq_true hws
        rw [hwsf] at ih ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
        simp only [List.map_cons, List.any_cons, id_eq, hwrel, ih]

theorem step_inv (N M dead t : ℕ) (hNM : N ≤ M) (wC wP : List Bool) (dC dP : List ℕ)
    (hinv : Inv N M dead t wC wP dC dP) (hle : 2 * N + (t + 1) ≤ dead)
    (g : Gate) (hgop : g.op = GateOp.and ∨ g.op = GateOp.or) :
    let gP := mapGate N M dead t g
    let vC := g.op.eval (g.inputs.map fun i => wC.getD i false)
    let vP := gP.op.eval (gP.inputs.map fun i => wP.getD i false)
    let dpC := (g.inputs.map fun i => dC.getD i 0).foldr max 0 + 1
    let dpP := (gP.inputs.map fun i => dP.getD i 0).foldr max 0 + 1
    Inv N M dead (t + 1) (wC ++ [vC]) (wP ++ [vP]) (dC ++ [dpC]) (dP ++ [dpP]) := by
  intro gP vC vP dpC dpP
  have hvEq : vP = vC := by
    rcases hgop with hop | hop
    · simp only [gP, vC, vP, mapGate, hop, GateOp.eval]
      exact step_and_eval N M dead t wC wP dC dP hinv g.inputs
    · simp only [gP, vC, vP, mapGate, hop]
      split_ifs with hany
      · simp only [GateOp.eval, List.map_nil, List.any_nil]
        have := step_or_eval N M dead t wC wP dC dP hinv g.inputs
        rw [if_pos hany] at this
        exact this
      · simp only [GateOp.eval]
        have := step_or_eval N M dead t wC wP dC dP hinv g.inputs
        rw [if_neg hany] at this
        exact this
  have hdpLe : dpP ≤ dpC := by
    apply Nat.add_le_add_right
    apply foldr_max_le
    intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨w', hw', rfl⟩
    rcases hgop with hop | hop
    · simp only [gP, mapGate, hop, List.mem_filterMap] at hw'
      rcases hw' with ⟨w, hwg, hwmap⟩
      by_cases hnm : N ≤ w ∧ w < M
      · simp [hnm] at hwmap
      · simp only [hnm, ↓reduceIte, Option.some.injEq] at hwmap
        subst hwmap
        exact ⟨dC.getD w 0, List.mem_map.mpr ⟨w, hwg, rfl⟩, (wire_rel hinv w hnm).2⟩
    · simp only [gP, mapGate, hop] at hw'
      split_ifs at hw' with hany
      · simp at hw'
      · simp only [List.mem_map] at hw'
        rcases hw' with ⟨w, hwg, rfl⟩
        have hnm : ¬ (N ≤ w ∧ w < M) := fun h => by
          have : g.inputs.any (fun w => decide (N ≤ w ∧ w < M)) = true :=
            List.any_eq_true.mpr ⟨w, hwg, decide_eq_true h⟩
          exact hany this
        exact ⟨dC.getD w 0, List.mem_map.mpr ⟨w, hwg, rfl⟩, (wire_rel hinv w hnm).2⟩
  have appGetBool : ∀ (l : List Bool) (x : Bool) (i : ℕ), i < l.length → (l ++ [x]).getD i false = l.getD i false := by
    intro l x i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have appGetNat : ∀ (l : List ℕ) (x : ℕ) (i : ℕ), i < l.length → (l ++ [x]).getD i 0 = l.getD i 0 := by
    intro l x i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  refine ⟨by simp [hinv.lenWC, Nat.add_assoc], by simp [hinv.lenWP, Nat.add_assoc],
    by simp [hinv.lenDC, Nat.add_assoc], by simp [hinv.lenDP, Nat.add_assoc], hle, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [appGetBool wC vC w (by rw [hinv.lenWC]; omega), appGetBool wP vP w (by rw [hinv.lenWP]; omega),
      appGetNat dC dpC w (by rw [hinv.lenDC]; omega), appGetNat dP dpP w (by rw [hinv.lenDP]; omega)]
    exact hinv.low w hw
  · intro w h1 h2
    rw [appGetBool wC vC w (by rw [hinv.lenWC]; omega)]
    exact hinv.padTrue w h1 h2
  · intro w h1 h2
    rw [appGetBool wC vC w (by rw [hinv.lenWC]; omega),
      appGetBool wP vP (N + (w - M)) (by rw [hinv.lenWP]; omega),
      appGetNat dC dpC w (by rw [hinv.lenDC]; omega),
      appGetNat dP dpP (N + (w - M)) (by rw [hinv.lenDP]; omega)]
    exact hinv.negLow w h1 h2
  · intro w h1 h2
    rw [appGetBool wC vC w (by rw [hinv.lenWC]; omega)]
    exact hinv.padFalse w h1 h2
  · intro j hj
    by_cases hjlt : j < t
    · rw [appGetBool wC vC (2 * M + j) (by rw [hinv.lenWC]; omega),
        appGetBool wP vP (2 * N + j) (by rw [hinv.lenWP]; omega),
        appGetNat dC dpC (2 * M + j) (by rw [hinv.lenDC]; omega),
        appGetNat dP dpP (2 * N + j) (by rw [hinv.lenDP]; omega)]
      exact hinv.gateMatch j hjlt
    · have hjeq : j = t := by omega
      have c1 : (wC ++ [vC]).getD (2 * M + t) false = vC := by
        simp [List.getD_eq_getElem?_getD, hinv.lenWC]
      have c2 : (wP ++ [vP]).getD (2 * N + t) false = vP := by
        simp [List.getD_eq_getElem?_getD, hinv.lenWP]
      have c3 : (dC ++ [dpC]).getD (2 * M + t) 0 = dpC := by
        simp [List.getD_eq_getElem?_getD, hinv.lenDC]
      have c4 : (dP ++ [dpP]).getD (2 * N + t) 0 = dpP := by
        simp [List.getD_eq_getElem?_getD, hinv.lenDP]
      rw [hjeq, c1, c2, c3, c4]
      exact ⟨hvEq.symm, hdpLe⟩

theorem fold_inv (N M dead : ℕ) (hNM : N ≤ M) (gs : List Gate)
    (hgop : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ t (wC wP : List Bool) (dC dP : List ℕ),
      Inv N M dead t wC wP dC dP → 2 * N + (t + gs.length) ≤ dead →
      Inv N M dead (t + gs.length)
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) wC)
        ((transGates N M dead t gs).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) wP)
        (gs.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) dC)
        ((transGates N M dead t gs).foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) dP)
  | t, wC, wP, dC, dP, hinv, hle => by
    induction gs generalizing t wC wP dC dP with
    | nil => simpa [transGates] using hinv
    | cons g gs ih =>
      have h1 := step_inv N M dead t hNM wC wP dC dP hinv (by simp at hle; omega) g (hgop g List.mem_cons_self)
      have h2 := ih (fun x hx => hgop x (List.mem_cons_of_mem g hx)) (t + 1) _ _ _ _ h1 (by simp at hle; omega)
      simpa [transGates, List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 gs.length] using h2

theorem foldl_append_getD (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD i false =
      w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlt : i < (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length := by simp; omega
    rw [List.foldl_cons, ih _ hlt]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem init_inv {n m : ℕ} {x : List Bool} (hx : x.length = n.choose 2) (lenG : ℕ) :
    let N := n.choose 2
    let M := (n + m).choose 2
    let dead := 2 * N + lenG + 1
    Inv N M dead 0
      (pad n m x ++ (pad n m x).map fun b => !b) (x ++ x.map fun b => !b)
      (List.replicate (2 * M) 0) (List.replicate (2 * N) 0) := by
  intro N M dead
  have hNM : N ≤ M := Nat.choose_le_choose 2 (Nat.le_add_right n m)
  have hpx : (pad n m x).length = M := pad_length hx
  have hrep : (List.replicate (M - N) true).length = M - N := List.length_replicate
  refine ⟨by simp [hpx]; omega, by simp [hx]; omega, by simp, by simp, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have h1 : w < x.length := by omega
    have h3 : w < 2 * M := by omega
    have h4 : w < 2 * N := by omega
    simp only [List.getD_eq_getElem?_getD, pad, List.append_assoc, List.getElem?_append_left h1,
      List.getElem?_replicate, h3, h4, decide_true, ↓reduceIte, Option.getD_some, Nat.le_refl, and_self]
  · intro w h1 h2
    have hlt1 : w < (pad n m x).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
    rw [pad, List.getElem?_append_right (by rw [hx]; exact h1), hx, List.getElem?_replicate, if_pos (by omega)]
    rfl
  · intro w h1 h2
    have hge1 : (pad n m x).length ≤ w := by omega
    have hge2 : x.length ≤ N + (w - M) := by omega
    have hlt1 : w - M < x.length := by omega
    have hlt2 : w < 2 * M := by omega
    have hlt3 : N + (w - M) < 2 * N := by omega
    have rhs : (x ++ x.map fun b => !b).getD (N + (w - M)) false = !(x.getD (w - M) false) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge2, hx]
      have : N + (w - M) - N = w - M := by omega
      rw [this, List.getElem?_map, List.getD_eq_getElem?_getD]
      rcases hxw : x[w - M]? with _ | b
      · exfalso; have := List.getElem?_eq_none_iff.mp hxw; omega
      · simp
    have lhs : (pad n m x ++ (pad n m x).map fun b => !b).getD w false = !(x.getD (w - M) false) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge1, hpx, List.getElem?_map,
        pad, List.getElem?_append_left hlt1, List.getD_eq_getElem?_getD]
      rcases hxw : x[w - M]? with _ | b
      · exfalso; have := List.getElem?_eq_none_iff.mp hxw; omega
      · simp
    rw [lhs, rhs]
    refine ⟨rfl, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt2, hlt3]
  · intro w h1 h2
    have hge1 : (pad n m x).length ≤ w := by omega
    have hge2 : x.length ≤ w - M := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge1, hpx, List.getElem?_map,
      pad, List.getElem?_append_right hge2, hx, List.getElem?_replicate, if_pos (by omega)]
    rfl
  · intro j hj; omega

theorem main_proof :
  ∀ (n k m : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ k →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    (∀ x : List Bool, x.length = (n + m).choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin (n + m)), S.card = k + m ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    ∃ P : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ P.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      P.size ≤ C.size ∧
      P.depth (2 * n.choose 2) ≤ C.depth (2 * (n + m).choose 2) ∧
      ((2 * (n + m).choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * (n + m).choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
        (2 * n.choose 2 ≤ P.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, P.gates[P.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and)) ∧
      ((2 * (n + m).choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * (n + m).choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        (2 * n.choose 2 ≤ P.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, P.gates[P.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or)) ∧
      (∀ x : List Bool, x.length = n.choose 2 →
        (P.eval (x ++ x.map (fun b => !b)) = true ↔
          ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
            x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  intro n k m C hk hgop hC
  let N := n.choose 2
  let M := (n + m).choose 2
  let dead := 2 * N + C.gates.length + 1
  let P : Circuit := ⟨transGates N M dead 0 C.gates, mapWire N M dead C.gates.length C.output⟩
  have hNM : N ≤ M := Nat.choose_le_choose 2 (Nat.le_add_right n m)
  have hfinv : ∀ x : List Bool, x.length = N →
      Inv N M dead C.gates.length
        (C.wires (pad n m x ++ (pad n m x).map fun b => !b))
        (P.wires (x ++ x.map fun b => !b))
        (C.depths (2 * M)) (P.depths (2 * N)) := by
    intro x hx
    simpa [Circuit.wires, Circuit.depths, P] using
      fold_inv N M dead hNM C.gates hgop 0 _ _ _ _ (init_inv hx C.gates.length) (by omega)

  let emptyX : List Bool := List.replicate N false
  have hempty_len : emptyX.length = N := List.length_replicate
  have hempty_C : C.eval (pad n m emptyX ++ (pad n m emptyX).map fun b => !b) = false := by
    by_contra htrue
    have htrue' : C.eval (pad n m emptyX ++ (pad n m emptyX).map fun b => !b) = true := Bool.eq_true_of_not_eq_false htrue
    have hiff := (hC (pad n m emptyX) (pad_length hempty_len)).mp htrue'
    rw [pad_clique_iff (by omega) hempty_len] at hiff
    rcases hiff with ⟨S, hScard, hSedge⟩
    have hge2 : 2 ≤ S.card := by omega
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
    · have hlt' : (b : ℕ) < (a : ℕ) := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
      exact this b hb a ha hne.symm hlt'
    have hval := hSedge a ha b hb hlt
    have hidx : (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) < N := edgeIdx_lt hlt b.isLt
    simp [emptyX, List.getD_eq_getElem?_getD, hidx] at hval
  have hempty_inv := hfinv emptyX hempty_len
  have hOutNotPad : ¬ (N ≤ C.output ∧ C.output < M) := by
    intro hnm
    have h1 := hempty_inv.padTrue C.output hnm.1 hnm.2
    rw [show C.eval (pad n m emptyX ++ (pad n m emptyX).map fun b => !b) =
      (C.wires (pad n m emptyX ++ (pad n m emptyX).map fun b => !b)).getD C.output false from rfl] at hempty_C
    rw [h1] at hempty_C; cases hempty_C
  have hOutEval : ∀ x : List Bool, x.length = N →
      P.eval (x ++ x.map fun b => !b) = C.eval (pad n m x ++ (pad n m x).map fun b => !b) := by
    intro x hx
    exact (wire_rel (hfinv x hx) C.output hOutNotPad).1
  have hOutDepth : P.depth (2 * N) ≤ C.depth (2 * M) :=
    (wire_rel hempty_inv C.output hOutNotPad).2
  refine ⟨P, transGates_op_ok N M dead 0 C.gates hgop, by simp [P, Circuit.size, transGates_length],
    hOutDepth, ?_, ?_, ?_⟩
  · rintro ⟨hgeM, g, hget, hop⟩
    have hlt_len : C.output - 2 * M < C.gates.length := (List.getElem?_eq_some_iff.mp hget).1
    have hlt_out : C.output < 2 * M + C.gates.length := by omega
    have hnm1 : ¬ C.output < N := by omega
    have hnm2 : ¬ C.output < M := by omega
    have hnm3 : ¬ C.output < M + N := by omega
    have hnm4 : ¬ C.output < 2 * M := by omega
    have hPout : P.output = 2 * N + (C.output - 2 * M) := by
      simp [P, mapWire, hnm1, hnm2, hnm3, hnm4, hlt_out]
    refine ⟨by omega, mapGate N M dead (C.output - 2 * M) g, ?_, ?_⟩
    · rw [hPout, show 2 * N + (C.output - 2 * M) - 2 * N = C.output - 2 * M by omega]
      dsimp only [P]
      rw [transGates_getElem?, Nat.zero_add, hget]
      rfl
    · simp [mapGate, hop]
  · rintro ⟨hgeM, g, hget, hop⟩
    have hlt_len : C.output - 2 * M < C.gates.length := (List.getElem?_eq_some_iff.mp hget).1
    have hlt_out : C.output < 2 * M + C.gates.length := by omega
    have hnm1 : ¬ C.output < N := by omega
    have hnm2 : ¬ C.output < M := by omega
    have hnm3 : ¬ C.output < M + N := by omega
    have hnm4 : ¬ C.output < 2 * M := by omega
    have hPout : P.output = 2 * N + (C.output - 2 * M) := by
      simp [P, mapWire, hnm1, hnm2, hnm3, hnm4, hlt_out]
    have hnoTrue : g.inputs.any (fun w => decide (N ≤ w ∧ w < M)) = false := by
      by_contra htrue
      have htrue' : g.inputs.any (fun w => decide (N ≤ w ∧ w < M)) = true := Bool.eq_true_of_not_eq_false htrue
      obtain ⟨w0, hw0, hw0nm⟩ := List.any_eq_true.mp htrue'
      simp only [decide_eq_true_eq] at hw0nm
      let t0 := C.output - 2 * M
      let xs := C.gates.take t0
      let ys := C.gates.drop (t0 + 1)
      have hxs_len : xs.length = t0 := by simp [xs, t0, Nat.min_eq_left (Nat.le_of_lt hlt_len)]
      have hgates : C.gates = xs ++ g :: ys := by
        have hg_eq : C.gates[t0] = g := (List.getElem?_eq_some_iff.mp hget).2
        have h1 : xs ++ [C.gates[t0]] = C.gates.take (t0 + 1) := List.take_append_getElem hlt_len
        rw [hg_eq] at h1
        have h2 := List.take_append_drop (t0 + 1) C.gates
        rw [← h1, List.append_assoc, List.singleton_append] at h2
        exact h2.symm
      have hinvXs := fold_inv N M dead hNM xs
        (fun x hx => hgop x (List.mem_of_mem_take hx)) 0 _ _ _ _
        (init_inv hempty_len C.gates.length) (by rw [hxs_len]; omega)
      rw [Nat.zero_add, hxs_len] at hinvXs
      let wXs := xs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (pad n m emptyX ++ (pad n m emptyX).map fun b => !b)
      have hw0true : wXs.getD w0 false = true := hinvXs.padTrue w0 hw0nm.1 hw0nm.2
      have hval_g : g.op.eval (g.inputs.map fun i => wXs.getD i false) = true := by
        rw [hop, GateOp.eval, List.any_eq_true]
        exact ⟨true, List.mem_map.mpr ⟨w0, hw0, hw0true⟩, rfl⟩
      have hCout_eq : C.output = wXs.length := by
        have : wXs.length = 2 * M + t0 := by rw [hinvXs.lenWC]
        dsimp only [t0, M] at this hgeM ⊢
        omega
      have hnext_len : C.output < (wXs ++ [g.op.eval (g.inputs.map fun i => wXs.getD i false)]).length := by
        rw [List.length_append, List.length_singleton, hCout_eq]; omega
      have hnext_get : (wXs ++ [g.op.eval (g.inputs.map fun i => wXs.getD i false)]).getD C.output false = true := by
        rw [hCout_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
        simpa using hval_g
      have hCe : C.eval (pad n m emptyX ++ (pad n m emptyX).map fun b => !b) = true := by
        rw [Circuit.eval, Circuit.wires, hgates, List.foldl_append, List.foldl_cons]
        rw [foldl_append_getD ys _ C.output hnext_len]
        exact hnext_get
      rw [hCe] at hempty_C
      cases hempty_C
    refine ⟨by omega, mapGate N M dead (C.output - 2 * M) g, ?_, ?_⟩
    · rw [hPout, show 2 * N + (C.output - 2 * M) - 2 * N = C.output - 2 * M by omega]
      dsimp only [P]
      rw [transGates_getElem?, Nat.zero_add, hget]
      rfl
    · simp only [mapGate, hop, hnoTrue]
      rfl
  · intro x hx
    rw [hOutEval x hx, hC (pad n m x) (pad_length hx), pad_clique_iff (by omega) hx]

end PEqualNP.Outside.L_clb_874_aux

theorem PEqualNP.Outside.L_clb_874 : (
  ∀ (n k m : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ k →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    (∀ x : List Bool, x.length = (n + m).choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin (n + m)), S.card = k + m ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    ∃ P : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ P.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      P.size ≤ C.size ∧
      P.depth (2 * n.choose 2) ≤ C.depth (2 * (n + m).choose 2) ∧
      ((2 * (n + m).choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * (n + m).choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
        (2 * n.choose 2 ≤ P.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, P.gates[P.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and)) ∧
      ((2 * (n + m).choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * (n + m).choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        (2 * n.choose 2 ≤ P.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, P.gates[P.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or)) ∧
      (∀ x : List Bool, x.length = n.choose 2 →
        (P.eval (x ++ x.map (fun b => !b)) = true ↔
          ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
            x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))
  ) :=
  PEqualNP.Outside.L_clb_874_aux.main_proof
