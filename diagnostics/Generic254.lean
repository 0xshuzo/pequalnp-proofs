import PEqualNP.Defs
namespace InputFloor20586
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

/-- The support of a gate: the union of the supports of the wires it reads. -/
def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

/-- The supports of all wires, starting from the supports `L` of the wires present. -/
def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

/-- The supports of the input wires: input `i` has support `{i}`. -/
def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

/-- Wire lists `w`, `w'` (for the inputs `x`, `y`) agree on every wire whose support `x` and
`y` agree on. -/
def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- Any set `W` of wires has a joint support of size at most `t + |W|`. -/
def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp


def units (g : Gate) := g.inputs.length - 1
def charge (gs : List Gate) := (gs.map units).sum
theorem units_le (g : Gate) (hg : g.inputs.length ≤ 2) : units g ≤ 1 := by unfold units; omega
theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega


theorem cnt_weight (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + units g) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + g.inputs.length := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (List.toFinset_card_le _) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    unfold units
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    unfold units
    omega


theorem countAll (gs:List Gate) : ∀t (L:List (Finset (Fin n))),
  (∀g∈gs,g.inputs.length≤2)→Cnt t L → Cnt (t+gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h;simpa [suppsFrom] using h
  | cons g gs ih =>
    intro t L bounded h
    have v:=ih (t+1) (L++[gateSupp L g]) (fun g' h'=>bounded g' (List.mem_cons_of_mem _ h'))
      (cnt_step t L g (bounded g List.mem_cons_self) h)
    rw [List.length_cons,show t+(gs.length+1)=t+1+gs.length from by omega]
    exact v


theorem countWeighted (gs : List Gate) : ∀ t (L : List (Finset (Fin n))),
    (∀ g∈gs,g.inputs.length ≤ 2) → Cnt t L → Cnt (t + charge gs) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; simpa [suppsFrom,charge] using h
  | cons g gs ih =>
    intro t L bounded h
    have v := ih (t + units g) (L ++ [gateSupp L g]) (fun g' h' => bounded g' (List.mem_cons_of_mem _ h'))
      (cnt_weight t L g (bounded g List.mem_cons_self) h)
    simpa [charge, Nat.add_assoc] using v

theorem charge_le (gs : List Gate) (bound : ∀ g∈gs,g.inputs.length ≤ 2) : charge gs ≤ gs.length := by
  induction gs with
  | nil => simp [charge]
  | cons g gs ih =>
    have u := units_le g (bound g (by simp))
    have v := ih (fun q h => bound q (by simp [h]))
    change units g + charge gs ≤ gs.length+1
    omega

theorem charge_lt (gs : List Gate) (bound : ∀ g∈gs,g.inputs.length ≤ 2)
    (ex : ∃ g∈gs,units g = 0) : charge gs < gs.length := by
  induction gs with
  | nil => simp at ex
  | cons g gs ih =>
    have sub : ∀ q∈gs,q.inputs.length ≤ 2 := fun q h => bound q (by simp [h])
    have u := units_le g (bound g (by simp))
    change units g + charge gs < gs.length+1
    obtain ⟨q,hq,h0⟩ := ex
    rcases List.mem_cons.mp hq with he | hm
    · subst q
      have := charge_le gs sub
      omega
    · have := ih sub ⟨q,hm,h0⟩
      omega

def trim (g : Gate) : Gate := ⟨g.op, match g.op with | .not => g.inputs.take 1 | _ => g.inputs⟩
def clean (C : Circuit) : Circuit := ⟨C.gates.map trim,C.output⟩

theorem trim_value (w : List Bool) (g : Gate) :
    (trim g).op.eval ((trim g).inputs.map fun i => w.getD i false) =
    g.op.eval (g.inputs.map fun i => w.getD i false) := by
  cases g with
  | mk op inp => cases op <;> cases inp <;> rfl

theorem trim_wire (gs : List Gate) (w : List Bool) : wiresFrom (gs.map trim) w = wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change wiresFrom (gs.map trim) (w ++ [(trim g).op.eval ((trim g).inputs.map _)]) =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map _)])
    rw [trim_value,ih]

theorem trim_rep {A : Fin n → Fin n → Bool} {C : Circuit} (rep : Represents A C) :
    Represents A (clean C) := by
  intro i j
  change (wiresFrom (C.gates.map trim) (oneEach i j)).getD C.output false = A i j
  rw [trim_wire]
  exact rep i j

theorem trim_fan {C : Circuit} (fan : FanInTwo C) : FanInTwo (clean C) := by
  intro g h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  obtain ⟨ops,len⟩ := fan q hq
  refine ⟨ops,?_⟩
  cases q with
  | mk op inp => cases op <;> simp_all [trim]
def input (r:Fin n) (c:Fin n) : Fin (n+n)→Bool := Fin.append (fun i=>decide (i=r)) (fun j=>decide (j=c))
lemma input_eq (r c:Fin n) : List.ofFn (input r c) = oneEach r c := by
  unfold input oneEach
  rw [List.ofFn_fin_append]
theorem twinFloor (A:Fin n→Fin n→Bool) (C:Circuit) (fan:FanInTwo C) (rep:Represents A C)
    (rows:∀a b,a≠b → ∃c,A a c ≠ A b c) (cols:∀a b,a≠b → ∃r,A r a ≠ A r b) : n+n≤C.size+3 := by
  classical
  let S:Finset (Fin (n+n)):=(suppsFrom C.gates (inputSupps (n+n))).getD C.output ∅
  have price:S.card≤C.size+1:=by
    have v:=countAll C.gates 0 (inputSupps (n+n)) (fun g hg=>(fan g hg).2) cnt_inputs {C.output}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,Nat.zero_add,Circuit.size,S] using v
  let L:=Finset.univ.filter (fun i:Fin n=>Fin.castAdd n i ∉ S)
  let R:=Finset.univ.filter (fun i:Fin n=>Fin.natAdd n i ∉ S)
  have eq {r s c d:Fin n} (h:∀i∈S,input r c i=input s d i) : A r c=A s d := by
    rw [← rep r c,← rep s d,←input_eq,←input_eq]
    exact (agree_wiresFrom _ _ C.gates _ _ _ (agree_inputs _ _)).2.2 C.output h
  have lp:L.card≤1:=by
    apply Finset.card_le_one.mpr
    intro a ma b mb
    by_contra ne
    obtain ⟨c,e⟩:=rows a b ne
    apply e
    apply eq
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k mem
      have ka:k≠a:=fun h=>(Finset.mem_filter.mp ma).2 (h ▸ mem)
      have kb:k≠b:=fun h=>(Finset.mem_filter.mp mb).2 (h ▸ mem)
      simp [input,Fin.append_right,Fin.append_left,ka,kb]
    · intro k _
      simp [input,Fin.append_right,Fin.append_left]
  have rp:R.card≤1:=by
    apply Finset.card_le_one.mpr
    intro a ma b mb
    by_contra ne
    obtain ⟨r,e⟩:=cols a b ne
    apply e
    apply eq
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k _
      simp [input,Fin.append_right,Fin.append_left]
    · intro k mem
      have ka:k≠a:=fun h=>(Finset.mem_filter.mp ma).2 (h ▸ mem)
      have kb:k≠b:=fun h=>(Finset.mem_filter.mp mb).2 (h ▸ mem)
      simp [input,Fin.append_right,Fin.append_left,ka,kb]
  have sub:Sᶜ ⊆ L.image (Fin.castAdd n) ∪ R.image (Fin.natAdd n):=by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro x h
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_compl.mp h⟩,rfl⟩)
    · intro x h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_compl.mp h⟩,rfl⟩)
  have cover:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have vl : (L.image (Fin.castAdd n)).card ≤ L.card:=Finset.card_image_le
  have vr : (R.image (Fin.natAdd n)).card ≤ R.card:=Finset.card_image_le
  have total:=Finset.card_compl_add_card S
  simp only [Fintype.card_fin] at total
  omega
theorem weightedTwin (A:Fin n→Fin n→Bool) (C:Circuit) (fan:FanInTwo C) (rep:Represents A C)
    (rows:∀a b,a≠b → ∃c,A a c ≠ A b c) (cols:∀a b,a≠b → ∃r,A r a ≠ A r b) : n+n≤charge C.gates+3 := by
  classical
  let S:Finset (Fin (n+n)):=(suppsFrom C.gates (inputSupps (n+n))).getD C.output ∅
  have price:S.card≤charge C.gates+1:=by
    have v:=countWeighted C.gates 0 (inputSupps (n+n)) (fun g hg=>(fan g hg).2) cnt_inputs {C.output}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,Nat.zero_add,Circuit.size,S] using v
  let L:=Finset.univ.filter (fun i:Fin n=>Fin.castAdd n i ∉ S)
  let R:=Finset.univ.filter (fun i:Fin n=>Fin.natAdd n i ∉ S)
  have eq {r s c d:Fin n} (h:∀i∈S,input r c i=input s d i) : A r c=A s d := by
    rw [← rep r c,← rep s d,←input_eq,←input_eq]
    exact (agree_wiresFrom _ _ C.gates _ _ _ (agree_inputs _ _)).2.2 C.output h
  have lp:L.card≤1:=by
    apply Finset.card_le_one.mpr
    intro a ma b mb
    by_contra ne
    obtain ⟨c,e⟩:=rows a b ne
    apply e
    apply eq
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k mem
      have ka:k≠a:=fun h=>(Finset.mem_filter.mp ma).2 (h ▸ mem)
      have kb:k≠b:=fun h=>(Finset.mem_filter.mp mb).2 (h ▸ mem)
      simp [input,Fin.append_right,Fin.append_left,ka,kb]
    · intro k _
      simp [input,Fin.append_right,Fin.append_left]
  have rp:R.card≤1:=by
    apply Finset.card_le_one.mpr
    intro a ma b mb
    by_contra ne
    obtain ⟨r,e⟩:=cols a b ne
    apply e
    apply eq
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k _
      simp [input,Fin.append_right,Fin.append_left]
    · intro k mem
      have ka:k≠a:=fun h=>(Finset.mem_filter.mp ma).2 (h ▸ mem)
      have kb:k≠b:=fun h=>(Finset.mem_filter.mp mb).2 (h ▸ mem)
      simp [input,Fin.append_right,Fin.append_left,ka,kb]
  have sub:Sᶜ ⊆ L.image (Fin.castAdd n) ∪ R.image (Fin.natAdd n):=by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro x h
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_compl.mp h⟩,rfl⟩)
    · intro x h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_compl.mp h⟩,rfl⟩)
  have cover:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have vl : (L.image (Fin.castAdd n)).card ≤ L.card:=Finset.card_image_le
  have vr : (R.image (Fin.natAdd n)).card ≤ R.card:=Finset.card_image_le
  have total:=Finset.card_compl_add_card S
  simp only [Fintype.card_fin] at total
  omega
def scan {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) : List α :=
  gs.foldl (fun w g => w ++ [step w g]) w


def boolStep (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)


def wireVal (n : ℕ) (C : Circuit) (w : ℕ) (x : Fin n → Bool) : Bool :=
  (C.wires (List.ofFn x)).getD w false

lemma scan_bool_mono (gs : List Gate) (hAO : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (lx ly : List Bool) (hlen : lx.length = ly.length)
    (hle : ∀ i, lx.getD i false = true → ly.getD i false = true) :
    (scan boolStep gs lx).length = (scan boolStep gs ly).length ∧
      ∀ w, (scan boolStep gs lx).getD w false = true → (scan boolStep gs ly).getD w false = true := by
  induction gs generalizing lx ly with
  | nil => exact ⟨hlen, hle⟩
  | cons g gs ih =>
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := hAO g (by simp)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or := fun g' hg' => hAO g' (by simp [hg'])
    have hstep : boolStep lx g = true → boolStep ly g = true := by
      intro h
      rcases hg with hop | hop
      · simp only [boolStep, hop, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply] at h ⊢
        intro i hi
        exact hle i (h i hi)
      · simp only [boolStep, hop, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply] at h ⊢
        rcases h with ⟨i, hi, hit⟩
        exact ⟨i, hi, hle i hit⟩
    have hlen' : (lx ++ [boolStep lx g]).length = (ly ++ [boolStep ly g]).length := by
      simp [hlen]
    have hle' : ∀ i, (lx ++ [boolStep lx g]).getD i false = true →
        (ly ++ [boolStep ly g]).getD i false = true := by
      intro i hi
      by_cases hil : i < lx.length
      · rw [List.getD_append _ _ _ _ hil] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact hle i hi
      · by_cases heq : i = lx.length
        · subst heq
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hi
          rw [hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          exact hstep hi
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hi
          simp at hi
    exact ih hgs (lx ++ [boolStep lx g]) (ly ++ [boolStep ly g]) hlen' hle'

lemma wireVal_mono {n : ℕ} {C : Circuit} (hAO : (∀ g∈C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)) {x y : Fin n → Bool}
    (hxy : ∀ i : Fin n, x i = true → y i = true) (w : ℕ) :
    wireVal n C w x = true → wireVal n C w y = true := by
  have hle : ∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true := by
    intro i hi
    by_cases hin : i < n
    · rw [List.getD_eq_getElem _ _ (by simp [hin]), List.getElem_ofFn] at hi ⊢
      exact hxy ⟨i, hin⟩ hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hi
      simp at hi
  exact (scan_bool_mono C.gates hAO (List.ofFn x) (List.ofFn y) (by simp) hle).2 w


theorem monoAll (A : Fin n → Fin n → Bool) (C : Circuit)
    (ao : ∀ g∈C.gates,g.op = GateOp.and ∨ g.op = GateOp.or)
    (fan : FanInTwo C) (rep : Represents A C)
    (row : ∀ a,∃ b c,A a c = true ∧ A b c = false)
    (col : ∀ c,∃ d a,A a c = true ∧ A a d = false) : n+n ≤ C.size+1 := by
  classical
  let S : Finset (Fin (n+n)) := (suppsFrom C.gates (inputSupps (n+n))).getD C.output ∅
  have price : S.card ≤ C.size+1 := by
    have v := countAll C.gates 0 (inputSupps (n+n)) (fun g hg => (fan g hg).2) cnt_inputs {C.output}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,Nat.zero_add,Circuit.size,S] using v
  let F (x : Fin (n+n) → Bool) := C.eval (List.ofFn x)
  have fRep (r c : Fin n) : F (input r c) = A r c := by simpa [F,input_eq] using rep r c
  have stable (x y : Fin (n+n) → Bool) (h : ∀ i∈S,x i = y i) : F x = F y :=
    (agree_wiresFrom _ _ C.gates _ _ _ (agree_inputs _ _)).2.2 C.output h
  have inc (x y : Fin (n+n) → Bool) (h : ∀ i,x i = true → y i = true) :
      F x = true → F y = true := wireVal_mono ao h C.output
  have incl : ∀ i : Fin (n+n),i ∈ S := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      by_contra miss
      obtain ⟨b,c,pos,neg⟩ := row a
      let z : Fin (n+n) → Bool := Fin.append (fun _ => false) (fun j => decide (j=c))
      have eq := stable (input a c) z (by
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro k hk
          have ha : k ≠ a := fun e => miss (e ▸ hk)
          simp [input,z,Fin.append_left,ha]
        · intro k _; simp [input,z,Fin.append_right])
      have up := inc z (input b c) (by
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro k; simp [input,z,Fin.append_left]
        · intro k; simp [input,z,Fin.append_right])
      rw [fRep,pos] at eq
      rw [fRep,neg] at up
      exact Bool.noConfusion (up eq.symm)
    · intro c
      by_contra miss
      obtain ⟨d,a,pos,neg⟩ := col c
      let z : Fin (n+n) → Bool := Fin.append (fun i => decide (i=a)) (fun _ => false)
      have eq := stable (input a c) z (by
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro k _; simp [input,z,Fin.append_left]
        · intro k hk
          have hc : k ≠ c := fun e => miss (e ▸ hk)
          simp [input,z,Fin.append_right,hc])
      have up := inc z (input a d) (by
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro k; simp [input,z,Fin.append_left]
        · intro k; simp [input,z,Fin.append_right])
      rw [fRep,pos] at eq
      rw [fRep,neg] at up
      exact Bool.noConfusion (up eq.symm)
  have full : S = Finset.univ := Finset.eq_univ_of_forall incl
  simpa [full] using price

theorem totalFloor (A : Fin n → Fin n → Bool) (C : Circuit) (fan : FanInTwo C) (rep : Represents A C)
    (rows : ∀ a b,a≠b → ∃ c,A a c ≠ A b c) (cols : ∀ a b,a≠b → ∃ c,A c a ≠ A c b)
    (row : ∀ a,∃ b c,A a c = true ∧ A b c = false)
    (col : ∀ c,∃ d a,A a c = true ∧ A a d = false) : n+n ≤ C.size+2 := by
  classical
  by_cases hn : ∃ g∈C.gates,g.op = GateOp.not
  · have hFan := trim_fan fan
    have low := weightedTwin A (clean C) hFan (trim_rep rep) rows cols
    obtain ⟨g,hg,hnot⟩ := hn
    have u : units (trim g) = 0 := by simp [units,trim,hnot]
    have save := charge_lt (clean C).gates (fun g hg => (hFan g hg).2)
      ⟨trim g,List.mem_map.mpr ⟨g,hg,rfl⟩,u⟩
    have sz : (clean C).gates.length = C.size := by simp [clean,Circuit.size]
    omega
  · have ao : ∀ g∈C.gates,g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have bound := (fan g hg).1
      change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at bound
      exact bound.elim Or.inl (fun h => h.elim Or.inr (fun q => (hn ⟨g,hg,q⟩).elim))
    have h := monoAll A C ao fan rep row col
    omega

end InputFloor20586
