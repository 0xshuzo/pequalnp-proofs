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
    change Cnt (t + (units g + charge gs)) (suppsFrom gs (L ++ [gateSupp L g]))
    rw [← Nat.add_assoc]
    exact v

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
lemma alignRight (k : Fin n) : k.addNat n = Fin.natAdd n k := by
  apply Fin.ext
  change k.val + n = n + k.val
  omega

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
      simp only [input,alignRight,Fin.append_left,Fin.append_right] <;> simp [ka,kb]
    · intro k _
      simp only [input,alignRight,Fin.append_left,Fin.append_right]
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
      simp only [input,alignRight,Fin.append_left,Fin.append_right]
    · intro k mem
      have ka:k≠a:=fun h=>(Finset.mem_filter.mp ma).2 (h ▸ mem)
      have kb:k≠b:=fun h=>(Finset.mem_filter.mp mb).2 (h ▸ mem)
      simp only [input,alignRight,Fin.append_left,Fin.append_right] <;> simp [ka,kb]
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
      simp only [input,alignRight,Fin.append_left,Fin.append_right] <;> simp [ka,kb]
    · intro k _
      simp only [input,alignRight,Fin.append_left,Fin.append_right]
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
      simp only [input,alignRight,Fin.append_left,Fin.append_right]
    · intro k mem
      have ka:k≠a:=fun h=>(Finset.mem_filter.mp ma).2 (h ▸ mem)
      have kb:k≠b:=fun h=>(Finset.mem_filter.mp mb).2 (h ▸ mem)
      simp only [input,alignRight,Fin.append_left,Fin.append_right] <;> simp [ka,kb]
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
          simp only [input,z,alignRight,Fin.append_left,Fin.append_right] <;> simp [ha]
        · intro k _; simp only [input,z,alignRight,Fin.append_left,Fin.append_right] <;> simp)
      have up := inc z (input b c) (by
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro k; simp only [input,z,alignRight,Fin.append_left,Fin.append_right] <;> simp
        · intro k; simp only [input,z,alignRight,Fin.append_left,Fin.append_right] <;> simp)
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
        · intro k _; simp only [input,z,alignRight,Fin.append_left,Fin.append_right] <;> simp
        · intro k hk
          have hc : k ≠ c := fun e => miss (e ▸ hk)
          simp only [input,z,alignRight,Fin.append_left,Fin.append_right] <;> simp [hc])
      have up := inc z (input a d) (by
        intro j
        refine Fin.addCases ?_ ?_ j
        · intro k; simp only [input,z,alignRight,Fin.append_left,Fin.append_right] <;> simp
        · intro k; simp only [input,z,alignRight,Fin.append_left,Fin.append_right] <;> simp)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def rowList : List Nat := [(0x650c16f3fa4242a * 0x10000000000000000 + 0x5a95d09c81a28695),(0x20c9e05026fb41fc * 0x10000000000000000 + 0x80230c7648146d40),(0x230e178464025a1 * 0x10000000000000000 + 0x1ec4a3d880c385bc),(0x1ee01731633b061b * 0x10000000000000000 + 0x5299ea78a3a3be12),(0x2685087080456013 * 0x10000000000000000 + 0x2e828869106d6009),(0x1b1ac0034653a6c9 * 0x10000000000000000 + 0xc30204934020620),(0x164028a4101f2e33 * 0x10000000000000000 + 0x75271218b9204501),(0x48080a00890530 * 0x10000000000000000 + 0x441881c86403489),(0x2623f89917533b28 * 0x10000000000000000 + 0xfe56b7f686ea940c),(0x2c40006002190102 * 0x10000000000000000 + 0x21085800209600),(0xc10026340097dd81 * 0x10000000000000000 + 0xa326ea68ba47ac82),(0x5c2053a6981f2b2d * 0x10000000000000000 + 0x5d0df8997a0ec96f),(0xb5fbac173e1a96dd * 0x10000000000000000 + 0xb247aa5b6c86269d),(0xe777f8e41b8b2aa0 * 0x10000000000000000 + 0x5f55a4eb8078829),(0x99a8000c890e0585 * 0x10000000000000000 + 0x230048d8f0822007),(0x1070a13b2c1d075c * 0x10000000000000000 + 0xf8b368d9600e80b5),(0x9246adc828a50065 * 0x10000000000000000 + 0x8116a4ee92bdbc94),(0x90402910148d665d * 0x10000000000000000 + 0x26e2c010c8842411),(0xcb4966df39baf83b * 0x10000000000000000 + 0x5f8879843b192fbd),(0xa08084e2aa56021 * 0x10000000000000000 + 0x402e5da228060c68),(0x1410c21b0e1d3411 * 0x10000000000000000 + 0x93536ccd0c5b8090),(0xf13b4288070d2811 * 0x10000000000000000 + 0xea012a2902c32a20),(0x12de405e2ebe232a * 0x10000000000000000 + 0x5871190a60268930),(0x1538205ca51125c1 * 0x10000000000000000 + 0xa20c094170796789),(0x21a422120b7e41c * 0x10000000000000000 + 0x82b13000000282c0),(0xb19020402036d418 * 0x10000000000000000 + 0x42200a5823ac0c00),(0x7113f4438f4f0715 * 0x10000000000000000 + 0x842b297c3fe09c38),(0x3f79244b009b0d79 * 0x10000000000000000 + 0x3e2a69503b0026cc),(0x974c7035bb3a032e * 0x10000000000000000 + 0x726300ba55262707),(0xabef655696cdfe7a * 0x10000000000000000 + 0x9a37bf66fd5acd0d),(0x4e0bc6473eb1ac80 * 0x10000000000000000 + 0x4a137963120ebee0),(0xaa40004718b02810 * 0x10000000000000000 + 0x646041008b001001),(0x62402440940600fc * 0x10000000000000000 + 0x12200048c0ae000f),(0x40c001150710fc * 0x10000000000000000 + 0x9a42244847ae9306),(0x180041520c580ea8 * 0x10000000000000000 + 0xe32c7e13c420408),(0xaf54ce206b1a2334 * 0x10000000000000000 + 0x2df1dfe9f462d02),(0xf374e25c25dd2198 * 0x10000000000000000 + 0xcd641b7178d74790),(0x810000824014c30 * 0x10000000000000000 + 0x4004480881008008),(0xa24119276d0cb0 * 0x10000000000000000 + 0x5a45a2b8c91389c9),(0xce6841535d5a66e3 * 0x10000000000000000 + 0x466aaabf2e6e2d28),(0x7f1650571e5302eb * 0x10000000000000000 + 0x960c0be428232441),(0x89d54250b2d9c010 * 0x10000000000000000 + 0x94787b6034486081),(0x4545d41406014921 * 0x10000000000000000 + 0x6016f064f9082000),(0x6bfae259249e6a6d * 0x10000000000000000 + 0xe3055879f5ff380a),(0x6484204a48b4008 * 0x10000000000000000 + 0x18e012091008c108),(0x716a08d01ea20040 * 0x10000000000000000 + 0x90618023e1db280d),(0x280d825224975389 * 0x10000000000000000 + 0xa0c3a44b26aeb100),(0xbaf85b2d2d23b1 * 0x10000000000000000 + 0xd9b61ff4785f2cb9),(0x190e080c98880307 * 0x10000000000000000 + 0x2201104ad202a089),(0x4841201000934410 * 0x10000000000000000 + 0x32409003b400820),(0x1b28e64971b242f9 * 0x10000000000000000 + 0x4c0f6a497311074c),(0x4000081a988740a1 * 0x10000000000000000 + 0x322a8088a28220cf),(0x11544444063100f8 * 0x10000000000000000 + 0xcc3422683f290400),(0xcf012c4c16998cf0 * 0x10000000000000000 + 0xc006636b8f08b684),(0x910421d804542104 * 0x10000000000000000 + 0x810c892130c52605),(0x3a9e405f38ba2b1a * 0x10000000000000000 + 0x6e511052d0429d98),(0xba90638846762005 * 0x10000000000000000 + 0x94a4d82971c14264),(0x97aff5890747af7d * 0x10000000000000000 + 0x1d5dd93fbb8f9ebe),(0x8beb7103a56b96b5 * 0x10000000000000000 + 0x81ba7273d6a740b),(0x131000240c130244 * 0x10000000000000000 + 0x2130623522800a),(0x1128201a2e096207 * 0x10000000000000000 + 0x3ed0a81c04092c83),(0x6ced7912b3ca0fb1 * 0x10000000000000000 + 0xdb77fbbfee595d2f),(0x9018060a49082312 * 0x10000000000000000 + 0x4e99009800412499),(0x5430818b3507008c * 0x10000000000000000 + 0x5a17c09f008a8487),(0xfd2ed185b67b0f74 * 0x10000000000000000 + 0x7c468b7bdfca9799),(0xaa418513be24a29 * 0x10000000000000000 + 0x104bf86e390ab54c),(0xb119e4013b33d4f1 * 0x10000000000000000 + 0x663a89d3700aec4),(0xa093444126700808 * 0x10000000000000000 + 0x6222447698a01000),(0x2000004802490100 * 0x10000000000000000 + 0x9820089061420008),(0xb512e5868b2f0534 * 0x10000000000000000 + 0x645ac1f75ea440d),(0x2250d8140cff2e21 * 0x10000000000000000 + 0x63373c13d4284c8),(0x8b50e82c80ba9b34 * 0x10000000000000000 + 0x3137558ff0dacc3),(0x7318bc7d0a5f0fa4 * 0x10000000000000000 + 0xb9377bff3d0680ab),(0xc8a081209180200b * 0x10000000000000000 + 0x1ee0684ca003848d),(0x73fb4cc92cf3084a * 0x10000000000000000 + 0xe66bec7dafffbcc9),(0xd27ac00b9c038561 * 0x10000000000000000 + 0xd87900a9a6a09359),(0x3a12c40b0500c699 * 0x10000000000000000 + 0x481e682520428608),(0xa18b220922af5719 * 0x10000000000000000 + 0x33d324d4b4dbc8fb),(0x31bcf05c0e796f31 * 0x10000000000000000 + 0x673c63df7f4f7f8a),(0xc110040590098081 * 0x10000000000000000 + 0x90ae2b20ac400029),(0xd430cad31c9f7239 * 0x10000000000000000 + 0xdc7b7cc7340a8541),(0x36fd6c30123f6d3b * 0x10000000000000000 + 0x64ffd856a06666cc),(0xb55ea62021fe479e * 0x10000000000000000 + 0x2ba3341e30a68407),(0x3890206a02330104 * 0x10000000000000000 + 0xc03838402002f251),(0x8108a100a154221 * 0x10000000000000000 + 0x200390621003b28a),(0x4025a0b23b1a4b84 * 0x10000000000000000 + 0x5e63381a465b29a0),(0x880280122d204280 * 0x10000000000000000 + 0x16400c9f382a2090),(0xa80f29483e176603 * 0x10000000000000000 + 0x46e6dd6fbeaf0e38),(0x363f2ceb8e7c2f71 * 0x10000000000000000 + 0x5b8148f88966829d),(0x3e92665b6e7befb9 * 0x10000000000000000 + 0x5f3f4e59bb03ce48),(0x8908c20402198120 * 0x10000000000000000 + 0x90207b0275460020),(0x3db4c3a3287c092d * 0x10000000000000000 + 0x1307fff83cc48ccc),(0x3309cecc48a60b75 * 0x10000000000000000 + 0x4096069c76c248a),(0xc14a6617fbaad73c * 0x10000000000000000 + 0x18d0c1e75601605),(0x1896401515090262 * 0x10000000000000000 + 0x4200000061220a04),(0xb5b07ad01a2fa250 * 0x10000000000000000 + 0x90608312e740404e),(0x6669785cc6cf6021 * 0x10000000000000000 + 0x8d251bbf385b6d28),(0xb2b76af45ff72af9 * 0x10000000000000000 + 0xd56e4668a86fd421),(0xb7f4c0e46862217b * 0x10000000000000000 + 0x47412239d7e40420),(0xd0700404040300c0 * 0x10000000000000000 + 0x8444aa252c292400),(0x8c400002600800 * 0x10000000000000000 + 0x2093102080e90e0),(0x9150028a160f855c * 0x10000000000000000 + 0xf7300360f5470192),(0x8ac1c004d0d725b1 * 0x10000000000000000 + 0xa7606168cbe2d027),(0x92724875141b8444 * 0x10000000000000000 + 0x8078ba233422220d),(0x9338204809920401 * 0x10000000000000000 + 0xa20a28d8210022c1),(0x1cf4102b25720b5d * 0x10000000000000000 + 0x5138789c6a1f3012),(0x4372a640c6150270 * 0x10000000000000000 + 0x806928413fabb495),(0x2023008081042202 * 0x10000000000000000 + 0xe81020001230011),(0x3aa58c342136689b * 0x10000000000000000 + 0xde8f6a0c2b8ba48f),(0x420100000000200 * 0x10000000000000000 + 0x1000001002000002),(0x676ccaa2bb0e2ce1 * 0x10000000000000000 + 0x57b5786fd85f918b),(0x7b33e7b6950c27b4 * 0x10000000000000000 + 0x32a6a371f5c3069f),(0x6530304b2e042207 * 0x10000000000000000 + 0x5e8a607c2e6d800b),(0x5100017aa0d4925 * 0x10000000000000000 + 0x162b25b1744c6cc9),(0xc8ff2258b4d7423a * 0x10000000000000000 + 0xd6a1082731ef6fb0),(0xd86f44d09e360e42 * 0x10000000000000000 + 0x5a71602987668930),(0x147840026124c80 * 0x10000000000000000 + 0x42736860128a2809),(0xa20906112e9e0f08 * 0x10000000000000000 + 0xf73b6470f1571c8a),(0x1d4000802452828 * 0x10000000000000000 + 0x83928f03c0a1008),(0x8068130329370f63 * 0x10000000000000000 + 0x67e889e5b4e724da),(0x22b0804f2da02089 * 0x10000000000000000 + 0x424b787a58d38198),(0x478e17a804125a1 * 0x10000000000000000 + 0x12727c51859549d),(0xc464300204112700 * 0x10000000000000000 + 0x7b142071b2096003),(0xff5237388717661a * 0x10000000000000000 + 0x53c5c86db9a3d69b),(0x77b7d931b1682310 * 0x10000000000000000 + 0xd1b22873704f6ca6),(0x2af7a1a081d62a10 * 0x10000000000000000 + 0xd1af2b402b2a50f4),(0xb092f41b0f68061d * 0x10000000000000000 + 0xdfbb2dbe74738c3a),(0x61fb729203a72c30 * 0x10000000000000000 + 0xc9052a442a425861)]
def board (i j:Fin 128) := (rowList.getD i.val 0).testBit j.val
def rowMark (i : Fin 128) : Nat := (board i 83).toNat * 1 + (board i 64).toNat * 2 + (board i 116).toNat * 4 + (board i 37).toNat * 8 + (board i 102).toNat * 16 + (board i 15).toNat * 32 + (board i 50).toNat * 64 + (board i 60).toNat * 128 + (board i 58).toNat * 256 + (board i 69).toNat * 512
set_option maxRecDepth 8192 in
def rowCodes : List Nat := [756, 537, 1014, 171, 282, 262, 963, 769, 1000, 49, 106, 995, 199, 885, 3, 165, 634, 259, 915, 602, 167, 15, 693, 86, 36, 20, 319, 919, 649, 761, 56, 272, 656, 672, 793, 589, 349, 612, 745, 795, 990, 413, 586, 607, 161, 152, 50, 735, 35, 64, 850, 642, 860, 633, 88, 309, 462, 1002, 523, 44, 387, 715, 261, 228, 1001, 698, 806, 28, 145, 837, 807, 549, 765, 418, 316, 686, 110, 163, 855, 207, 951, 839, 37, 52, 558, 385, 384, 346, 703, 1015, 641, 751, 794, 577, 517, 149, 859, 1022, 798, 332, 32, 397, 810, 29, 22, 134, 564, 256, 482, 128, 1003, 717, 446, 911, 924, 184, 8, 393, 524, 778, 62, 598, 200, 236, 141, 196, 431, 580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rowDecode : ∀ i:Fin 128, rowCodes.idxOf (rowMark i) = i.val := by decide +kernel
theorem rowSep : ∀ a b:Fin 128,a ≠ b → ∃ c:Fin 128,board a c ≠ board b c := by
  intro a b ne
  by_contra! h
  apply ne
  apply Fin.ext
  rw [← rowDecode a,← rowDecode b]
  have identical : rowMark a = rowMark b := by simp only [rowMark,h]
  rw [identical]
def colMark (i : Fin 128) : Nat := (board 11 i).toNat * 1 + (board 35 i).toNat * 2 + (board 88 i).toNat * 4 + (board 36 i).toNat * 8 + (board 77 i).toNat * 16 + (board 8 i).toNat * 32 + (board 87 i).toNat * 64 + (board 28 i).toNat * 128 + (board 43 i).toNat * 256 + (board 65 i).toNat * 512
set_option maxRecDepth 8192 in
def colCodes : List Nat := [149, 403, 677, 885, 92, 81, 529, 28, 651, 204, 746, 339, 800, 898, 25, 565, 344, 1023, 463, 881, 280, 484, 318, 376, 902, 99, 498, 591, 987, 857, 393, 374, 329, 738, 626, 967, 447, 1006, 894, 183, 106, 40, 114, 847, 875, 561, 837, 609, 919, 754, 363, 515, 50, 200, 762, 86, 285, 502, 105, 45, 693, 432, 493, 296, 853, 192, 387, 953, 30, 935, 260, 8, 191, 1015, 84, 805, 48, 367, 848, 0, 121, 1011, 349, 415, 495, 660, 556, 792, 682, 758, 364, 711, 737, 986, 2, 133, 948, 5, 137, 380, 936, 135, 844, 37, 65, 283, 6, 614, 673, 508, 427, 298, 116, 372, 718, 468, 270, 813, 394, 784, 410, 942, 167, 835, 141, 382, 265, 218]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem colDecode : ∀ i:Fin 128, colCodes.idxOf (colMark i) = i.val := by decide +kernel
theorem colSep : ∀ a b:Fin 128,a ≠ b → ∃ c:Fin 128,board c a ≠ board c b := by
  intro a b ne
  by_contra! h
  apply ne
  apply Fin.ext
  rw [← colDecode a,← colDecode b]
  have identical : colMark a = colMark b := by simp only [colMark,h]
  rw [identical]
theorem actualFloor (C:Circuit) (fan:FanInTwo C) (rep:Represents board C) : 253≤C.size := by
  have h:=twinFloor board C fan rep rowSep colSep
  omega
set_option maxRecDepth 8192 in
def rowX (i : Fin 128) : Fin 128 := ⟨(([0, 6, 2, 1, 0, 5, 0, 0, 2, 9, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 4, 5, 4, 0, 6, 10, 3, 2, 0, 0, 5, 0, 0, 1, 3, 1, 4, 3, 0, 3, 0, 0, 13, 1, 3, 0, 8, 0, 0, 5, 2, 0, 10, 2, 0, 3, 2, 1, 0, 1, 0, 0, 0, 0, 0, 2, 2, 12, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 2, 0, 0, 1, 5, 4, 3, 0, 3, 5, 2, 1, 0, 2, 1, 3, 0, 5, 10, 5, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 4, 4, 0, 1, 3, 1, 3, 0, 0, 0, 1, 2, 1, 0] : List Nat).getD i.val 0) % 128, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 8192 in
def rowY (i : Fin 128) : Fin 128 := ⟨(([1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 4, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 4, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 4, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1] : List Nat).getD i.val 0) % 128, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rowPair : ∀ a : Fin 128,board a (rowX a) = true ∧ board (rowY a) (rowX a) = false := by decide +kernel
set_option maxRecDepth 8192 in
def colX (i : Fin 128) : Fin 128 := ⟨(([0, 3, 0, 2, 0, 2, 1, 0, 1, 0, 0, 1, 3, 1, 1, 0, 2, 0, 1, 4, 1, 0, 2, 0, 0, 3, 5, 1, 4, 3, 1, 0, 4, 1, 0, 0, 0, 1, 1, 0, 2, 2, 1, 1, 0, 2, 0, 0, 0, 1, 0, 3, 0, 1, 2, 0, 6, 0, 2, 0, 0, 4, 0, 1, 2, 0, 1, 0, 1, 0, 1, 1, 1, 3, 0, 6, 8, 0, 1, 5, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 1, 0, 0, 6, 0, 3, 3, 4, 3, 1, 0, 0, 1, 5, 4, 1, 0, 2, 0, 1, 5, 0, 0, 3, 3, 1, 10, 10] : List Nat).getD i.val 0) % 128, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 8192 in
def colY (i : Fin 128) : Fin 128 := ⟨(([1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] : List Nat).getD i.val 0) % 128, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem colPair : ∀ a : Fin 128,board (colX a) a = true ∧ board (colX a) (colY a) = false := by decide +kernel

theorem concrete254 (C : Circuit) (fan : FanInTwo C) (rep : Represents board C) : 254 ≤ C.size := by
  have floor := totalFloor board C fan rep rowSep colSep
    (fun a => ⟨rowY a,rowX a,rowPair a⟩) (fun a => ⟨colY a,colX a,colPair a⟩)
  omega
theorem concrete255AO (C : Circuit) (ao : ∀ g∈C.gates,g.op = GateOp.and ∨ g.op = GateOp.or)
    (fan : FanInTwo C) (rep : Represents board C) : 255 ≤ C.size := by
  have floor := monoAll board C ao fan rep
    (fun a => ⟨rowY a,rowX a,rowPair a⟩) (fun a => ⟨colY a,colX a,colPair a⟩)
  omega
end InputFloor20586
