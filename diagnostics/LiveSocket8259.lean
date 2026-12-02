import PEqualNP.Defs

namespace CubicReaderCount
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def readers (C : Circuit) (v : ℕ) : ℕ :=
  (C.gates.filter fun g =>
    (g.inputs.take (bif g.op.eval [false] then 1 else 2)).contains v).length

def appearances (C : Circuit) (i : ℕ) := (C.output :: C.gates.flatMap Gate.inputs).count i

def internalExtra (n : ℕ) (C : Circuit) :=
  ∑ i ∈ Finset.range C.gates.length, (appearances C (n+i) - 1)

def emptySlots (C : Circuit) := 2 * C.gates.length - (C.gates.flatMap Gate.inputs).length

/-- Count every primary reader on the cubic core, one use of each isolated
OR input and one use of each gate output in a minimum circuit. -/
theorem raw_budget (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (f : (Fin n → Bool) → Bool) (C : Circuit)
    (hf : ∀ x, f x = true ↔ (∃ a ∈ A, x a = true) ∨
      ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true)
    (hC : FanInTwo C) (heval : circuitFun n C = f)
    (hmin : ∀ m, HasCircuitSize n f m → C.size ≤ m) :
    A.card + (∑ v ∈ Aᶜ, readers C v.val) + internalExtra n C + emptySlots C ≤ C.size + 1 := by
  classical
  let wiresFrom : List Gate → List Bool → List Bool := fun gs w =>
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
  have wiresFrom_append : ∀ (gs₁ gs₂ : List Gate) (w : List Bool),
      wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
    intro gs₁ gs₂ w
    simp [wiresFrom, List.foldl_append]
  have wiresFrom_length : ∀ (gs : List Gate) (w : List Bool),
      (wiresFrom gs w).length = w.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro w; simp [wiresFrom]
    | cons g gs ih =>
      intro w
      have h1 : wiresFrom (g :: gs) w =
          wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
      rw [h1, ih]
      simp
      omega
  have getD_snoc_lt : ∀ (w : List Bool) (v : Bool) (i : ℕ), i < w.length →
      (w ++ [v]).getD i false = w.getD i false := by
    intro w v i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have getD_snoc_eq : ∀ (w : List Bool) (v : Bool) (i : ℕ), i = w.length →
      (w ++ [v]).getD i false = v := by
    intro w v i hi
    subst hi
    simp
  have ofFn_getD_lt : ∀ (x : Fin n → Bool) (i : ℕ) (hi : i < n),
      (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
    intro x i hi
    rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_ofFn]
  let substWire : ℕ → ℕ → ℕ → ℕ := fun k0 a i =>
    if i < k0 then i else if i = k0 then a else i - 1
  let substGate : ℕ → ℕ → Gate → Gate := fun k0 a g =>
    ⟨g.op, g.inputs.map (substWire k0 a)⟩
  let deleteGate : Circuit → ℕ → ℕ → Circuit := fun C j a =>
    ⟨C.gates.take j ++ (C.gates.drop (j + 1)).map (substGate (n + j) a),
      substWire (n + j) a C.output⟩
  have deleteGate_ok : ∀ (C : Circuit) (j a : ℕ), FanInTwo C → FanInTwo (deleteGate C j a) := by
    intro C j a hok g hg
    rcases List.mem_append.1 hg with h1 | h1
    · exact hok g (List.mem_of_mem_take h1)
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 h1
      have h0 := hok g0 (List.mem_of_mem_drop hg0)
      exact ⟨h0.1, by simp [substGate]; exact h0.2⟩
  have deleteGate_len : ∀ (C : Circuit) (j a : ℕ), j < C.gates.length →
      (deleteGate C j a).gates.length = C.gates.length - 1 := by
    intro C j a hj
    simp only [deleteGate, List.length_append, List.length_take, List.length_map, List.length_drop]
    omega
  have deleteDeadGate : ∀ (C : Circuit) (hC : FanInTwo C) (j : ℕ) (hj : j < C.gates.length),
      C.output ≠ n + j →
      (∀ j' : ℕ, (hj' : j' < C.gates.length) → j < j' → (n + j) ∉ C.gates[j'].inputs) →
      HasCircuitSize n (circuitFun n C) (C.gates.length - 1) := by
    intro C hC j hj hout hno
    refine ⟨deleteGate C j 0, deleteGate_ok C j 0 hC,
      by show (deleteGate C j 0).gates.length ≤ C.gates.length - 1; rw [deleteGate_len C j 0 hj], ?_⟩
    intro x
    show ((deleteGate C j 0).wires (List.ofFn x)).getD (substWire (n + j) 0 C.output) false =
      (C.wires (List.ofFn x)).getD C.output false
    by_cases hlt : C.output < n + C.gates.length
    · have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
        have h1 := List.take_append_drop j C.gates
        have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
        rw [h2] at h1
        simpa only [List.append_assoc, List.singleton_append] using h1.symm
      set w₂ := wiresFrom (C.gates.take j) (List.ofFn x) with hw₂
      set w₁ := wiresFrom [C.gates[j]] w₂ with hw₁
      have hw₂_len : w₂.length = n + j := by
        rw [hw₂, wiresFrom_length, List.length_ofFn, List.length_take, Nat.min_eq_left (by omega)]
      have hw₁_len : w₁.length = n + j + 1 := by
        rw [hw₁, wiresFrom_length, hw₂_len]; simp
      have hno_drop : ∀ g ∈ C.gates.drop (j + 1), (n + j) ∉ g.inputs := by
        intro g hg
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hg
        rw [List.getElem_drop]
        exact hno (j + 1 + t) (by rw [List.length_drop] at ht; omega) (by omega)
      have haux : ∀ (gs : List Gate) (w₁' w₂' : List Bool),
          w₁'.length = w₂'.length + 1 → n + j ≤ w₂'.length →
          (∀ g ∈ gs, (n + j) ∉ g.inputs) →
          (∀ i < w₁'.length, i ≠ n + j → w₂'.getD (substWire (n + j) 0 i) false = w₁'.getD i false) →
          ∀ i < (wiresFrom gs w₁').length, i ≠ n + j →
            (wiresFrom (gs.map (substGate (n + j) 0)) w₂').getD (substWire (n + j) 0 i) false =
              (wiresFrom gs w₁').getD i false := by
        intro gs
        induction gs with
        | nil =>
          intro w₁' w₂' _ _ _ hag i hi hne
          exact hag i hi hne
        | cons g rest ih =>
          intro w₁' w₂' hlen' hk' hnod hag'
          have hstep1 : wiresFrom (g :: rest) w₁' =
              wiresFrom rest (w₁' ++ [g.op.eval (g.inputs.map fun i => w₁'.getD i false)]) := rfl
          have hstep2 : wiresFrom ((g :: rest).map (substGate (n + j) 0)) w₂' =
              wiresFrom (rest.map (substGate (n + j) 0))
                (w₂' ++ [(substGate (n + j) 0 g).op.eval
                  ((substGate (n + j) 0 g).inputs.map fun i => w₂'.getD i false)]) := rfl
          rw [hstep1, hstep2]
          have hmap : ((substGate (n + j) 0 g).inputs.map fun i => w₂'.getD i false) =
              (g.inputs.map fun i => w₁'.getD i false) := by
            simp only [substGate, List.map_map]
            apply List.map_congr_left
            intro i hi
            simp only [Function.comp_apply]
            have hne : i ≠ n + j := fun h => hnod g List.mem_cons_self (h ▸ hi)
            by_cases hlti : i < w₁'.length
            · exact hag' i hlti hne
            · have hge : w₂'.length ≤ substWire (n + j) 0 i := by
                dsimp [substWire]; split_ifs <;> omega
              rw [List.getD_eq_default _ _ hge, List.getD_eq_default _ _ (by omega)]
          rw [hmap]
          apply ih _ _ (by simp [hlen']) (by simp; omega)
            (fun g' hg' => hnod g' (List.mem_cons_of_mem _ hg'))
          intro i hi hne
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlti : i < w₁'.length
          · have hsublt : substWire (n + j) 0 i < w₂'.length := by
              dsimp [substWire]; split_ifs <;> omega
            rw [getD_snoc_lt _ _ _ hsublt, getD_snoc_lt _ _ _ hlti]
            exact hag' i hlti hne
          · have hieq : i = w₁'.length := by omega
            have hsubeq : substWire (n + j) 0 i = w₂'.length := by
              dsimp [substWire]; split_ifs <;> omega
            rw [getD_snoc_eq _ _ _ hsubeq, getD_snoc_eq _ _ _ hieq]
      show (wiresFrom (C.gates.take j ++ (C.gates.drop (j + 1)).map (substGate (n + j) 0)) (List.ofFn x)).getD
          (substWire (n + j) 0 C.output) false = (wiresFrom C.gates (List.ofFn x)).getD C.output false
      rw [wiresFrom_append, ← hw₂]
      conv_rhs => rw [hsplit, wiresFrom_append, wiresFrom_append, ← hw₂, ← hw₁]
      have hlen_rhs : (wiresFrom (C.gates.drop (j + 1)) w₁).length = n + C.gates.length := by
        rw [wiresFrom_length, hw₁_len, List.length_drop]; omega
      apply haux (C.gates.drop (j + 1)) w₁ w₂ (by omega) (by omega) hno_drop _ C.output (by omega) hout
      intro u hu hune
      have hltu : u < n + j := by omega
      simp only [substWire, hltu, ↓reduceIte]
      have hw1e : w₁ = w₂ ++ [C.gates[j].op.eval (C.gates[j].inputs.map fun i => w₂.getD i false)] := rfl
      rw [hw1e, getD_snoc_lt _ _ _ (by omega)]
    · have hge1 : (deleteGate C j 0).gates.length + n ≤ substWire (n + j) 0 C.output := by
        rw [deleteGate_len C j 0 hj]
        dsimp [substWire]
        split_ifs <;> omega
      have h1 : ((deleteGate C j 0).wires (List.ofFn x)).length =
          n + (deleteGate C j 0).gates.length := by
        show (wiresFrom _ _).length = _; rw [wiresFrom_length]; simp
      have h2 : (C.wires (List.ofFn x)).length = n + C.gates.length := by
        show (wiresFrom _ _).length = _; rw [wiresFrom_length]; simp
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  let reads : ℕ → Gate → Bool := fun v g =>
    (g.inputs.take (bif g.op.eval [false] then 1 else 2)).contains v
  have gate_eval_agree : ∀ (g : Gate), g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) →
      g.inputs.length ≤ 2 → ∀ (w₁ w₂ : List Bool) (v : ℕ),
      (∀ i, i ≠ v → w₁.getD i false = w₂.getD i false) →
      reads v g = false →
      g.op.eval (g.inputs.map fun i => w₁.getD i false) =
        g.op.eval (g.inputs.map fun i => w₂.getD i false) := by
    intro g hop hlen w₁ w₂ v hag hnr
    have hnr' : v ∉ g.inputs.take (bif g.op.eval [false] then 1 else 2) := by
      intro hm
      have ht : reads v g = true := List.contains_iff_mem.2 hm
      rw [hnr] at ht
      cases ht
    have hop' : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hop
    rcases hop' with h | h | h
    · have ht2 : g.inputs.take (bif g.op.eval [false] then 1 else 2) = g.inputs := by
        rw [h]
        have : GateOp.and.eval [false] = false := rfl
        rw [this]
        exact List.take_of_length_le hlen
      rw [ht2] at hnr'
      congr 1
      apply List.map_congr_left
      intro i hi
      exact hag i (fun he => hnr' (he ▸ hi))
    · have ht2 : g.inputs.take (bif g.op.eval [false] then 1 else 2) = g.inputs := by
        rw [h]
        have : GateOp.or.eval [false] = false := rfl
        rw [this]
        exact List.take_of_length_le hlen
      rw [ht2] at hnr'
      congr 1
      apply List.map_congr_left
      intro i hi
      exact hag i (fun he => hnr' (he ▸ hi))
    · rw [h] at hnr' ⊢
      have : GateOp.not.eval [false] = true := rfl
      rw [this] at hnr'
      rcases hgins : g.inputs with _ | ⟨a, rest⟩
      · rfl
      · rw [hgins] at hnr'
        have hav : a ≠ v := fun he => hnr' (by simp [he])
        show (!(w₁.getD a false)) = (!(w₂.getD a false))
        rw [hag a hav]
  have wiresFrom_agree_eff : ∀ (gs : List Gate), (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∀ (v : ℕ) (w₁ w₂ : List Bool), w₁.length = w₂.length →
      (∀ i, i ≠ v → w₁.getD i false = w₂.getD i false) →
      (∀ g ∈ gs, reads v g = false) →
      ∀ i, i ≠ v → (wiresFrom gs w₁).getD i false = (wiresFrom gs w₂).getD i false := by
    intro gs
    induction gs with
    | nil => intro _ v w₁ w₂ _ hag _ i hi; exact hag i hi
    | cons g rest ih =>
      intro hok v w₁ w₂ hlen hag hnr i hi
      have h1 : wiresFrom (g :: rest) w₁ =
          wiresFrom rest (w₁ ++ [g.op.eval (g.inputs.map fun k => w₁.getD k false)]) := rfl
      have h2 : wiresFrom (g :: rest) w₂ =
          wiresFrom rest (w₂ ++ [g.op.eval (g.inputs.map fun k => w₂.getD k false)]) := rfl
      rw [h1, h2]
      have hge := gate_eval_agree g (hok g List.mem_cons_self).1 (hok g List.mem_cons_self).2
        w₁ w₂ v hag (hnr g List.mem_cons_self)
      apply ih (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) v _ _
        (by simp [hlen]) _ (fun g' hg' => hnr g' (List.mem_cons_of_mem _ hg')) i hi
      intro j hj
      by_cases hlt : j < w₁.length
      · rw [getD_snoc_lt _ _ _ hlt, getD_snoc_lt _ _ _ (by omega)]
        exact hag j hj
      · by_cases heq : j = w₁.length
        · rw [getD_snoc_eq _ _ _ heq, getD_snoc_eq _ _ _ (by omega), hge]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  let slots : Circuit → List ℕ := fun D => D.output :: D.gates.flatMap Gate.inputs
  have gateSlotBound : ∀ gs : List Gate, (∀ g ∈ gs, g.inputs.length ≤ 2) →
      (gs.flatMap Gate.inputs).length ≤ 2 * gs.length := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons g tail ih =>
      intro h
      have hg := h g List.mem_cons_self
      have ht := ih (fun t hm => h t (List.mem_cons_of_mem _ hm))
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have countBound : ∀ (xs : List ℕ) (S : Finset ℕ), ∑ i ∈ S, xs.count i ≤ xs.length := by
    intro xs
    induction xs with
    | nil => intro S; simp
    | cons a xs ih =>
      intro S
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons]
      by_cases h : a ∈ S <;> simp [h, Finset.sum_ite_eq] <;> have := ih S <;> omega
  have filteredSlots : ∀ (v : ℕ) (gs : List Gate),
      (gs.filter (reads v)).length ≤ (gs.flatMap Gate.inputs).count v := by
    intro v gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.count_append, List.filter_cons]
      by_cases h : reads v g = true
      · simp only [h, ↓reduceIte]
        have hm : v ∈ g.inputs := List.mem_of_mem_take (List.contains_iff_mem.mp h)
        have hp := List.count_pos_iff.mpr hm
        simp only [List.length_cons]
        omega
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        omega
  let cnt : ℕ → ℕ := fun i => (slots C).count i
  have marked : ∀ a ∈ A, 1 ≤ cnt a.val := by
    intro a ha
    apply List.count_pos_iff.2
    by_contra hn
    have hout : C.output ≠ a.val := fun he => hn (by simp [slots, he])
    have hnr : ∀ g ∈ C.gates, reads a.val g = false := by
      intro g hg
      cases hr : reads a.val g with
      | false => rfl
      | true =>
        have hm : a.val ∈ g.inputs := List.mem_of_mem_take (List.contains_iff_mem.1 hr)
        exact absurd (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨g, hg, hm⟩)) hn
    let z : Fin n → Bool := fun _ => false
    let y : Fin n → Bool := fun j => decide (j = a)
    have hag : ∀ i, i ≠ a.val → (List.ofFn z).getD i false = (List.ofFn y).getD i false := by
      intro i hi
      by_cases hlt : i < n
      · rw [ofFn_getD_lt z i hlt, ofFn_getD_lt y i hlt]
        have hne : (⟨i, hlt⟩ : Fin n) ≠ a := fun e => hi (congrArg Fin.val e)
        simp [z, y, hne]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    have heq : circuitFun n C z = circuitFun n C y :=
      wiresFrom_agree_eff C.gates hC a.val (List.ofFn z) (List.ofFn y) (by simp) hag hnr
        C.output hout
    rw [heval] at heq
    have hz : f z = false := by
      cases hfz : f z with
      | false => rfl
      | true =>
        rcases (hf z).1 hfz with ⟨b, _, hb⟩ | ⟨b, _, _, hb, _⟩ <;> simp [z] at hb
    have hy : f y = true := (hf y).2 (Or.inl ⟨a, ha, by simp [y]⟩)
    rw [hz, hy] at heq
    cases heq
  have unmarked : ∀ a ∈ Aᶜ, readers C a.val ≤ cnt a.val := by
    intro a _
    have h := filteredSlots a.val C.gates
    change (C.gates.filter (reads a.val)).length ≤ cnt a.val
    simp only [cnt, slots, List.count_cons]
    omega
  have internal : ∀ i ∈ Finset.range C.gates.length, 1 ≤ cnt (n + i) := by
    intro i hi
    apply List.count_pos_iff.2
    by_contra hn
    have hout : C.output ≠ n + i := fun e => hn (by simp [slots, e])
    have hno : ∀ j, (hj : j < C.gates.length) → i < j → n + i ∉ C.gates[j].inputs := by
      intro j hj _ hm
      exact hn (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hj, hm⟩))
    have bad := hmin _ (heval ▸ deleteDeadGate C hC i (Finset.mem_range.1 hi) hout hno)
    change C.gates.length ≤ C.gates.length - 1 at bad
    have hipos : 0 < C.gates.length := lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.1 hi)
    omega
  have lowerA := Finset.sum_le_sum marked
  have lowerB := Finset.sum_le_sum unmarked
  have lowerI := Finset.sum_le_sum internal
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at lowerA lowerI
  have decompose : (∑ i ∈ Finset.range C.gates.length, cnt (n+i)) =
      C.gates.length + internalExtra n C := by
    have partition := Finset.sum_congr (s₁:=Finset.range C.gates.length) rfl
      (fun i hi => (show cnt (n+i) = 1 + (cnt (n+i)-1) by have := internal i hi; omega))
    simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_range,
      internalExtra,appearances,cnt,slots] using partition
  have inSum := A.sum_add_sum_compl (fun a : Fin n => cnt a.val)
  rw [Fin.sum_univ_eq_sum_range] at inSum
  have countAll := countBound (slots C) (Finset.range (n + C.gates.length))
  change ∑ i ∈ Finset.range (n + C.gates.length), cnt i ≤ (slots C).length at countAll
  rw [Finset.sum_range_add] at countAll
  have len := gateSlotBound C.gates (fun g hg => (hC g hg).2)
  simp only [slots, List.length_cons] at countAll
  unfold emptySlots
  change _ ≤ C.gates.length + 1
  omega

end CubicReaderCount
namespace Socket8259
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CubicReaderCount
variable {n : Nat} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
def Independent (I : Finset (Fin n)) := ∀ i∈I,∀ j∈I,¬G.Adj i j
theorem handshake (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ a : (Fin n),G.degree a)=2*G.edgeFinset.card := by
  classical
  have incsum (a : (Fin n)) : G.degree a=∑ e∈G.edgeFinset,if a∈e then 1 else 0 := by
    rw [Finset.sum_boole,←G.card_incidenceFinset_eq_degree a]
    congr 1
    ext e
    rw [SimpleGraph.mem_incidenceFinset,Finset.mem_filter,SimpleGraph.mem_edgeFinset]
    rfl
  have twosum (e : Sym2 (Fin n)) (he : e∈G.edgeFinset) : (∑ a : (Fin n),if a∈e then (1:ℕ) else 0)=2 := by
    revert he
    refine Sym2.inductionOn e ?_
    intro a b he
    have ne : a≠b := (SimpleGraph.mem_edgeFinset.mp he).ne
    have key : Finset.univ.filter (fun c : Fin n => c∈s(a,b)) = {a,b} := by
      ext c
      simp [Sym2.mem_iff]
    rw [Finset.sum_boole,key]
    simp [ne]
  calc
    (∑ a : (Fin n),G.degree a) = ∑ a : (Fin n),∑ e∈G.edgeFinset,if a∈e then 1 else 0 := Finset.sum_congr rfl (fun a _ => incsum a)
    _ = ∑ e∈G.edgeFinset,∑ a : (Fin n),if a∈e then 1 else 0 := Finset.sum_comm
    _ = ∑ _∈G.edgeFinset,2 := Finset.sum_congr rfl twosum
    _ = 2*G.edgeFinset.card := by simp [Nat.mul_comm]

private theorem edgeBalance (deg : ∀ v ∉ A, (G.neighborSet v).ncard = 3)
    (apart : ∀ i j, G.Adj i j → i ∉ A) : 2 * G.edgeSet.ncard = 3 * Aᶜ.card := by
  classical
  have dA : ∀ a ∈ A, G.degree a = 0 := by
    intro a ha
    exact (G.degree_eq_zero a).2 (fun j h => apart a j h ha)
  have dB : ∀ a ∈ Aᶜ, G.degree a = 3 := by
    intro a ha
    rw [← G.ncard_neighborSet]
    exact deg a (Finset.mem_compl.mp ha)
  have degreeSum := handshake G
  rw [← A.sum_add_sum_compl,Finset.sum_congr rfl dA,Finset.sum_congr rfl dB] at degreeSum
  simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul] at degreeSum
  rw [← SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
  omega

private theorem of_independent {k : ℕ}
    (apart : ∀ i j, G.Adj i j → i ∉ A) (I : Finset (Fin n)) (iU : I ⊆ Aᶜ)
    (ind : Independent G I)
    (demand : ∀ T : Finset (Fin n), (∀ i j, G.Adj i j → i ∈ T ∨ j ∈ T) → k ≤ T.card) :
    k + I.card ≤ Aᶜ.card := by
  classical
  have cov : ∀ i j, G.Adj i j → i ∈ Aᶜ \ I ∨ j ∈ Aᶜ \ I := by
    intro i j ij
    by_cases hi : i ∈ I
    · refine Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (apart j i ij.symm),?_⟩)
      exact fun hj => ind i hi j hj ij
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (apart i j ij),hi⟩)
  have cost := demand _ cov
  have c := Finset.card_sdiff_add_card_eq_card iU
  omega

lemma incidenceCharge (deg : ∀ v ∉ A,(G.neighborSet v).ncard=3)
    {S H : Finset (Fin n)} (su : S⊆Aᶜ) (hu : H⊆Aᶜ)
    (into : ∀ v∈S,∀ w,G.Adj v w → w∈H) : S.card ≤ H.card := by
  classical
  have full (v : Fin n) (hv : v∈S) : (H.filter (G.Adj v)).card=3 := by
    have eq : H.filter (G.Adj v)=G.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter,SimpleGraph.mem_neighborFinset]
      exact ⟨And.right,fun e=>⟨into v hv w e,e⟩⟩
    rw [eq,G.card_neighborFinset_eq_degree,←G.ncard_neighborSet]
    exact deg v (Finset.mem_compl.mp (su hv))
  have cap (w : Fin n) (hw : w∈H) : (S.filter fun v=>G.Adj v w).card≤3 := by
    have sub : (S.filter fun v=>G.Adj v w)⊆G.neighborFinset w :=
      fun v hv => (G.mem_neighborFinset w v).mpr (Finset.mem_filter.mp hv).2.symm
    have bound:=Finset.card_le_card sub
    rw [G.card_neighborFinset_eq_degree,←G.ncard_neighborSet,deg w (Finset.mem_compl.mp (hu hw))] at bound
    exact bound
  have sum : (∑v∈S,(H.filter (G.Adj v)).card)=(∑w∈H,(S.filter fun v=>G.Adj v w).card) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl full] at sum
  have bound:=Finset.sum_le_sum cap
  simp only [Finset.sum_const,smul_eq_mul] at sum bound
  omega

def colorClass (A : Finset (Fin n)) (r : Fin n→Nat) (col : Fin n→Bool) (b : Bool) :=
  Aᶜ.filter fun v => r v=1 ∨ (r v=2 ∧ col v=b)
theorem socketBound (r : Fin n→Nat) (col : Fin n→Bool) (k : Nat)
    (deg : ∀ v∉A,(G.neighborSet v).ncard=3) (apart : ∀i j,G.Adj i j → i∉A)
    (cover : ∀ T : Finset (Fin n),(∀i j,G.Adj i j → i∈T ∨ j∈T) → k≤T.card)
    (live : ∀v∈Aᶜ,1≤r v)
    (ports : ∀i j,G.Adj i j → r i=1 → 3≤r j)
    (colors : ∀i j,G.Adj i j → r i=2 → r j=2 → col i≠col j) :
    G.edgeSet.ncard+k≤∑v∈Aᶜ,r v := by
  classical
  let S:=Aᶜ.filter fun v => r v=1
  let H:=Aᶜ.filter fun v => 3≤r v
  let I:=colorClass A r col
  have high : S.card≤H.card := incidenceCharge G A deg (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun v hv w e=>Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (apart w v e.symm),ports v w e (Finset.mem_filter.mp hv).2⟩)
  have ind (b : Bool) : Independent G (I b) := by
    intro i hi j hj e
    have pi := (Finset.mem_filter.mp hi).2
    have pj := (Finset.mem_filter.mp hj).2
    rcases pi with h|⟨h,ci⟩
    · have h3:=ports i j e h
      rcases pj with eq|⟨eq,_⟩ <;> omega
    rcases pj with eq|⟨eq,cj⟩
    · have h3:=ports j i e.symm eq;omega
    exact colors i j e h eq (ci.trans cj.symm)
  have k0:=of_independent G A apart (I false) (Finset.filter_subset _ _) (ind false) cover
  have k1:=of_independent G A apart (I true) (Finset.filter_subset _ _) (ind true) cover
  have pt (v : Fin n) (hv : v∈Aᶜ) :
      5+(if 3≤r v then 1 else 0)≤2*r v+
      (if r v=1 ∨ (r v=2 ∧ col v=false) then 1 else 0)+
      (if r v=1 ∨ (r v=2 ∧ col v=true) then 1 else 0)+
      (if r v=1 then 1 else 0) := by
    have h:=live v hv
    cases col v <;> simp only [Bool.true_eq_false,Bool.false_eq_true,true_and,and_true,and_false,or_false] <;> split_ifs <;> omega
  have all:=Finset.sum_le_sum pt
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,
    ←Finset.card_filter] at all
  change Aᶜ.card*5 + H.card ≤ 2*(∑v∈Aᶜ,r v)+(I false).card+(I true).card+S.card at all
  have edges:=edgeBalance G A deg apart
  omega
theorem physical {k : Nat} (f : (Fin n→Bool)→Bool) (C : Circuit) (col : Fin n→Bool)
    (deg : ∀ v∉A,(G.neighborSet v).ncard=3) (apart : ∀i j,G.Adj i j → i∉A)
    (cover : ∀ T : Finset (Fin n),(∀i j,G.Adj i j → i∈T ∨ j∈T) → k≤T.card)
    (spec : ∀ x,f x=true ↔ (∃a∈A,x a=true) ∨ ∃u v,G.Adj u v ∧ x u=true ∧ x v=true)
    (fan : FanInTwo C) (eval : circuitFun n C=f)
    (minimum : ∀m, HasCircuitSize n f m → C.size≤m)
    (live : ∀v∈Aᶜ,1≤readers C v.val)
    (ports : ∀i j : Fin n,G.Adj i j → readers C i.val=1 → 3≤readers C j.val)
    (colors : ∀i j : Fin n,G.Adj i j → readers C i.val=2 → readers C j.val=2 → col i≠col j) :
    A.card+G.edgeSet.ncard+k≤C.size+1 := by
  have bound:=socketBound G A (fun v=>readers C v.val) col k deg apart cover live ports colors
  have budget:=raw_budget n G A f C spec fan eval minimum
  omega
/-- For any independent set the double-counted raw ports give an additive
certificate, valid also in the presence of singleton readers. -/
theorem weightedIndependent {k : Nat} (f : (Fin n→Bool)→Bool) (C : Circuit)
    (deg : ∀ v∉A,(G.neighborSet v).ncard=3) (apart : ∀i j,G.Adj i j → i∉A)
    (cover : ∀ T : Finset (Fin n),(∀i j,G.Adj i j → i∈T ∨ j∈T) → k≤T.card)
    (spec : ∀ x,f x=true ↔ (∃a∈A,x a=true) ∨ ∃u v,G.Adj u v ∧ x u=true ∧ x v=true)
    (fan : FanInTwo C) (eval : circuitFun n C=f)
    (minimum : ∀m, HasCircuitSize n f m → C.size≤m)
    (I : Finset (Fin n)) (sub : I⊆Aᶜ) (ind : Independent G I)
    (charge : 5*Aᶜ.card ≤ 2*((∑v∈Aᶜ,readers C v.val)+internalExtra n C+emptySlots C+I.card)) :
    A.card+G.edgeSet.ncard+k≤C.size+1 := by
  have edges:=edgeBalance G A deg apart
  have bound:=of_independent G A apart I sub ind cover
  have budget:=raw_budget n G A f C spec fan eval minimum
  omega

/-- Discount a vertex cover of the subgraph induced by high-reader vertices.
The remaining high-reader vertices then supply an independent set. -/
theorem highCover {k : Nat} (f : (Fin n→Bool)→Bool) (C : Circuit)
    (deg : ∀ v∉A,(G.neighborSet v).ncard=3) (apart : ∀i j,G.Adj i j → i∉A)
    (cover : ∀ T : Finset (Fin n),(∀i j,G.Adj i j → i∈T ∨ j∈T) → k≤T.card)
    (spec : ∀ x,f x=true ↔ (∃a∈A,x a=true) ∨ ∃u v,G.Adj u v ∧ x u=true ∧ x v=true)
    (fan : FanInTwo C) (eval : circuitFun n C=f)
    (minimum : ∀m, HasCircuitSize n f m → C.size≤m)
    (H D : Finset (Fin n)) (hH : H=Aᶜ.filter fun v=>3≤readers C v.val) (subD : D⊆H)
    (localCover : ∀i∈H,∀j∈H,G.Adj i j → i∈D ∨ j∈D)
    (charge : 5*Aᶜ.card + 2*D.card ≤ 2*((∑v∈Aᶜ,readers C v.val)+internalExtra n C+emptySlots C+H.card)) :
    A.card+G.edgeSet.ncard+k≤C.size+1 := by
  classical
  have subH : H⊆Aᶜ := by rw [hH];exact Finset.filter_subset _ _
  apply weightedIndependent G A f C deg apart cover spec fan eval minimum (H\D) ((Finset.sdiff_subset).trans subH)
  · intro i hi j hj ed
    obtain ⟨ih,noI⟩:=Finset.mem_sdiff.mp hi
    obtain ⟨jh,noJ⟩:=Finset.mem_sdiff.mp hj
    exact (localCover i ih j jh ed).elim noI noJ
  · have eq:=Finset.card_sdiff_add_card_eq_card subD
    omega
end Socket8259


-- The absorbing-wire elimination lemma is from jerry22717, PR 77, with the original credits below.
namespace PEqualNP.Outside.L_meta_8259
namespace Absorb193

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The wire semantics and constant propagation below reuse the project’s
-- Shannon, Support and Elim helpers within the allowed dependency set.

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]


def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp


def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]


def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]


abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)


def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]


def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)


theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj


def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2


def reader (n h : ℕ) (p : Gate × ℕ) : Bool :=
  decide (h < n + p.2) && (normGate p.1).inputs.contains h

-- Every counted reader sees the fixed false wire and emits no gate.
theorem savings (n m h : ℕ) (gs : List Gate) (j : ℕ) (acc : List Stat × List Gate)
    (ok : ∀ g ∈ gs, Ok g) (hh : h < acc.1.length)
    (fixed : acc.1.getD h (.inl false) = .inl false) :
    (elim m (gs.map normGate) acc).2.length + (gs.zipIdx j).countP (reader n h)
      ≤ acc.2.length + gs.length := by
  induction gs generalizing acc j with
  | nil => simp [elim]
  | cons g gs ih =>
    let a := elimStep m acc (normGate g)
    have tail := ih (j+1) a (fun g hg => ok g (by simp [hg]))
      (by simp [a, elimStep]; omega)
      (by change (acc.1 ++ [_]).getD h _ = _; rw [List.getD_append _ _ _ _ hh, fixed])
    change (elim m (gs.map normGate) a).2.length + _ ≤ _
    rw [List.zipIdx_cons, List.countP_cons, List.length_cons]
    let r := simplify (normGate g).op (m + acc.2.length)
      ((normGate g).inputs.map fun i => acc.1.getD i (.inl false))
    have ha : a.2.length = acc.2.length + r.1.toList.length := List.length_append
    by_cases hit : reader n h (g,j) = true
    · have mem : h ∈ (normGate g).inputs := by simpa [reader] using (Bool.and_eq_true_iff.mp hit).2
      have ng := normGate_nok g (ok g (by simp))
      have zero : r.1 = none := simplify_count _ _ _ ng.1.1
        (by simpa using ng.1.2) (fun e => by simpa using ng.2 e)
        ⟨false, List.mem_map.mpr ⟨h, mem, fixed⟩⟩
      simp [zero] at ha
      simp [hit]; omega
    · have := toList_length_le r.1
      simp [hit]; omega

def seed (m h : ℕ) : List Stat :=
  List.ofFn fun i : Fin m => if i.val = h then .inl false else .inr i.val

theorem seed_inv (w : List Bool) (m h : ℕ) (hw : w.length = m)
    (hz : w.getD h false = false) : Inv m w w (seed m h, []) := by
  refine ⟨by simp [seed, hw], fun i => ?_⟩
  by_cases hi : i < m
  · by_cases e : i = h
    · subst i; simpa [seed, hi, Stat.Valid, Stat.val] using hz
    · simp [seed, hi, e, Stat.Valid, Stat.val, wiresFrom]
  · have : m ≤ i := by omega
    simpa [seed, hi, Stat.Valid, Stat.val] using (List.getD_eq_default w false (by omega : w.length ≤ i))

-- Reattach h to the residual output using a single final gate.
def finish (h : ℕ) : Stat → Gate
  | .inl true => ⟨.and, []⟩
  | .inl false => ⟨.or, [h]⟩
  | .inr j => ⟨.or, [h,j]⟩

theorem finish_ok (h : ℕ) (s : Stat) : Ok (finish h s) := by
  cases s with
  | inl b => cases b <;> simp [finish, Ok]
  | inr j => simp [finish, Ok]

theorem finish_eval (w : List Bool) (h : ℕ) (s : Stat) :
    (wiresFrom [finish h s] w).getD w.length false = (w.getD h false || s.val w) := by
  cases s with
  | inl b => cases b <;> simp [finish, wiresFrom, GateOp.eval, Stat.val]
  | inr j => simp [finish, wiresFrom, GateOp.eval, Stat.val]

end Absorb193

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Absorb193

theorem absorbing : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (h : ℕ), PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = true → PEqualNP.MetaComplexity.circuitFun n C x = true) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.circuitFun n D = PEqualNP.MetaComplexity.circuitFun n C ∧ D.size + C.gates.zipIdx.countP (fun p => decide (h < n + p.2) && (PEqualNP.CircuitLowerBounds.GateOp.casesOn (motive := fun _ => List ℕ) p.1.op p.1.inputs p.1.inputs (p.1.inputs.take 1) (fun _ => p.1.inputs) p.1.inputs).contains h) ≤ C.size + 1 := by
  intro n C h ok absorbs
  have form (g : Gate) : (GateOp.casesOn (motive := fun _ => List ℕ) g.op g.inputs g.inputs
      (g.inputs.take 1) (fun _ => g.inputs) g.inputs) = (normGate g).inputs := by
    cases g with | mk op ins => cases op <;> rfl
  simp_rw [form]
  change ∃ D, FanInTwo D ∧ circuitFun n D = circuitFun n C ∧
    D.size + C.gates.zipIdx.countP (reader n h) ≤ C.size + 1
  by_cases existsH : h < n + C.gates.length
  swap
  · refine ⟨C, ok, rfl, ?_⟩
    have z : C.gates.zipIdx.countP (reader n h) = 0 := by
      apply List.countP_eq_zero.mpr
      intro p hp
      have := List.snd_lt_of_mem_zipIdx hp
      simp [reader, show ¬h < n + p.2 by omega]
    omega
  let pre := C.gates.take (h+1-n)
  let rest := C.gates.drop (h+1-n)
  have splitG : pre ++ rest = C.gates := List.take_append_drop ..
  let m := n + pre.length
  have hpLen : pre.length = min (h+1-n) C.gates.length := List.length_take ..
  have hm : h < m := by dsimp [m]; omega
  let init : List Stat × List Gate := (seed m h, [])
  let pass := elim m (rest.map normGate) init
  let s := pass.1.getD C.output (.inl false)
  let D : Circuit := ⟨(pre ++ pass.2) ++ [finish h s], m + pass.2.length⟩
  have preOk (g) (hg : g ∈ pre) : Ok g := ok g (splitG ▸ List.mem_append_left _ hg)
  have restOk (g) (hg : g ∈ rest) : Ok g := ok g (splitG ▸ List.mem_append_right _ hg)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ (pre ++ pass.2) ++ [finish h s] at hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hp | hr) | rfl)
    · exact preOk g hp
    · exact elim_ok m _ init (by simp [init]) g hr
    · exact finish_ok h s
  · funext x
    let y := List.ofFn x
    let w := wiresFrom pre y
    let v := wiresFrom pass.2 w
    have lw : w.length = m := by simp [w, y, length_wiresFrom, m]
    have lv : v.length = m + pass.2.length := by simp [v, length_wiresFrom, lw]
    have hh : h < w.length := lw ▸ hm
    have old : C.wires y = wiresFrom rest w := by rw [wires_eq, ← splitG, wiresFrom_append]
    have origH : (C.wires y).getD h false = w.getD h false := by rw [old, getD_wiresFrom _ _ _ hh]
    have out : circuitFun n D x = (w.getD h false || s.val v) := by
      change (wiresFrom ((pre ++ pass.2) ++ [finish h s]) y).getD (m + pass.2.length) false = _
      rw [wiresFrom_append, wiresFrom_append]
      change (wiresFrom [finish h s] v).getD _ false = _
      rw [← lv, finish_eval, getD_wiresFrom _ _ _ hh]
    rw [out]
    cases hc : w.getD h false with
    | true => simpa using (absorbs x (origH.trans hc)).symm
    | false =>
      have hi := inv_elim m w lw (rest.map normGate) w init
        (by intro g hg; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
            exact (normGate_nok _ (restOk _ hg')).1)
        (seed_inv w m h lw hc)
      have eq := (hi.2 C.output).2
      rw [wiresFrom_norm, ← old] at eq
      simpa [s, v, pass, circuitFun, Circuit.eval, y] using eq
  · have zero : pre.zipIdx.countP (reader n h) = 0 := by
      apply List.countP_eq_zero.mpr
      intro p hp
      have := List.snd_lt_of_mem_zipIdx hp
      simp [reader, show ¬ h < n + p.2 by omega]
    have save := savings n m h rest pre.length init restOk
      (by simpa [init, seed] using hm) (by simp [init, seed, hm])
    change pass.2.length + _ ≤ [].length + rest.length at save
    change ((pre ++ pass.2) ++ [finish h s]).length + _ ≤ C.gates.length + 1
    rw [← splitG, List.zipIdx_append, List.countP_append, zero]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at *
    omega
namespace Sole
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def pins (g : Gate) := g.inputs.take (bif g.op.eval [false] then 1 else 2)
def reads (v : Nat) (g : Gate) := (pins g).contains v
def mark {n : Nat} (S : Finset (Fin n)) (v : Fin n) := decide (v ∈ S)
def atBank (g : Gate) (z : List Bool) := g.op.eval (g.inputs.map fun k => z.getD k false)

lemma read_only {v : Nat} {gs : List Gate} {a b : Gate}
    (le : (gs.filter (reads v)).length ≤ 1) (ha : a ∈ gs.filter (reads v))
    (hb : b ∈ gs) (read : v ∈ pins b) : b = a := by
  have both : b ∈ gs.filter (reads v) := List.mem_filter.mpr ⟨hb,List.contains_iff_mem.mpr read⟩
  generalize gs.filter (reads v) = ls at le ha both
  cases ls with
  | nil => simp at ha
  | cons c t =>
    have e : t = [] := by simpa using le
    subst t
    simpa using (List.mem_singleton.mp both).trans (List.mem_singleton.mp ha).symm

lemma raw {n} (x : Fin n → Bool) (tail : List Bool) (i : Fin n) :
    (List.ofFn x ++ tail).getD i.val false = x i := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,i.isLt]

lemma same_pin {n} (x y : Fin n → Bool) (tail : List Bool) (i : Nat)
    (h : ∀ j : Fin n, i=j.val → x j=y j) :
    (List.ofFn x ++ tail).getD i false = (List.ofFn y ++ tail).getD i false := by
  by_cases b : i<n
  · let j : Fin n := ⟨i,b⟩
    exact (raw x tail j).trans ((h j rfl).trans (raw y tail j).symm)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append,b]

lemma eval_from_pins (g : Gate) (z w : List Bool)
    (fan : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (agree : ∀ i ∈ pins g, z.getD i false = w.getD i false) : atBank g z = atBank g w := by
  obtain ⟨op,ins⟩ := g
  rcases fan with ⟨opok,arity⟩
  change op = .and ∨ op = .or ∨ op = .not at opok
  change ins.length ≤ 2 at arity
  rcases opok with rfl|rfl|rfl <;> cases ins with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil =>
      have ha := agree a (by simp [pins,GateOp.eval])
      simp [atBank,GateOp.eval,List.getD_eq_getElem?_getD] at ha ⊢ <;> simp [ha]
    | cons b t =>
      have empty : t=[] := by simpa using arity
      subst t
      have ha := agree a (by simp [pins,GateOp.eval])
      simp [atBank,GateOp.eval,List.getD_eq_getElem?_getD] at ha ⊢
      rw [ha]
      all_goals
        have hb := agree b (by simp [pins,GateOp.eval])
        simp only [List.getD_eq_getElem?_getD] at hb
        rw [hb]

lemma parallel_wires {n} (x y : Fin n → Bool) (gs : List Gate)
    (step : ∀ g ∈ gs, ∀ rest, atBank g (List.ofFn x ++ rest) = atBank g (List.ofFn y ++ rest))
    (t : List Bool) : ∃ suffix, (Circuit.mk gs 0).wires (List.ofFn x ++ t) = List.ofFn x ++ suffix ∧
      (Circuit.mk gs 0).wires (List.ofFn y ++ t) = List.ofFn y ++ suffix := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    have eq := step g (by simp) t
    obtain ⟨s,hx,hy⟩ := ih (fun a ha => step a (List.mem_cons_of_mem _ ha)) (t++[atBank g (List.ofFn x ++ t)])
    refine ⟨s,?_,?_⟩
    · change (Circuit.mk gs 0).wires ((List.ofFn x ++ t) ++ [atBank g _]) = _
      simpa only [List.append_assoc] using hx
    · change (Circuit.mk gs 0).wires ((List.ofFn y ++ t) ++ [atBank g _]) = _
      rw [←eq]
      simpa only [List.append_assoc] using hy

lemma lockstep {n} (C : Circuit) (fan : FanInTwo C) (g : Gate) (x y : Fin n → Bool)
    (out : n ≤ C.output)
    (reader : ∀ i : Fin n, x i ≠ y i → ∀ q ∈ C.gates, i.val ∈ pins q → q = g)
    (agree : ∀ tail, atBank g (List.ofFn x ++ tail) = atBank g (List.ofFn y ++ tail)) :
    C.eval (List.ofFn x) = C.eval (List.ofFn y) := by
  have step (q) (mem : q ∈ C.gates) (tail) :
      atBank q (List.ofFn x ++ tail)=atBank q (List.ofFn y ++ tail) := by
    by_cases eq : q=g
    · exact eq ▸ agree tail
    apply eval_from_pins _ _ _ (fan _ mem)
    intro i hi
    apply same_pin
    rintro j rfl
    by_contra different
    exact eq (reader j different q mem hi)
  obtain ⟨s,hx,hy⟩ := parallel_wires x y _ step []
  simp only [List.append_nil] at hx hy
  change ((Circuit.mk C.gates 0).wires (List.ofFn x)).getD _ false =
    ((Circuit.mk C.gates 0).wires (List.ofFn y)).getD _ false
  rw [hx,hy]
  exact same_pin x y s C.output (fun j h => by have := j.isLt; omega)

section Geometry
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)}
def girthFive (G : SimpleGraph (Fin n)) := ∀ u (p : G.Walk u u), p.IsCycle → 5 ≤ p.length

lemma triangle (h : girthFive G) {u v w : Fin n} (uv : G.Adj u v) (vw : G.Adj v w)
    (wu : G.Adj w u) : False := by
  let p := Walk.cons uv (Walk.cons vw (Walk.cons wu Walk.nil))
  have hp : p.IsCycle := by
    unfold p
    rw [Walk.cons_isCycle_iff]
    have a := uv.ne
    have b := vw.ne
    have c := wu.ne
    constructor <;> simp [Walk.cons_isPath_iff,Sym2.eq_iff,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]
  have bound := h u p hp
  simp [p] at bound

lemma square (h : girthFive G) {u a w b : Fin n} (ua : G.Adj u a) (aw : G.Adj a w)
    (wb : G.Adj w b) (bu : G.Adj b u) (uw : u ≠ w) (ab : a ≠ b) : False := by
  let p := Walk.cons ua (Walk.cons aw (Walk.cons wb (Walk.cons bu Walk.nil)))
  have hp : p.IsCycle := by
    unfold p
    rw [Walk.cons_isCycle_iff]
    have h1 := ua.ne
    have h2 := aw.ne
    have h3 := wb.ne
    have h4 := bu.ne
    constructor <;> simp [Walk.cons_isPath_iff,Sym2.eq_iff,h1,h2,h3,h4,uw,ab,
      Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm uw,Ne.symm ab]
  have bound := h u p hp
  simp [p] at bound

lemma private_neighbor (h : girthFive G) {u w a b : Fin n} (uw : u ≠ w)
    (ua : G.Adj u a) (ub : G.Adj u b) (ab : a ≠ b) :
    ∃ r, G.Adj u r ∧ r ≠ w ∧ ¬ G.Adj w r := by
  by_cases aw : a = w
  · subst w
    exact ⟨b,ub,ab.symm,fun e => triangle h ua e ub.symm⟩
  by_cases bw : b = w
  · subst w
    exact ⟨a,ua,aw,fun e => triangle h ub e ua.symm⟩
  by_cases wa : G.Adj w a
  · exact ⟨b,ub,bw,fun e => square h ua wa.symm e ub.symm uw ab⟩
  · exact ⟨a,ua,aw,wa⟩
end Geometry
open SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))

lemma mark_true (S : Finset (Fin n)) :
    graphFun G A (mark S) = true ↔
      (∃ i ∈ A, i ∈ S) ∨ (∃ i j, G.Adj i j ∧ i ∈ S ∧ j ∈ S) := by
  simp [graphFun,mark]

lemma off_pair (a b : Fin n) (ao : a ∉ A) (bo : b ∉ A) (ab : ¬G.Adj a b) :
    graphFun G A (mark {a,b}) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (mark_true G A _).mp yes with ⟨i,hi,mem⟩|⟨i,j,adj,hi,hj⟩
  · rcases Finset.mem_insert.mp mem with rfl|e
    · exact ao hi
    · exact bo (Finset.mem_singleton.mp e ▸ hi)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      first | exact adj.ne rfl | exact ab adj | exact ab adj.symm

lemma off_one (a : Fin n) (ao : a ∉ A) : graphFun G A (mark {a}) = false := by
  simpa using off_pair G A a a ao ao (G.loopless.irrefl a)

lemma on_edge {a b : Fin n} (ab : G.Adj a b) (S : Finset (Fin n)) (aS : a∈S) (bS : b∈S) :
    graphFun G A (mark S) = true :=
  (mark_true G A S).mpr (Or.inr ⟨a,b,ab,aS,bS⟩)

lemma inserts_differ (S : Finset (Fin n)) (u i : Fin n)
    (diff : mark S i ≠ mark (insert u S) i) : i = u := by
  by_contra ne
  exact diff (by simp [mark,ne])

lemma not_raw_output (C : Circuit) (out : circuitFun n C = graphFun G A)
    (apart : ∀ i j, G.Adj i j → i ∉ A) (edge : ∃ i j, G.Adj i j) :
    n ≤ C.output := by
  by_contra! small
  let k : Fin n := ⟨C.output,small⟩
  have projected (x : Fin n → Bool) : graphFun G A x = x k := by
    rw [←out]
    change ((Absorb193.wiresFrom C.gates (List.ofFn x)).getD k.val false) = _
    rw [Absorb193.getD_wiresFrom _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD]
  by_cases hk : k ∈ A
  · obtain ⟨a,b,adj⟩ := edge
    have ak : k ≠ a := fun e => apart a b adj (e ▸ hk)
    have bk : k ≠ b := fun e => apart b a adj.symm (e ▸ hk)
    have yes := on_edge G A adj {a,b} (by simp) (by simp)
    rw [projected] at yes
    simp [mark,ak,bk] at yes
  · have no := off_one G A k hk
    rw [projected] at no
    simp [mark] at no

lemma two_neighbors (u : Fin n) (degree : (G.neighborSet u).ncard = 3) :
    ∃ a b, G.Adj u a ∧ G.Adj u b ∧ a ≠ b := by
  have more : 1 < (G.neighborFinset u).card := by
    change 1 < (G.neighborSet u).toFinset.card
    rw [← Set.ncard_eq_toFinset_card']
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp more
  exact ⟨a,b,(G.mem_neighborFinset _ _).mp ha,(G.mem_neighborFinset _ _).mp hb,ab⟩


lemma count_read {n} (i : Fin n) (gs : List Gate) (fan : ∀ g ∈ gs,
    g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) (k : Nat) :
    (gs.zipIdx k).countP (Absorb193.reader n i.val) = (gs.filter (reads i.val)).length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨op,len⟩ := fan g (by simp)
    have same : Absorb193.reader n i.val (g,k) = reads i.val g := by
      have lt : i.val < n+k := by have := i.isLt; omega
      obtain ⟨o,l⟩ := g
      change o = .and ∨ o = .or ∨ o = .not at op
      change l.length ≤ 2 at len
      rcases op with rfl|rfl|rfl <;> simp [Absorb193.reader,Absorb193.normGate,reads,pins,GateOp.eval,lt,List.take_of_length_le len]
    rw [List.zipIdx_cons,List.countP_cons, same]
    have tail := ih (fun z hz => fan z (List.mem_cons_of_mem _ hz)) (k+1)
    rw [tail]
    by_cases on : reads i.val g = true <;> simp [on,List.filter_cons]

lemma absorbing_reads (C : Circuit) (minimal : IsMinimalCircuit n C)
    (correct : circuitFun n C = graphFun G A) (v : Fin n) (mem : v ∈ A) :
    (C.gates.filter (reads v.val)).length ≤ 1 := by
  have fixed (x : Fin n → Bool) (on : (C.wires (List.ofFn x)).getD v.val false = true) :
      circuitFun n C x = true := by
    change (Absorb193.wiresFrom C.gates (List.ofFn x)).getD v.val false = true at on
    rw [Absorb193.getD_wiresFrom _ _ _ (by simp)] at on
    have xv : x v = true := by simpa [List.getD_eq_getElem?_getD] using on
    rw [correct]
    simp only [graphFun,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inl ⟨v,mem,xv⟩
  obtain ⟨D,fan,eq,bound⟩ := absorbing n C v.val minimal.1 fixed
  have smaller := minimal.2 D fan eq
  have count : (C.gates.zipIdx.countP (Absorb193.reader n v.val)) =
      (C.gates.filter (reads v.val)).length := count_read v _ minimal.1 0
  have equal_reader (p : Gate × Nat) :
      (decide (v.val < n+p.2) && (GateOp.casesOn (motive := fun _ => List Nat) p.1.op
        p.1.inputs p.1.inputs (p.1.inputs.take 1) (fun _ => p.1.inputs) p.1.inputs).contains v.val)
        = Absorb193.reader n v.val p := by
    rcases p with ⟨⟨o,ins⟩,j⟩
    cases o <;> rfl
  simp_rw [equal_reader] at bound
  change D.size + C.gates.zipIdx.countP (Absorb193.reader n v.val) ≤ C.size + 1 at bound
  rw [count] at bound
  omega


lemma pair_eval (u v : Fin n) (g : Gate) (ord : g.inputs.Perm [u.val,v.val]) (join : Bool)
    (op : g.op = if join then .or else .and) (x : Fin n → Bool) (t : List Bool) :
    atBank g (List.ofFn x ++ t) = if join then x u || x v else x u && x v := by
  rcases List.perm_pair.mp ord with e|e <;> cases join <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] at op ⊢ <;>
    simp only [atBank,e,op,List.map_cons,List.map_nil,raw,GateOp.eval] <;>
    simp [Bool.and_comm,Bool.or_comm]

lemma main (C : Circuit) (u : Fin n) (uout : u ∉ A)
    (degree : (G.neighborSet u).ncard = 3)
    (girth : ∀ i (p : G.Walk i i), p.IsCycle → 7 ≤ p.length)
    (apart : ∀ i j, G.Adj i j → i ∉ A) (edge : ∃ i j, G.Adj i j)
    (small : IsMinimalCircuit n C) (correct : circuitFun n C = graphFun G A)
    (few : (C.gates.filter (reads u.val)).length ≤ 1) (g : Gate)
    (mem : g ∈ C.gates.filter (reads u.val)) (v : Fin n) (vu : v≠u)
    (ord : g.inputs.Perm [u.val,v.val]) : g.op ≠ .and ∧ g.op ≠ .or := by
  have out := not_raw_output G A C correct apart edge
  obtain ⟨a,b,ua,ub,ab⟩ := two_neighbors G u degree
  have short : girthFive G := fun i p hp => le_trans (by decide : 5 ≤ 7) (girth i p hp)
  obtain ⟨r,ur,rv,vr⟩ := private_neighbor short vu.symm ua ub ab
  have ur' := ur.ne
  have rout : r ∉ A := apart _ _ ur.symm
  have deny (x y : Fin n → Bool) (readers :
      ∀ i : Fin n, x i ≠ y i → ∀ q ∈ C.gates, i.val ∈ pins q → q=g)
      (same : ∀ t, atBank g (List.ofFn x ++ t) = atBank g (List.ofFn y ++ t))
      (changeVal : graphFun G A x ≠ graphFun G A y) : False := by
    have eq := lockstep C small.1 g x y out readers same
    change circuitFun n C x = circuitFun n C y at eq
    rw [correct] at eq
    exact changeVal eq
  have only_u (S : Finset (Fin n)) (i : Fin n) (diff : mark S i ≠ mark (insert u S) i) :
      ∀ q ∈ C.gates, i.val ∈ pins q → q=g := by
    obtain rfl := inserts_differ S u i diff
    exact fun q h r => read_only few mem h r
  constructor
  · intro op
    refine deny (mark {r}) (mark (insert u {r})) (only_u _) ?_ ?_
    · intro t
      rw [pair_eval u v g ord false op, pair_eval u v g ord false op]
      simp [mark,rv.symm,vu]
    · rw [off_one G A r rout,on_edge G A ur _ (by simp) (by simp)]
      decide
  · intro op
    by_cases va : v∈A
    · have vg : v.val ∈ pins g := by
        rcases List.perm_pair.mp ord with e|e <;> simp [pins,op,e,GateOp.eval]
      have vm : g ∈ C.gates.filter (reads v.val) :=
        List.mem_filter.mpr ⟨(List.mem_filter.mp mem).1,List.contains_iff_mem.mpr vg⟩
      have vf := absorbing_reads G A C small correct v va
      refine deny (mark {u}) (mark {v}) ?_ ?_ ?_
      · intro i diff q h r
        by_cases iu : i=u
        · subst i; exact read_only few mem h r
        by_cases iv : i=v
        · subst i; exact read_only vf vm h r
        exact False.elim (diff (by simp [mark,iu,iv]))
      · intro t
        rw [pair_eval u v g ord true op,pair_eval u v g ord true op]
        simp [mark]
      · have on := (mark_true G A {v}).mpr (Or.inl ⟨v,va,by simp⟩)
        rw [off_one G A u uout,on]; decide
    · refine deny (mark {v,r}) (mark (insert u {v,r})) (only_u _) ?_ ?_
      · intro t
        rw [pair_eval u v g ord true op,pair_eval u v g ord true op]
        simp [mark]
      · rw [off_pair G A v r va rout vr,on_edge G A ur _ (by simp) (by simp)]
        decide



/-- A sole effective ordinary input and any distinct raw vertex cannot enter the same
normalized gate in a signed optimum, even when the second vertex is marked. -/
theorem noCommon (C : Circuit) (u : Fin n) (uo : u∉A)
    (degree : (G.neighborSet u).ncard = 3)
    (girth : ∀ i (p : G.Walk i i), p.IsCycle → 7 ≤ p.length)
    (apart : ∀ i j, G.Adj i j → i ∉ A) (edge : ∃ i j, G.Adj i j)
    (small : IsMinimalCircuit n C) (correct : circuitFun n C = graphFun G A)
    (few : (C.gates.filter (reads u.val)).length ≤ 1) :
    ∀ g ∈ C.gates, ∀ v : Fin n, v ≠ u → u.val ∈ pins g → v.val ∉ pins g := by
  intro g hg v vu h1 h2
  have hne : v.val≠u.val := fun h => vu (Fin.ext h)
  have fin := small.1 g hg
  have mem : g ∈ C.gates.filter (reads u.val) :=
    List.mem_filter.mpr ⟨hg,List.contains_iff_mem.mpr h1⟩
  have deny := main G A C u uo degree girth apart edge small correct few g mem v vu
  obtain ⟨o,l⟩ := g
  change (o = .and ∨ o = .or ∨ o = .not) ∧ l.length ≤ 2 at fin
  rcases fin with ⟨ops,len⟩
  rcases ops with rfl|rfl|rfl
  · apply (deny ?_).1 rfl
    change l.Perm [u.val,v.val]
    simp [pins,GateOp.eval,List.take_of_length_le len] at h1 h2
    rcases l with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp_all [List.perm_pair] <;> grind
  · apply (deny ?_).2 rfl
    change l.Perm [u.val,v.val]
    simp [pins,GateOp.eval,List.take_of_length_le len] at h1 h2
    rcases l with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp_all [List.perm_pair] <;> grind
  · rcases l with _|⟨a,l⟩ <;> simp_all [pins,GateOp.eval]

end Sole
end PEqualNP.Outside.L_meta_8259
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
/-- Equal computed wire banks at the cut force equal final results when no gate
after the cut has a raw read of the changing input. -/
theorem observed {n : Nat} (u : Fin n) (C : Circuit) (fan : FanInTwo C)
    (before after : List Gate) (q : Gate) (layout : C.gates = before ++ q :: after)
    (quiet : ∀ g ∈ before ++ after, u.val ∉ pins g)
    (out : n ≤ C.output) (x y : Fin n → Bool) (diff : ∀ i, x i ≠ y i → i = u)
    (changes : circuitFun n C x ≠ circuitFun n C y) :
    atBank q (Absorb193.wiresFrom before (List.ofFn x)) ≠
      atBank q (Absorb193.wiresFrom before (List.ofFn y)) := by
  intro same
  have step (g : Gate) (mem : g ∈ before ++ after) (tail : List Bool) :
      atBank g (List.ofFn x ++ tail) = atBank g (List.ofFn y ++ tail) := by
    have inC : g ∈ C.gates := by
      rw [layout]
      rcases List.mem_append.mp mem with h|h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    apply eval_from_pins _ _ _ (fan _ inC)
    intro i hi
    apply same_pin
    rintro j rfl
    by_contra bad
    exact quiet g mem (diff j bad ▸ hi)
  obtain ⟨t,tx,ty⟩ := parallel_wires x y before
    (fun g hg => step g (List.mem_append_left _ hg)) []
  simp only [List.append_nil] at tx ty
  change Absorb193.wiresFrom before (List.ofFn x) = _ at tx
  change Absorb193.wiresFrom before (List.ofFn y) = _ at ty
  rw [tx,ty] at same
  let a := atBank q (List.ofFn x ++ t)
  obtain ⟨s,sx,sy⟩ := parallel_wires x y after
    (fun g hg => step g (List.mem_append_right _ hg)) (t ++ [a])
  change Absorb193.wiresFrom after _ = _ at sx sy
  apply changes
  change (Absorb193.wiresFrom C.gates (List.ofFn x)).getD C.output false =
    (Absorb193.wiresFrom C.gates (List.ofFn y)).getD C.output false
  rw [layout,Absorb193.wiresFrom_append,Absorb193.wiresFrom_append,tx,ty]
  change (Absorb193.wiresFrom after ((List.ofFn x ++ t) ++ [atBank q (List.ofFn x ++ t)])).getD _ _ =
    (Absorb193.wiresFrom after ((List.ofFn y ++ t) ++ [atBank q (List.ofFn y ++ t)])).getD _ _
  rw [←same]
  simp only [List.append_assoc]
  rw [sx,sy]
  exact same_pin x y s C.output (fun i h => by have := i.isLt; omega)

end PEqualNP.Outside.L_meta_8259.Sole
namespace PEqualNP.Outside.L_meta_8259.Sole
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
lemma ordinaryRead {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (C : Circuit)
    (u : Fin n) (degree : (G.neighborSet u).ncard=3)
    (apart : ∀i j,G.Adj i j → i∉A) (edge : ∃i j,G.Adj i j)
    (fan : FanInTwo C) (correct : circuitFun n C=graphFun G A) :
    1≤CubicReaderCount.readers C u.val := by
  obtain ⟨v,_,adj,_,_⟩:=two_neighbors G u degree
  let x := mark ({v} : Finset (Fin n))
  let y := mark ({u,v} : Finset (Fin n))
  have no := off_one G A v (apart _ _ adj.symm)
  have yes := on_edge G A adj {u,v} (by simp) (by simp)
  have dif (j : Fin n) (d : x j≠y j) : j=u := by
    by_contra ne;exact d (by simp [x,y,mark,ne])
  have out:=not_raw_output G A C correct apart edge
  by_contra! none
  have empty : C.gates.filter (reads u.val)=[] := List.length_eq_zero_iff.mp
    (show (C.gates.filter (reads u.val)).length=0 by change CubicReaderCount.readers C u.val=0;omega)
  have step (g : Gate) (mem : g∈C.gates) (r : List Bool) :
      atBank g (List.ofFn x++r)=atBank g (List.ofFn y++r) := by
    apply eval_from_pins _ _ _ (fan g mem)
    intro i hi
    apply same_pin
    rintro j rfl
    by_contra ne
    have read : reads u.val g=true := List.contains_iff_mem.mpr (dif j ne ▸ hi)
    have h:= List.mem_filter.mpr ⟨mem,read⟩
    rw [empty] at h
    contradiction
  obtain ⟨r,hx,hy⟩:=parallel_wires x y C.gates step []
  simp only [List.append_nil] at hx hy
  have eq : circuitFun n C x=circuitFun n C y := by
    change ((Circuit.mk C.gates 0).wires (List.ofFn x)).getD _ false =
      ((Circuit.mk C.gates 0).wires (List.ofFn y)).getD _ false
    rw [hx,hy]
    exact same_pin _ _ r C.output (fun j h=>by have := j.isLt;omega)
  change graphFun G A x=false at no
  change graphFun G A y=true at yes
  rw [correct,no,yes] at eq
  contradiction

theorem physicalByColor {n k} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (f : (Fin n→Bool)→Bool) (C : Circuit) (col : Fin n→Bool)
    (deg : ∀v∉A,(G.neighborSet v).ncard=3) (apart : ∀i j,G.Adj i j → i∉A) (edge : ∃i j,G.Adj i j)
    (cover : ∀ T : Finset (Fin n),(∀i j,G.Adj i j → i∈T ∨ j∈T) → k≤T.card)
    (spec : ∀ x,f x=true ↔ (∃a∈A,x a=true) ∨ ∃u v,G.Adj u v ∧ x u=true ∧ x v=true)
    (fan : FanInTwo C) (eval : circuitFun n C=f)
    (minimum : ∀m, HasCircuitSize n f m → C.size≤m)
    (ports : ∀i j : Fin n,G.Adj i j → CubicReaderCount.readers C i.val=1 → 3≤CubicReaderCount.readers C j.val)
    (colors : ∀i j : Fin n,G.Adj i j → CubicReaderCount.readers C i.val=2 → CubicReaderCount.readers C j.val=2 → col i≠col j) :
    A.card+G.edgeSet.ncard+k≤C.size+1 := by
  classical
  have correct : f=graphFun G A := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [spec x]
    simp [graphFun]
  exact Socket8259.physical G A f C col deg apart cover spec fan eval minimum
    (fun v hv=>ordinaryRead G A C v (deg _ (Finset.mem_compl.mp hv)) apart edge fan (eval.trans correct)) ports colors
end PEqualNP.Outside.L_meta_8259.Sole
