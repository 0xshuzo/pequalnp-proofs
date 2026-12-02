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
