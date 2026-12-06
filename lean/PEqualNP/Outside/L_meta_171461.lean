import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171461

open PEqualNP.CircuitLowerBounds

private abbrev Bits (n : ℕ) := Fin n → Bool
private abbrev Sub (n : ℕ) := Finset (Fin n)

private def bits {n : ℕ} (s : Sub n) : Bits n := fun i => decide (i ∈ s)
private def supp {n : ℕ} (x : Bits n) : Sub n := Finset.univ.filter (fun i => x i = true)

private theorem mem_supp {n : ℕ} {x : Bits n} {i : Fin n} : i ∈ supp x ↔ x i = true := by
  simp [supp]

private theorem supp_bits {n : ℕ} (s : Sub n) : supp (bits s) = s := by
  ext
  simp [mem_supp, bits]

private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Bits n} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def ask (m : ℕ) (g : Gate) (l : List Bool) : Bits m :=
  fun i => l.getD (g.inputs.getD i.val 0) false

private def usual (g : Gate) (l : List Bool) :=
  g.op.eval (g.inputs.map (fun i => l.getD i false))

private theorem usualMono {g : Gate} (hg : g.op = .and ∨ g.op = .or)
    {l r : List Bool} (h : List.Forall₂ (· ≤ ·) l r) : usual g l ≤ usual g r := by
  apply Bool.le_iff_imp.mpr
  rcases hg with ha | ho
  · simp [usual, ha, GateOp.eval, List.all_eq_true]
    intro hall i hi
    exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
  · simp [usual, ho, GateOp.eval, List.any_eq_true]
    intro i hi hv
    exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

private abbrev Rule := ℕ → Gate → List Bool → Bool

private def run {n : ℕ} (C : Circuit) (F : Rule) (x : Bits n) (k : ℕ) :=
  (C.gates.take k).foldl (fun l g => l ++ [F (l.length - n) g l]) (List.ofFn x)

private theorem run_len {n : ℕ} (C : Circuit) (F : Rule) (x : Bits n) {k : ℕ}
    (hk : k ≤ C.gates.length) : (run C F x k).length = n + k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have h : k < C.gates.length := hk
    unfold run
    rw [List.take_succ_eq_append_getElem h, List.foldl_append]
    change (_ ++ [_]).length = n + (k+1)
    rw [List.length_append]
    change (run C F x k).length + 1 = _
    rw [ih h.le]
    omega

private theorem run_step {n : ℕ} (C : Circuit) (F : Rule) (x : Bits n) {k : ℕ}
    (hk : k < C.gates.length) :
    run C F x (k+1) = run C F x k ++ [F k C.gates[k] (run C F x k)] := by
  have h := run_len C F x hk.le
  unfold run at *
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, h, Nat.add_sub_cancel_left]

private theorem reversal {n : ℕ} (C : Circuit) (F G : Rule) {x y : Bits n}
    (hxy : ∀ i, x i ≤ y i)
    (hl : (run C F x C.gates.length).getD C.output false = true)
    (hr : (run C G y C.gates.length).getD C.output false = false) :
    ∃ (k : ℕ) (hk : k < C.gates.length),
      List.Forall₂ (· ≤ ·) (run C F x k) (run C G y k) ∧
      F k C.gates[k] (run C F x k) = true ∧ G k C.gates[k] (run C G y k) = false := by
  by_contra! h
  have good (k : ℕ) (hk : k ≤ C.gates.length) :
      List.Forall₂ (· ≤ ·) (run C F x k) (run C G y k) := by
    induction k with
    | zero => simpa [run] using inputs hxy
    | succ k ih =>
      have lt : k < C.gates.length := hk
      have rel := ih lt.le
      rw [run_step C F x lt, run_step C G y lt]
      apply List.rel_append rel (.cons (Bool.le_iff_imp.mpr ?_) .nil)
      intro ht
      simpa using h k lt rel ht
  have bad := lookup (good _ le_rfl) C.output
  rw [hl, hr] at bad
  contradiction

private def level (n a : ℕ) : Finset (Sub n) := Finset.univ.powersetCard a

private theorem mem_level {n a : ℕ} {s : Sub n} : s ∈ level n a ↔ s.card = a := by
  simp [level]

private theorem level_size (n a : ℕ) : (level n a).card = n.choose a := by
  simp [level]

private theorem downCount {n : ℕ} (s : Sub n) (a : ℕ) :
    ((level n a).filter (fun t => t ⊆ s)).card = s.card.choose a := by
  rw [← Finset.card_powersetCard]
  congr 1
  ext t
  simp [mem_level, Finset.mem_powersetCard, and_comm]

private theorem upCount {n : ℕ} (s : Sub n) {b : ℕ} (hb : b ≤ n) :
    ((level n b).filter (fun t => s ⊆ t)).card = (n-s.card).choose (n-b) := by
  rw [← show sᶜ.card = n-s.card by simp [Finset.card_compl], ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_powersetCard.mpr ⟨compl_le_compl h, by simp [Finset.card_compl, mem_level.mp ht]⟩
  · intro t ht
    obtain ⟨ht, h⟩ := Finset.mem_powersetCard.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨mem_level.mpr ?_, ?_⟩
    · simp [Finset.card_compl, h, Nat.sub_sub_self hb]
    · simpa using compl_le_compl ht
  · intros; exact compl_compl _
  · intros; exact compl_compl _

private noncomputable def countPairs {n : ℕ} (a b : ℕ) (P : Sub n → Sub n → Prop) : ℕ := by
  classical
  exact ∑ s ∈ level n a, ∑ t ∈ level n b, if P s t then (1 : ℕ) else 0

private theorem sumInd {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ S, @ite ℕ (p i) (Classical.propDecidable _) 1 0) = (S.filter p).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

private theorem totalPairs {n a b : ℕ} (hb : b ≤ n) :
    countPairs (n := n) a b (· ⊆ ·) = n.choose a * (n-a).choose (n-b) ∧
    countPairs (n := n) a b (· ⊆ ·) = n.choose b * b.choose a := by
  classical
  unfold countPairs
  constructor
  · calc
      _ = ∑ s ∈ level n a, (n-a).choose (n-b) := Finset.sum_congr rfl fun s hs => by
        rw [sumInd (level n b) (fun t => s ⊆ t), upCount s hb, mem_level.mp hs]
      _ = _ := by simp [level_size]
  · rw [Finset.sum_comm]
    calc
      _ = ∑ _s ∈ level n b, b.choose a := Finset.sum_congr rfl fun s hs => by
        rw [sumInd (level n a) (fun t => t ⊆ s), downCount, mem_level.mp hs]
      _ = _ := by simp [level_size]

private theorem countCover {n a b u v : ℕ} (hb : b ≤ n)
    (P : Sub n → Sub n → Prop) (K J : Sub n → Finset ℕ)
    (L H : Sub n → ℕ → Sub n) (cl ch : ℕ)
    (kl : ∀ s ∈ level n a, (K s).card ≤ cl) (kh : ∀ t ∈ level n b, (J t).card ≤ ch)
    (cover : ∀ s ∈ level n a, ∀ t ∈ level n b, P s t →
      (∃ k ∈ K s, u ≤ (L s k).card ∧ L s k ⊆ t) ∨
      (∃ k ∈ J t, (H t k).card ≤ v ∧ s ⊆ H t k)) :
    countPairs a b P ≤ n.choose a * (cl * (n-u).choose (n-b)) +
      n.choose b * (ch * v.choose a) := by
  classical
  let A (s t : Sub n) := ∃ k ∈ K s, u ≤ (L s k).card ∧ L s k ⊆ t
  let B (s t : Sub n) := ∃ k ∈ J t, (H t k).card ≤ v ∧ s ⊆ H t k
  have unionBd : countPairs a b P ≤ countPairs a b A + countPairs a b B := by
    unfold countPairs
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    by_cases hp : P s t
    · rcases cover s hs t ht hp with h | h
      · simp [hp, show A s t from h]
      · simp [hp, show B s t from h]
    · simp [hp]
  apply unionBd.trans (Nat.add_le_add ?_ ?_)
  · unfold countPairs
    rw [← level_size n a, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s hs
    rw [sumInd (level n b) (A s)]
    let fam (k : ℕ) := if u ≤ (L s k).card then (level n b).filter (fun t => L s k ⊆ t) else ∅
    have sub : (level n b).filter (A s) ⊆ (K s).biUnion fam := by
      intro t ht
      obtain ⟨ht, k, hk, hc, hst⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_biUnion.mpr ⟨k, hk, by simp [fam, hc, ht, hst]⟩
    apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _k ∈ K s, (n-u).choose (n-b) := Finset.sum_le_sum fun k _ => by
        by_cases h : u ≤ (L s k).card
        · simpa [fam, h, upCount _ hb] using Nat.choose_le_choose (n-b) (Nat.sub_le_sub_left h n)
        · simp [fam,h]
      _ ≤ _ := by simpa using Nat.mul_le_mul_right ((n-u).choose (n-b)) (kl s hs)
  · unfold countPairs
    rw [Finset.sum_comm]
    rw [← level_size n b, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro t ht
    rw [sumInd (level n a) (fun s => B s t)]
    let fam (k : ℕ) := if (H t k).card ≤ v then (level n a).filter (fun s => s ⊆ H t k) else ∅
    have sub : (level n a).filter (fun s => B s t) ⊆ (J t).biUnion fam := by
      intro s hs
      obtain ⟨hs, k, hk, hc, hst⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨k, hk, by simp [fam, hc, hs, hst]⟩
    apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _k ∈ J t, v.choose a := Finset.sum_le_sum fun k _ => by
        by_cases h : (H t k).card ≤ v
        · simpa [fam, h, downCount] using Nat.choose_le_choose a h
        · simp [fam,h]
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (v.choose a) (kh t ht)


def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem getD_snoc (L : List Bool) (b : Bool) (j : ℕ) :
    (L ++ [b]).getD j false = if j = L.length then b else L.getD j false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h1 | h1
    · rw [List.getD_append _ _ _ _ h1]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem spec : ∀ (gs : List Gate) (x : List Bool) (val : ℕ → Bool),
    (∀ i, i < x.length → x.getD i false = val i) →
    (∀ j (hj : j < gs.length), ∀ i ∈ (gs[j]).inputs, i < x.length + j) →
    (∀ j (hj : j < gs.length), (gs[j]).op.eval ((gs[j]).inputs.map val) = val (x.length + j)) →
    ∀ i, i < x.length + gs.length → (gs.foldl step x).getD i false = val i := by
  intro gs
  induction gs with
  | nil => intro x val hx _ _ i hi; simpa using hx i (by simpa using hi)
  | cons g gs ih =>
    intro x val hx hr hv i hi
    simp only [List.foldl_cons]
    have hlen : (step x g).length = x.length + 1 := by simp [step]
    apply ih (step x g) val
    · intro i hi'
      rw [hlen] at hi'
      simp only [step, getD_snoc]
      split_ifs with h
      · subst h
        have h0 := hv 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        rw [← h0]
        congr 1
        apply List.map_congr_left
        intro k hk
        have := hr 0 (by simp) k (by simpa using hk)
        exact hx k (by simpa using this)
      · exact hx i (by omega)
    · intro j hj k hk
      have := hr (j + 1) (by simp; omega) k (by simpa using hk)
      rw [hlen]
      omega
    · intro j hj
      have := hv (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this, hlen]
      congr 1
      omega
    · rw [hlen]; simp at hi; omega

private def gate (n : ℕ) (tA tO : ℕ → Bool) (tt : Bool) (g : ℕ) : Gate :=
  if g < n then Gate.mk GateOp.or [g, n + g]
  else if g < 2 * n then Gate.mk GateOp.and [g - n, g]
  else if g < 3 * n then Gate.mk GateOp.and
    (if g = 2 * n then [g] else [2 * n + g - 1, g])
  else if g < 4 * n then Gate.mk GateOp.or
    (if g = 3 * n then [g] else [2 * n + g - 1, g])
  else if g = 4 * n then Gate.mk GateOp.and [6 * n - 1, 5 * n - 1]
  else if g < 9 * n + 1 then
    (let i := (g - (4 * n + 1)) / 5
     let r := (g - (4 * n + 1)) % 5
     let ap := if i = 0 then 5 * n - 1 else 6 * n + 5 * i - 3
     if r = 0 then Gate.mk (if tA i then GateOp.and else GateOp.or) [i, ap]
     else if r = 1 then Gate.mk GateOp.and [ap, 6 * n + 1 + 5 * i]
     else if r = 2 then Gate.mk GateOp.and [i, 5 * n - 1]
     else if r = 3 then Gate.mk (if tO i then GateOp.and else GateOp.or)
       [6 * n + 3 + 5 * i, 6 * n + 5 * i]
     else Gate.mk GateOp.or [6 * n + 5 * i, 6 * n + 4 + 5 * i])
  else Gate.mk (if tt then GateOp.and else GateOp.or) [11 * n - 3, 11 * n]

private def sk (n : ℕ) (a o : ℕ → Bool) (t : Bool) : Circuit :=
  ⟨List.ofFn (fun g : Fin (9*n+2) => gate n a o t g), 11*n+1⟩

private structure Env where
  n : ℕ
  x : ℕ → Bool
  y : ℕ → Bool
  a : ℕ → Bool
  o : ℕ → Bool
  t : Bool

private def full (E : Env) (k : ℕ) := (List.range k).all (fun i => E.x i || E.y i)
private def clash (E : Env) (k : ℕ) := (List.range k).any (fun i => E.x i && E.y i)
private def acc (E : Env) (k : ℕ) := full E E.n &&
  (List.range k).all (fun i => !E.a i || E.x i)
private def dis (E : Env) (k : ℕ) := full E E.n &&
  (clash E E.n || (List.range k).any (fun i => !E.o i && E.x i))
private def sel (t x y : Bool) := if t then x && y else x || y
private def blk (E : Env) (i r : ℕ) :=
  if r = 0 then sel (E.a i) (E.x i) (acc E i)
  else if r = 1 then acc E (i+1)
  else if r = 2 then E.x i && full E E.n
  else if r = 3 then sel (E.o i) (E.x i && full E E.n) (dis E i)
  else dis E (i+1)

private def val (E : Env) (j : ℕ) :=
  let n := E.n
  if j < n then E.x j
  else if j < 2*n then E.y (j-n)
  else if j < 3*n then E.x (j-2*n) || E.y (j-2*n)
  else if j < 4*n then E.x (j-3*n) && E.y (j-3*n)
  else if j < 5*n then full E (j+1-4*n)
  else if j < 6*n then clash E (j+1-5*n)
  else if j = 6*n then dis E 0
  else if j < 11*n+1 then blk E ((j-(6*n+1))/5) ((j-(6*n+1))%5)
  else if j = 11*n+1 then sel E.t (acc E n) (dis E n)
  else false

private theorem blockWire (E : Env) (i r j : ℕ) (hi : i < E.n) (hr : r < 5)
    (hj : j = 6*E.n+1+5*i+r) : val E j = blk E i r := by
  unfold val
  simp (disch := omega) only [if_pos, if_neg]
  congr 1 <;> omega

private theorem priorA (E : Env) (i : ℕ) (hi : i ≤ E.n) (hn : 0 < E.n) :
    val E (if i = 0 then 5*E.n-1 else 6*E.n+5*i-3) = acc E i := by
  cases i with
  | zero =>
    change val E (5*E.n-1) = acc E 0
    simp only [acc, List.range_zero, List.all_nil, Bool.and_true]
    simp (disch := omega) only [val, if_neg, if_pos, show 5*E.n-1+1-4*E.n = E.n by omega]
  | succ i =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [blockWire E i 1 _ (by omega) (by decide) (by omega)]
    rfl

private theorem priorO (E : Env) (i : ℕ) (hi : i ≤ E.n) :
    val E (6*E.n+5*i) = dis E i := by
  cases i with
  | zero =>
    simp (disch := omega) only [Nat.mul_zero, Nat.add_zero, val, if_neg, if_pos, ite_true]
  | succ i =>
    rw [blockWire E i 4 _ (by omega) (by decide) (by omega)]
    rfl

private theorem reads (n : ℕ) (a o : ℕ → Bool) (t : Bool) (j : ℕ)
    (hn : 0 < n) (hj : j < 9*n+2) :
    ∀ k ∈ (gate n a o t j).inputs, k < 2*n+j := by
  intro k hk
  unfold gate at hk
  repeat' split at hk
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> try omega
  repeat' split at hk
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> omega

private theorem evalBlock (E : Env) (i r : ℕ) (hi : i < E.n) (hr : r < 5) :
    let j := 4*E.n+1+5*i+r
    let g := gate E.n E.a E.o E.t j
    g.op.eval (g.inputs.map (val E)) = blk E i r := by
  dsimp only
  have hdiv : (4*E.n+1+5*i+r-(4*E.n+1))/5 = i := by omega
  have hmod : (4*E.n+1+5*i+r-(4*E.n+1))%5 = r := by omega
  have hx : val E i = E.x i := by simp [val, hi]
  have hf : val E (5*E.n-1) = full E E.n := by
    simp (disch := omega) only [val, if_neg, if_pos, show 5*E.n-1+1-4*E.n = E.n by omega]
  have ha := priorA E i hi.le (by omega)
  have ho := priorO E i hi.le
  have b0 := blockWire E i 0 (6*E.n+1+5*i) hi (by decide) (by omega)
  have b2 := blockWire E i 2 (6*E.n+3+5*i) hi (by decide) (by omega)
  have b3 := blockWire E i 3 (6*E.n+4+5*i) hi (by decide) (by omega)
  unfold gate
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [hdiv, hmod]
  interval_cases r <;>
    simp only [Nat.reduceEqDiff, ite_false, ite_true, List.map_cons, List.map_nil,
      hx, hf, ha, ho, b0, b2, b3, blk] <;>
    cases hA : E.a i <;> cases hO : E.o i <;>
    simp [sel, GateOp.eval, acc, dis, List.range_succ, hA, hO] <;>
    generalize full E E.n = f <;> generalize E.x i = p <;>
    cases f <;> cases p <;> simp [Bool.and_comm, Bool.and_left_comm, Bool.or_assoc]

private theorem evalGate (E : Env) (j : ℕ) (hn : 0 < E.n) (hj : j < 9*E.n+2) :
    let g := gate E.n E.a E.o E.t j
    g.op.eval (g.inputs.map (val E)) = val E (2*E.n+j) := by
  dsimp only
  by_cases h1 : j < E.n
  · simp (disch := omega) only [gate, val, if_pos, if_neg, List.map_cons, List.map_nil,
      GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false,
      show E.n+j-E.n = j by omega, show 2*E.n+j-2*E.n = j by omega]
  by_cases h2 : j < 2*E.n
  · simp (disch := omega) only [gate, val, if_pos, if_neg, List.map_cons, List.map_nil,
      GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true,
      show 2*E.n+j-3*E.n = j-E.n by omega]
  by_cases h3 : j < 3*E.n
  · by_cases he : j = 2*E.n
    · subst j
      simp (disch := omega) only [gate, val, if_pos, if_neg, ite_true, List.map_cons,
        List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Nat.sub_self, show 2*E.n+2*E.n+1-4*E.n = 1 by omega]
      simp [full]
    · let k := j-2*E.n
      have hv : 2*E.n+j-1+1-4*E.n = k := by omega
      have hw : 2*E.n+j+1-4*E.n = k+1 := by omega
      simp (disch := omega) only [gate, val, if_pos, if_neg, List.map_cons,
        List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, hv, hw]
      simp [full, List.range_succ, k]
  by_cases h4 : j < 4*E.n
  · by_cases he : j = 3*E.n
    · subst j
      simp (disch := omega) only [gate, val, if_pos, if_neg, ite_true, List.map_cons,
        List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false,
        Nat.sub_self, show 2*E.n+3*E.n+1-5*E.n = 1 by omega]
      simp [clash]
    · let k := j-3*E.n
      have hv : 2*E.n+j-1+1-5*E.n = k := by omega
      have hw : 2*E.n+j+1-5*E.n = k+1 := by omega
      simp (disch := omega) only [gate, val, if_pos, if_neg, List.map_cons,
        List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false, hv, hw]
      simp [clash, List.range_succ, k]
  by_cases he : j = 4*E.n
  · subst j
    simp (disch := omega) only [gate, val, if_pos, if_neg, ite_true, List.map_cons,
      List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true,
      show 6*E.n-1+1-5*E.n = E.n by omega, show 5*E.n-1+1-4*E.n = E.n by omega]
    simp [dis, Bool.and_comm]
  by_cases hb : j < 9*E.n+1
  · let i := (j-(4*E.n+1))/5
    let r := (j-(4*E.n+1))%5
    have hi : i < E.n := by dsimp [i]; omega
    have hr : r < 5 := Nat.mod_lt _ (by decide)
    have h : j = 4*E.n+1+5*i+r := by dsimp [i,r]; omega
    rw [blockWire E i r _ hi hr (by omega)]
    exact h ▸ evalBlock E i r hi hr
  · have ha := priorA E E.n le_rfl hn
    rw [if_neg (by omega), show 6*E.n+5*E.n-3 = 11*E.n-3 by omega] at ha
    have ho := priorO E E.n le_rfl
    rw [show 6*E.n+5*E.n = 11*E.n by omega] at ho
    have hv : val E (2*E.n+j) = sel E.t (acc E E.n) (dis E E.n) := by
      simp (disch := omega) only [val, if_pos, if_neg]
    cases ht : E.t <;>
      simp (disch := omega) [gate, if_pos, if_neg, ht, ha, ho, hv, sel, GateOp.eval]

private def rail (E : Env) :=
  List.ofFn (fun i : Fin E.n => E.x i) ++ List.ofFn (fun i : Fin E.n => E.y i)

private theorem foldLength (gs : List Gate) (l : List Bool) :
    (gs.foldl step l).length = l.length + gs.length := by
  induction gs generalizing l with
  | nil => simp
  | cons g gs ih => simp [ih, step]; omega

private theorem semantic (E : Env) (hn : 0 < E.n) (j : ℕ) :
    ((sk E.n E.a E.o E.t).wires (rail E)).getD j false = val E j := by
  let C := sk E.n E.a E.o E.t
  change (C.gates.foldl step (rail E)).getD j false = val E j
  have hx : (rail E).length = 2*E.n := by simp [rail, two_mul]
  have hg : C.gates.length = 9*E.n+2 := by simp [C,sk]
  have atGate (k : ℕ) (h : k < C.gates.length) :
      C.gates[k] = gate E.n E.a E.o E.t k := by simp only [C,sk,List.getElem_ofFn]
  by_cases hb : j < (rail E).length + C.gates.length
  · apply spec C.gates _ _ _ _ _ j hb
    · intro k hk
      rw [hx] at hk
      by_cases hl : k < E.n
      · unfold rail
        rw [List.getD_append _ _ _ _ (by simpa using hl)]
        simp [val, hl]
      · unfold rail
        rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        simp [val, hl, hk, show k-E.n < E.n by omega]
    · intro k hk i hi
      rw [atGate k hk] at hi
      rw [hx]
      exact reads _ _ _ _ _ hn (by omega) _ hi
    · intro k hk
      rw [atGate k hk, hx]
      exact evalGate E k hn (by omega)
  · rw [List.getD_eq_default _ _ (by rw [foldLength]; omega)]
    simp (disch := omega) only [val, if_neg]

private theorem andMono {a b c d : Bool} (h : a ≤ c) (k : b ≤ d) : (a && b) ≤ (c && d) := by
  revert h k; decide +revert
private theorem orMono {a b c d : Bool} (h : a ≤ c) (k : b ≤ d) : (a || b) ≤ (c || d) := by
  revert h k; decide +revert
private theorem notMono {a b : Bool} (h : b ≤ a) : (!a) ≤ (!b) := by
  revert h; decide +revert
private theorem selMono {t u a b c d : Bool} (l : u ≤ t) (h : a ≤ c) (k : b ≤ d) :
    sel t a b ≤ sel u c d := by revert l h k; decide +revert
private theorem allMono {f g : ℕ → Bool} (h : ∀ i, f i ≤ g i) (k : ℕ) :
    (List.range k).all f ≤ (List.range k).all g := by
  apply Bool.le_iff_imp.mpr
  simp only [List.all_eq_true]
  exact fun hf i hi => Bool.le_iff_imp.mp (h i) (hf i hi)
private theorem anyMono {f g : ℕ → Bool} (h : ∀ i, f i ≤ g i) (k : ℕ) :
    (List.range k).any f ≤ (List.range k).any g := by
  apply Bool.le_iff_imp.mpr
  simp only [List.any_eq_true]
  rintro ⟨i, hi, hf⟩
  exact ⟨i, hi, Bool.le_iff_imp.mp (h i) hf⟩

private theorem belowTop (E F : Env) (hn : E.n = F.n) (hx : E.x ≤ F.x) (hy : E.y ≤ F.y)
    (ha : F.a ≤ E.a) (ho : F.o ≤ E.o) {j : ℕ} (hj : j ≠ 11*E.n+1) :
    val E j ≤ val F j := by
  have hfull (k : ℕ) : full E k ≤ full F k := allMono (fun i => orMono (hx i) (hy i)) k
  have hcl (k : ℕ) : clash E k ≤ clash F k := anyMono (fun i => andMono (hx i) (hy i)) k
  have hacc (k : ℕ) : acc E k ≤ acc F k := by
    unfold acc; rw [← hn]
    exact andMono (hfull _) (allMono (fun i => orMono (notMono (ha i)) (hx i)) k)
  have hdis (k : ℕ) : dis E k ≤ dis F k := by
    unfold dis; rw [← hn]
    exact andMono (hfull _) (orMono (hcl _) (anyMono (fun i => andMono (notMono (ho i)) (hx i)) k))
  have hb (i r : ℕ) : blk E i r ≤ blk F i r := by
    unfold blk; rw [← hn]
    split_ifs
    · exact selMono (ha _) (hx _) (hacc _)
    · exact hacc _
    · exact andMono (hx _) (hfull _)
    · exact selMono (ho _) (andMono (hx _) (hfull _)) (hdis _)
    · exact hdis _
  unfold val; rw [← hn]; dsimp only
  split_ifs <;> first
    | exact hx _ | exact hy _ | exact orMono (hx _) (hy _)
    | exact andMono (hx _) (hy _) | exact hfull _ | exact hcl _ | exact hdis _
    | exact hb _ _ | exact le_rfl | contradiction

private def extendB {n : ℕ} (x : Bits n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else false
private def low {n : ℕ} (s : Sub n) (x y : ℕ → Bool) : Env :=
  ⟨n,x,y,extendB (bits s),fun _ => true,false⟩
private def high {n : ℕ} (t : Sub n) (x y : ℕ → Bool) : Env :=
  ⟨n,x,y,fun _ => false,extendB (bits t),true⟩

private theorem topVal (E : Env) (hn : 0 < E.n) :
    val E (11*E.n+1) = sel E.t (acc E E.n) (dis E E.n) := by
  simp (disch := omega) only [val, if_neg, if_pos, ite_true]

private def complete (n : ℕ) (x y : ℕ → Bool) := ∀ i : Fin n, x i = true ∨ y i = true
private def overlap (n : ℕ) (x y : ℕ → Bool) := ∃ i : Fin n, x i = true ∧ y i = true
private def posSet (n : ℕ) (x : ℕ → Bool) := supp (fun i : Fin n => x i)

private theorem lowTop {n : ℕ} (hn : 0 < n) (s : Sub n) (x y : ℕ → Bool) :
    val (low s x y) (11*n+1) = true ↔
      complete n x y ∧ (s ⊆ posSet n x ∨ overlap n x y) := by
  change val _ (11*(low s x y).n+1) = true ↔ _
  rw [topVal (low s x y) hn]
  have hs : s ⊆ posSet n x ↔ ∀ i : Fin n, i ∈ s → x i = true :=
    ⟨fun h _ hi => mem_supp.mp (h hi), fun h i hi => mem_supp.mpr (h i hi)⟩
  rw [hs]
  simp [sel, acc, dis, full, clash, low, List.all_eq_true, List.any_eq_true,
    complete, overlap, Fin.forall_iff, Fin.exists_iff, extendB, bits]
  grind

private theorem highTop {n : ℕ} (hn : 0 < n) (t : Sub n) (x y : ℕ → Bool) :
    val (high t x y) (11*n+1) = true ↔
      complete n x y ∧ (overlap n x y ∨ ¬ posSet n x ⊆ t) := by
  change val _ (11*(high t x y).n+1) = true ↔ _
  rw [topVal (high t x y) hn]
  have hs : posSet n x ⊆ t ↔ ∀ i : Fin n, x i = true → i ∈ t :=
    ⟨fun h _ hi => h (mem_supp.mpr hi), fun h i hi => h i (mem_supp.mp hi)⟩
  rw [hs]
  simp [sel, acc, dis, full, clash, high, List.all_eq_true, List.any_eq_true,
    complete, overlap, Fin.forall_iff, Fin.exists_iff, extendB, bits]
  grind

private def readX (g : Gate) (l : List Bool) (i : ℕ) := l.getD (g.inputs.getD i 0) false
private def readY (n : ℕ) (g : Gate) (l : List Bool) (i : ℕ) := readX g l (n+i)

private def oracle (n : ℕ) (O : Finset ℕ) (lab : ℕ → ℕ) (a o : ℕ → Bool) (t : Bool) : Rule :=
  fun k g l =>
    if k ∈ O then
      let E : Env := ⟨n, readX g l, readY n g l, a, o, t⟩
      ((sk n a o t).wires (rail E)).getD (lab k) false
    else usual g l
private def lower {n : ℕ} (O : Finset ℕ) (lab : ℕ → ℕ) (s : Sub n) :=
  oracle n O lab (extendB (bits s)) (fun _ => true) false
private def upper {n : ℕ} (O : Finset ℕ) (lab : ℕ → ℕ) (t : Sub n) :=
  oracle n O lab (fun _ => false) (extendB (bits t)) true

private def atSet {n : ℕ} (C : Circuit) (F : Rule) (s : Sub n) (k : ℕ) :=
  posSet n (readX (C.gates.getD k ⟨.and, []⟩) (run C F (bits s) k))

private theorem cross {n : ℕ} (hn : 0 < n) (C : Circuit) (O : Finset ℕ) (lab : ℕ → ℕ)
    (s t : Sub n) (hst : s ⊆ t)
    (hg : ∀ j : Fin C.gates.length, j.val ∉ O →
      (C.gates.get j).op = .and ∨ (C.gates.get j).op = .or)
    (hl : (run C (lower O lab s) (bits s) C.gates.length).getD C.output false = true)
    (hh : (run C (upper O lab t) (bits t) C.gates.length).getD C.output false = false) :
    ∃ k ∈ O.filter (fun k => lab k = 11*n+1),
      s ⊆ atSet C (lower O lab s) s k ∧
      atSet C (lower O lab s) s k = atSet C (upper O lab t) t k ∧
      atSet C (upper O lab t) t k ⊆ t := by
  have hxy (i : Fin n) : bits s i ≤ bits t i := by
    apply Bool.le_iff_imp.mpr
    simpa [bits] using (show i ∈ s → i ∈ t from fun h => hst h)
  obtain ⟨k, hk, rel, h1, h2⟩ := reversal C _ _ hxy hl hh
  let g := C.gates[k]
  let l := run C (lower O lab s) (bits s) k
  let r := run C (upper O lab t) (bits t) k
  have hrel : List.Forall₂ (· ≤ ·) l r := rel
  have hx : readX g l ≤ readX g r := fun _ => lookup hrel _
  have hy : readY n g l ≤ readY n g r := fun _ => lookup hrel _
  by_cases hO : k ∈ O
  · let E := low s (readX g l) (readY n g l)
    let F := high t (readX g r) (readY n g r)
    simp only [lower, upper, oracle, hO, ite_true] at h1 h2
    have hp := (semantic E hn (lab k)).symm.trans h1
    have hq := (semantic F hn (lab k)).symm.trans h2
    have he : lab k = 11*n+1 := by
      by_contra h
      have hm := belowTop E F rfl hx hy (fun _ => Bool.false_le _) (fun _ => Bool.le_true _) h
      rw [hp,hq] at hm
      contradiction
    rw [he] at hp hq
    obtain ⟨hc, hd⟩ := (lowTop hn s _ _).mp hp
    have hc' : complete n (readX g r) (readY n g r) := fun i =>
      (hc i).imp (Bool.le_iff_imp.mp (hx _)) (Bool.le_iff_imp.mp (hy _))
    have hno : ¬ (overlap n (readX g r) (readY n g r) ∨ ¬ posSet n (readX g r) ⊆ t) := by
      intro h
      exact Bool.false_ne_true (hq.symm.trans ((highTop hn t _ _).mpr ⟨hc',h⟩))
    have hlo : ¬ overlap n (readX g l) (readY n g l) := by
      rintro ⟨i, p, q⟩
      exact hno (.inl ⟨i, Bool.le_iff_imp.mp (hx _) p, Bool.le_iff_imp.mp (hy _) q⟩)
    refine ⟨k, Finset.mem_filter.mpr ⟨hO,he⟩, ?_⟩
    unfold atSet
    rw [List.getD_eq_getElem _ _ hk]
    change s ⊆ posSet n (readX g l) ∧ posSet n (readX g l) = posSet n (readX g r) ∧ _
    refine ⟨hd.resolve_right hlo, ?_, not_not.mp (fun h => hno (.inr h))⟩
    ext i
    change i ∈ supp _ ↔ i ∈ supp _
    rw [mem_supp,mem_supp]
    refine ⟨Bool.le_iff_imp.mp (hx _), fun p => (hc i).resolve_right ?_⟩
    exact fun q => hno (.inl ⟨i,p,Bool.le_iff_imp.mp (hy _) q⟩)
  · have hu := usualMono (hg ⟨k,hk⟩ hO) hrel
    simp only [lower,upper,oracle,hO,ite_false] at h1 h2
    change usual g l = true at h1
    change usual g r = false at h2
    change usual g l ≤ usual g r at hu
    rw [h1,h2] at hu
    contradiction

private def target {n : ℕ} (a o : ℕ → Bool) (t : Bool) (x : Bits n) :=
  ((sk n a o t).wires (List.ofFn x ++ List.ofFn (fun i => !(x i)))).getD (11*n+1) false

private theorem dualRails {n : ℕ} (x : Bits n) :
    complete n (extendB x) (fun i => !(extendB x i)) ∧
    ¬ overlap n (extendB x) (fun i => !(extendB x i)) ∧ posSet n (extendB x) = supp x := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · cases h : extendB x i <;> simp [h]
  · rintro ⟨i,h,p⟩; simp [h] at p
  · ext i; simp [posSet, mem_supp,extendB,i.isLt]

private theorem targetLow {n : ℕ} (hn : 0 < n) (s : Sub n) (x : Bits n) :
    target (extendB (bits s)) (fun _ => true) false x = true ↔ s ⊆ supp x := by
  let E := low s (extendB x) (fun i => !(extendB x i))
  have hr : rail E = List.ofFn x ++ List.ofFn (fun i => !(x i)) := by
    simp [rail,E,low,extendB]
  have h := semantic E hn (11*n+1)
  rw [hr] at h
  change target _ _ _ x = val E _ at h
  change target E.a E.o E.t x = true ↔ _
  rw [h]; unfold E; rw [lowTop hn]
  obtain ⟨hc,ho,hs⟩ := dualRails x
  simp [hc,ho,hs]

private theorem targetHigh {n : ℕ} (hn : 0 < n) (t : Sub n) (x : Bits n) :
    target (fun _ => false) (extendB (bits t)) true x = true ↔ ¬ supp x ⊆ t := by
  let E := high t (extendB x) (fun i => !(extendB x i))
  have hr : rail E = List.ofFn x ++ List.ofFn (fun i => !(x i)) := by
    simp [rail,E,high,extendB]
  have h := semantic E hn (11*n+1)
  rw [hr] at h
  change target _ _ _ x = val E _ at h
  change target E.a E.o E.t x = true ↔ _
  rw [h]; unfold E; rw [highTop hn]
  obtain ⟨hc,ho,hs⟩ := dualRails x
  simp [hc,ho,hs]

end PEqualNP.Outside.L_meta_171461

theorem PEqualNP.Outside.L_meta_171461 : (∀ (n e w : ℕ) (Γ : PEqualNP.CircuitLowerBounds.Circuit) (O : Finset ℕ) (lab : ℕ → ℕ),
  let Sk : (ℕ → Bool) → (ℕ → Bool) → Bool → PEqualNP.CircuitLowerBounds.Circuit := fun tA tO tt =>
    PEqualNP.CircuitLowerBounds.Circuit.mk
      (List.ofFn (fun g : Fin (9 * n + 2) =>
        if (g : ℕ) < n then PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [(g : ℕ), n + (g : ℕ)]
        else if (g : ℕ) < 2 * n then PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [(g : ℕ) - n, (g : ℕ)]
        else if (g : ℕ) < 3 * n then PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and
          (if (g : ℕ) = 2 * n then [(g : ℕ)] else [2 * n + (g : ℕ) - 1, (g : ℕ)])
        else if (g : ℕ) < 4 * n then PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or
          (if (g : ℕ) = 3 * n then [(g : ℕ)] else [2 * n + (g : ℕ) - 1, (g : ℕ)])
        else if (g : ℕ) = 4 * n then PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6 * n - 1, 5 * n - 1]
        else if (g : ℕ) < 9 * n + 1 then
          (let i := ((g : ℕ) - (4 * n + 1)) / 5
           let r := ((g : ℕ) - (4 * n + 1)) % 5
           let ap := if i = 0 then 5 * n - 1 else 6 * n + 5 * i - 3
           if r = 0 then PEqualNP.CircuitLowerBounds.Gate.mk (if tA i then PEqualNP.CircuitLowerBounds.GateOp.and else PEqualNP.CircuitLowerBounds.GateOp.or) [i, ap]
           else if r = 1 then PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [ap, 6 * n + 1 + 5 * i]
           else if r = 2 then PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [i, 5 * n - 1]
           else if r = 3 then PEqualNP.CircuitLowerBounds.Gate.mk (if tO i then PEqualNP.CircuitLowerBounds.GateOp.and else PEqualNP.CircuitLowerBounds.GateOp.or)
             [6 * n + 3 + 5 * i, 6 * n + 5 * i]
           else PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6 * n + 5 * i, 6 * n + 4 + 5 * i])
        else PEqualNP.CircuitLowerBounds.Gate.mk (if tt then PEqualNP.CircuitLowerBounds.GateOp.and else PEqualNP.CircuitLowerBounds.GateOp.or) [11 * n - 3, 11 * n]))
      (11 * n + 1)
  let f : (ℕ → Bool) → (ℕ → Bool) → Bool → (Fin n → Bool) → Bool := fun tA tO tt x =>
    ((Sk tA tO tt).wires (List.ofFn x ++ List.ofFn (fun i : Fin n => !(x i)))).getD (11 * n + 1) false
  let run : (ℕ → Bool) → (ℕ → Bool) → Bool → (Fin n → Bool) → Bool := fun tA tO tt x =>
    (Γ.gates.foldl (fun (wl : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
      wl ++ [if wl.length - n ∈ O
        then ((Sk tA tO tt).wires
            (List.ofFn (fun p : Fin n => wl.getD (g.inputs.getD (p : ℕ) 0) false) ++
             List.ofFn (fun p : Fin n => wl.getD (g.inputs.getD (n + (p : ℕ)) 0) false))).getD
          (lab (wl.length - n)) false
        else g.op.eval (g.inputs.map (fun i => wl.getD i false))]) (List.ofFn x)).getD Γ.output false
  let wt : (Fin n → Bool) → ℕ := fun x => (Finset.univ.filter (fun i : Fin n => x i = true)).card
  1 ≤ n → 1 ≤ w → e + w ≤ n →
  (∀ j ∈ O, j < Γ.gates.length) →
  (∀ j : Fin Γ.gates.length, (j : ℕ) ∉ O →
    (Γ.gates.get j).op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    (Γ.gates.get j).inputs.length ≤ 2) →
  (∀ (tA tO : ℕ → Bool) (tt : Bool),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
      f tA tO tt x = true → f tA tO tt y = true) →
    ∀ x : Fin n → Bool,
      (wt x = e → f tA tO tt x = true → run tA tO tt x = true) ∧
      (wt x = e + w → f tA tO tt x = false → run tA tO tt x = false)) →
  ∀ d : ℕ, 1 ≤ d → d ≤ w →
    n.choose e * (n - e).choose w ≤
      (O.filter (fun j => lab j = 11 * n + 1)).card *
        (n.choose e * (n - e - d).choose (w - d) + n.choose (e + w) * (e + d - 1).choose (d - 1))) := by
  open PEqualNP.Outside.L_meta_171461 in
  intro n e w C O lab Sk f exec wt hn _ hb _ hg correct d hd hdw
  classical
  let K := O.filter (fun k => lab k = 11*n+1)
  let L (s : Sub n) := atSet C (lower O lab s) s
  let H (t : Sub n) := atSet C (upper O lab t) t
  have hm {x y : Bits n} (h : ∀ i, x i = true → y i = true) : supp x ⊆ supp y :=
    fun i hi => mem_supp.mpr (h i (mem_supp.mp hi))
  have lo (s : Sub n) (hs : s ∈ level n e) :
      (run C (lower O lab s) (bits s) C.gates.length).getD C.output false = true := by
    let a := extendB (bits s)
    have ht (x : Bits n) : f a (fun _ => true) false x = true ↔ s ⊆ supp x := targetLow hn s x
    have h := correct a (fun _ => true) false
      (fun x y h p => (ht y).mpr (((ht x).mp p).trans (hm h))) (bits s)
    have hp := (ht (bits s)).mpr (by rw [supp_bits])
    have hw : wt (bits s) = e := by change (supp (bits s)).card = e; rw [supp_bits, mem_level.mp hs]
    unfold run
    rw [List.take_length]
    exact h.1 hw hp
  have hi (t : Sub n) (ht : t ∈ level n (e+w)) :
      (run C (upper O lab t) (bits t) C.gates.length).getD C.output false = false := by
    let o := extendB (bits t)
    have hf (x : Bits n) : f (fun _ => false) o true x = true ↔ ¬ supp x ⊆ t := targetHigh hn t x
    have h := correct (fun _ => false) o true
      (fun x y h p => (hf y).mpr (fun hy => (hf x).mp p ((hm h).trans hy))) (bits t)
    have hp : f (fun _ => false) o true (bits t) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht'
      exact (hf _).mp ht' (by rw [supp_bits])
    have hw : wt (bits t) = e+w := by
      change (supp (bits t)).card = e+w; rw [supp_bits, mem_level.mp ht]
    unfold run
    rw [List.take_length]
    exact h.2 hw hp
  have bound := countCover (a := e) (b := e+w) (u := e+d) (v := e+d-1) hb
    (fun s t : Sub n => s ⊆ t) (fun _ => K) (fun _ => K) L H K.card K.card
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by
      intro s hs t ht hst
      obtain ⟨k, hk, hsl, heq, hht⟩ :=
        cross hn C O lab s t hst (fun j h => (hg j h).1) (lo s hs) (hi t ht)
      change s ⊆ L s k at hsl
      change L s k = H t k at heq
      change H t k ⊆ t at hht
      by_cases hp : e+d ≤ (L s k).card
      · exact .inl ⟨k,hk,hp,heq ▸ hht⟩
      · exact .inr ⟨k,hk,by rw [← heq]; omega,heq ▸ hsl⟩)
  rw [(totalPairs hb).1] at bound
  have c1 : (n-e).choose (n-(e+w)) = (n-e).choose w := Nat.choose_symm_of_eq_add (by omega)
  have c2 : (n-(e+d)).choose (n-(e+w)) = (n-e-d).choose (w-d) := by
    rw [show n-(e+d) = n-e-d by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  have c3 : (e+d-1).choose e = (e+d-1).choose (d-1) := Nat.choose_symm_of_eq_add (by omega)
  rw [c1,c2,c3] at bound
  change _ ≤ K.card * _
  exact bound.trans_eq (by ring)
