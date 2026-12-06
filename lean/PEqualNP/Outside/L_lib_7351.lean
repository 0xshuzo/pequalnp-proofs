import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7351

open CircuitLowerBounds

def op (isAnd x y : Bool) := if isAnd then x && y else x || y

def fee (a : ℚ) (b x : Bool) := if x && !b then a else 1

inductive Choice where
  | left | right | high

def base (c : Choice) (g b d : Bool) :=
  match c with
  | .high => true
  | _ => op g b d

def pivot (c : Choice) (b d x y : Bool) :=
  if b then y else if d then x else
    match c with
    | .left => x
    | _ => y

def keep (c : Choice) (shared g b d x y : Bool) :=
  match c with
  | .high => shared && op g x y
  | _ => (!shared || !op g x y || op g b d) &&
      (!g || (pivot c b d x y == op g x y))

def gain (a : ℚ) (k : ℕ) (c : Choice) (g b d x y : Bool) :=
  if keep c (decide (2 ≤ k)) g b d x y then
    fee a (base c g b d) (op g x y) ^ k else 0

lemma localWeight (a : ℚ) (ha : 0 < a) (hh : a ≤ 1/2) (k : ℕ)
    (g b d x y : Bool) (hx : b ≤ x) (hy : d ≤ y) :
    fee a b x * fee a d y ≤
      (gain a k .left g b d x y + gain a k .right g b d x y)/2 +
      (if 2 ≤ k then a else 0) * gain a k .high g b d x y := by
  have h1 : a ≤ 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have hbad : ¬(true ≤ false) := by decide
  rcases k with _ | _ | k
  all_goals cases g <;> cases b <;> cases d <;> cases x <;> cases y <;>
    norm_num [gain, keep, fee, pivot, op, base, hbad] at * <;> linarith

lemma localBase (c : Choice) (s g b d x y : Bool) (hx : b ≤ x) (hy : d ≤ y)
    (h : keep c s g b d x y = true) : base c g b d ≤ op g x y := by
  cases c <;> decide +revert

lemma localPair (c : Choice) (s g b d x y X Y u v : Bool)
    (h : keep c s g b d x y = true) (H : keep c s g b d X Y = true)
    (hu : u ≤ (x || X)) (hv : v ≤ (y || Y)) :
    op g u v ≤ (op g x y || op g X Y) := by
  cases c <;> decide +revert

def mass (a : ℚ) (b x : List Bool) (pins : List ℕ) :=
  (pins.map fun t => fee a (b.getD t false) (x.getD t false)).prod

lemma mass_nn (a : ℚ) (ha : 0 ≤ a) (b x : List Bool) (pins : List ℕ) :
    0 ≤ mass a b x pins := by
  induction pins with
  | nil => simp [mass]
  | cons t ts ih =>
    change 0 ≤ fee a _ _ * mass a b x ts
    apply mul_nonneg _ ih
    unfold fee
    split <;> positivity

lemma appendBit (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  by_cases h : i = V.length
  · subst i; simp
  · rw [ite_eq_right h]
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact List.getD_append _ _ _ _ hlt
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma mass_push (a : ℚ) (b x : List Bool) (e z : Bool) (m : ℕ)
    (hb : b.length = m) (hx : x.length = m) (ts : List ℕ) :
    mass a (b ++ [e]) (x ++ [z]) ts =
      mass a b x ts * fee a e z ^ ts.count m := by
  induction ts with
  | nil => simp [mass]
  | cons t ts ih =>
    change fee a _ _ * mass a _ _ ts = (fee a _ _ * mass a b x ts) * _
    rw [ih, appendBit, appendBit, hb, hx]
    by_cases h : t = m
    · subst t
      rw [List.getD_eq_default b false hb.le, List.getD_eq_default x false hx.le]
      change _ = (1 * _) * _
      simp [pow_succ]; ring
    · simp [h]; ring

def runGate (v : List Bool) (g : Gate) :=
  v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]

def pinsOf (gs : List Gate) (out : ℕ) := gs.flatMap Gate.inputs ++ [out]

def forks (out : ℕ) : ℕ → List Gate → ℕ
  | _, [] => 0
  | m, _ :: gs => (if 2 ≤ (pinsOf gs out).count m then 1 else 0) + forks out (m+1) gs

def Valid {ι : Type} (P : Finset ι) (b : List Bool) (x : ι → List Bool)
    (y : ι → ι → List Bool) :=
  (∀ i ∈ P, ∀ t, b.getD t false ≤ (x i).getD t false) ∧
  (∀ i ∈ P, ∀ j ∈ P, ∀ t,
    (y i j).getD t false ≤ ((x i).getD t false || (x j).getD t false))

def newBit (g : Bool) (u v : ℕ) (z : List Bool) :=
  op g (z.getD u false) (z.getD v false)

lemma step {ι : Type} [DecidableEq ι] (P : Finset ι) (w : ι → ℚ)
    (a : ℚ) (ha : 0 < a) (hh : a ≤ 1/2) (hw : ∀ i ∈ P, 0 ≤ w i)
    (b : List Bool) (x : ι → List Bool) (y : ι → ι → List Bool)
    (m u v : ℕ) (g : Bool) (ts : List ℕ)
    (hb : b.length = m) (hx : ∀ i, (x i).length = m)
    (hy : ∀ i j, (y i j).length = m) (H : Valid P b x y) :
    let push := fun z => z ++ [newBit g u v z]
    ∃ Q ⊆ P, ∃ e : Bool, Valid Q (b ++ [e]) (fun i => push (x i)) (fun i j => push (y i j)) ∧
      (∑ i ∈ P, w i * mass a b (x i) (u :: v :: ts)) ≤
        (1+a)^(if 2 ≤ ts.count m then 1 else 0 : ℕ) *
          ∑ i ∈ Q, w i * mass a (b ++ [e]) (push (x i)) ts := by
  classical
  dsimp only
  let k := ts.count m
  let B := b.getD u false
  let D := b.getD v false
  let X i := (x i).getD u false
  let Y i := (x i).getD v false
  let z i := w i * mass a b (x i) ts
  let ok c i := keep c (decide (2 ≤ k)) g B D (X i) (Y i)
  let Q c := P.filter fun i => ok c i
  let T c := ∑ i ∈ P, z i * gain a k c g B D (X i) (Y i)
  have bound : (∑ i ∈ P, w i * mass a b (x i) (u :: v :: ts)) ≤
      (T .left + T .right)/2 + (if 2 ≤ k then a else 0) * T .high := by
    calc
      _ ≤ ∑ i ∈ P, z i * ((gain a k .left g B D (X i) (Y i) +
            gain a k .right g B D (X i) (Y i))/2 +
            (if 2 ≤ k then a else 0) * gain a k .high g B D (X i) (Y i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hh' := mul_le_mul_of_nonneg_left
          (localWeight a ha hh k g B D (X i) (Y i) (H.1 i hi u) (H.1 i hi v))
          (mul_nonneg (hw i hi) (mass_nn a ha.le b (x i) ts))
        change w i * (fee a B (X i) * (fee a D (Y i) * mass a b (x i) ts)) ≤ _
        dsimp only [z]
        linarith only [hh']
      _ = _ := by
        simp only [T, div_eq_mul_inv, add_mul, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intros
        ring
  obtain ⟨c, hc⟩ : ∃ c, ∀ d, T d ≤ T c := by
    by_cases h : T .left ≤ T .right
    · by_cases h' : T .right ≤ T .high
      · exact ⟨.high, fun d => by cases d <;> first | exact le_rfl | exact h' | exact h.trans h'⟩
      · exact ⟨.right, fun d => by cases d <;> first | exact le_rfl | exact h | exact le_of_not_ge h'⟩
    · by_cases h' : T .left ≤ T .high
      · exact ⟨.high, fun d => by cases d <;> first | exact le_rfl | exact h' | exact (le_of_not_ge h).trans h'⟩
      · exact ⟨.left, fun d => by cases d <;> first | exact le_rfl | exact le_of_not_ge h | exact le_of_not_ge h'⟩
  have sub : Q c ⊆ P := Finset.filter_subset _ _
  refine ⟨Q c, sub, base c g B D, ⟨?_, ?_⟩, ?_⟩
  · intro i hi t
    rw [appendBit, appendBit, hb, hx]
    split
    · exact localBase c _ _ _ _ _ _ (H.1 i (sub hi) u) (H.1 i (sub hi) v)
        (Finset.mem_filter.mp hi).2
    · exact H.1 i (sub hi) t
  · intro i hi j hj t
    simp only [appendBit, hy, hx]
    split
    · exact localPair c _ _ _ _ _ _ _ _ _ _ (Finset.mem_filter.mp hi).2
        (Finset.mem_filter.mp hj).2 (H.2 i (sub hi) j (sub hj) u) (H.2 i (sub hi) j (sub hj) v)
    · exact H.2 i (sub hi) j (sub hj) t
  · have eqT : (∑ i ∈ Q c, w i * mass a (b ++ [base c g B D])
        (x i ++ [newBit g u v (x i)]) ts) = T c := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rw [mass_push a b (x i) _ _ m hb (hx i)]
      dsimp only [T, z, gain, ok, newBit, k, X, Y]
      split <;> simp [*, mul_assoc]
    rw [eqT]
    apply bound.trans
    change _ ≤ (1+a)^(if 2 ≤ k then 1 else 0 : ℕ) * T c
    by_cases hk : 2 ≤ k
    · simp [hk]
      linarith only [hc .left, hc .right, mul_le_mul_of_nonneg_left (hc .high) ha.le]
    · simp [hk]
      linarith only [hc .left, hc .right]

def result (gs : List Gate) (out : ℕ) (v : List Bool) :=
 (gs.foldl runGate v).getD out false

lemma solve {ι : Type} [DecidableEq ι] (a : ℚ) (ha : 0 < a) (hh : a ≤ 1/2)
   (w : ι → ℚ) (out : ℕ) (gs : List Gate)
   (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2)
   (m : ℕ) (P : Finset ι) (b : List Bool) (x : ι → List Bool) (y : ι → ι → List Bool)
   (hb : b.length = m) (hx : ∀ i, (x i).length = m) (hy : ∀ i j, (y i j).length = m)
   (hw : ∀ i ∈ P, 0 ≤ w i) (H : Valid P b x y)
   (reject : ∀ i ∈ P, result gs out (x i) = false) :
   ∃ I ⊆ P, (∀ i ∈ I, ∀ j ∈ I, result gs out (y i j) = false) ∧
     (∑ i ∈ P, w i * mass a b (x i) (pinsOf gs out)) ≤
       (1+a)^(forks out m gs) * ∑ i ∈ I, w i := by
 induction gs generalizing m P b x y with
 | nil =>
   refine ⟨P, Finset.Subset.rfl, ?_, ?_⟩
   · intro i hi j hj
     have h := H.2 i hi j hj out
     have ri : (x i).getD out false = false := reject i hi
     have rj : (x j).getD out false = false := reject j hj
     rw [ri,rj] at h
     exact le_antisymm h (Bool.false_le _)
   · simp only [forks,pow_zero,one_mul]
     apply Finset.sum_le_sum
     intro i hi
     have ri : (x i).getD out false = false := reject i hi
     change w i * (fee a _ ((x i).getD out false) * 1) ≤ _
     rw [ri]
     simp [fee]
 | cons g gs ih =>
   obtain ⟨hop, hl⟩ := hg g (by simp)
   obtain ⟨u,v,he⟩ : ∃ u v, g.inputs = [u,v] := by
     rcases h : g.inputs with _ | ⟨u, _ | ⟨v, _ | ⟨t, ts⟩⟩⟩ <;> simp [h] at hl
     exact ⟨_,_,rfl⟩
   obtain ⟨d, hd⟩ : ∃ d : Bool, ∀ z, runGate z g = z ++ [newBit d u v z] := by
     rcases hop with h|h
     · exact ⟨true, fun z => by simp [runGate, h, he, GateOp.eval, newBit, op]⟩
     · exact ⟨false, fun z => by simp [runGate, h, he, GateOp.eval, newBit, op]⟩
   obtain ⟨Q, hQ, e, H', hs⟩ :=
     step P w a ha hh hw b x y m u v d (pinsOf gs out) hb hx hy H
   simp only [← hd] at H' hs
   have hlen (z) : (runGate z g).length = z.length + 1 := by simp [runGate]
   obtain ⟨I,hI,rij,hwI⟩ := ih (fun t ht => hg t (by simp [ht])) (m+1) Q (b ++ [e])
     (fun i => runGate (x i) g) (fun i j => runGate (y i j) g)
     (by simp [hb]) (by simp [hlen,hx]) (by simp [hlen,hy])
     (fun i hi => hw i (hQ hi)) H' (fun i hi => reject i (hQ hi))
   refine ⟨I,hI.trans hQ,rij,?_⟩
   rw [forks, pow_add, mul_assoc]
   have hp : pinsOf (g::gs) out = u :: v :: pinsOf gs out := by simp [pinsOf,he]
   rw [hp]
   exact hs.trans (mul_le_mul_of_nonneg_left hwI (by positivity))

lemma forkBound (out : ℕ) (allPins : List ℕ) (gs : List Gate) (m : ℕ)
   (h : ∀ t, (pinsOf gs out).count t ≤ allPins.count t) :
   forks out m gs ≤ ∑ j ∈ Finset.range gs.length,
     (if 2 ≤ allPins.count (m+j) then 1 else 0 : ℕ) := by
 induction gs generalizing m with
 | nil => simp [forks]
 | cons g gs ih =>
   have h' t : (pinsOf gs out).count t ≤ allPins.count t := by
     apply le_trans _ (h t)
     simp [pinsOf,List.count_append]
   rw [forks, List.length_cons, Finset.sum_range_succ']
   simp only [Nat.add_zero]
   rw [Nat.add_comm (∑ _ ∈ _, _)]
   apply Nat.add_le_add
   · have H := h' m
     split <;> split <;> omega
   · simpa only [Nat.add_right_comm m 1, Nat.add_assoc, Nat.add_comm 1] using ih (m+1) h'

def bits {n : ℕ} (S : Finset (Fin n)) := List.ofFn fun i : Fin n => decide (i ∈ S)

lemma readBits {n : ℕ} (S : Finset (Fin n)) (t : ℕ) :
   (bits S).getD t false = if h : t < n then decide (⟨t,h⟩ ∈ S) else false := by
 by_cases h : t < n <;> simp [bits,List.getD_eq_getElem?_getD,h]

lemma singleMass {n : ℕ} (a : ℚ) (i : Fin n) (ts : List ℕ) :
   mass a (bits (n := n) ∅) (bits {i}) ts = a ^ ts.count i.val := by
 induction ts with
 | nil => simp [mass]
 | cons t ts ih =>
   change fee a _ _ * mass a _ _ ts = _
   rw [ih,readBits,readBits]
   by_cases h : t = i.val
   · subst t; simp [i.isLt,fee,pow_succ,mul_comm]
   · by_cases ht : t < n
     · have hn : (⟨t,ht⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e)
       simp [ht,hn,fee,h]
     · simp [ht,fee,h]

end PEqualNP.Outside.L_lib_7351

theorem PEqualNP.Outside.L_lib_7351 : (∀ (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.TopForm.IsAO2 n C → C.output < n+C.size →
  let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  (∀ j : Fin C.size, 0 < pins.count (n+j.val)) →
  let f := ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (n+j))).card
  let val := fun S : Finset (Fin n) =>
    C.eval (List.ofFn (fun i : Fin n => decide (i ∈ S)))
  ∀ P : Finset (Fin n), (∀ i ∈ P, val {i} = false) →
    ∀ (a : ℚ) (w : Fin n → ℚ), 0 < a → a ≤ 1/2 → (∀ i ∈ P, 0 ≤ w i) →
      ∃ I : Finset (Fin n), I ⊆ P ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → val {i,j} = false) ∧
        (∑ i ∈ P, w i * a^(pins.count i.val)) ≤ (1+a)^f * (∑ i ∈ I, w i)) := by
  classical
  intro n C hAO _ pins _ f val P hP a w ha hh hw
  let x := fun i : Fin n => L_lib_7351.bits {i}
  let y := fun i j : Fin n => L_lib_7351.bits {i,j}
  have H : L_lib_7351.Valid P (L_lib_7351.bits (n := n) ∅) x y := by
    constructor
    · intro i hi t
      rw [L_lib_7351.readBits]
      by_cases ht : t < n <;> simp [ht]
    · intro i hi j hj t
      simp only [x,y,L_lib_7351.readBits]
      by_cases ht : t < n <;> simp [ht]
  obtain ⟨I,hI,hij,hs⟩ := L_lib_7351.solve a ha hh w C.output C.gates
    (fun g hg => ⟨hAO.1 g hg,hAO.2.2 g hg⟩) n P _ x y
    (by simp [L_lib_7351.bits]) (by simp [x,L_lib_7351.bits]) (by simp [y,L_lib_7351.bits])
    hw H hP
  refine ⟨I,hI,fun i hi j hj _ => hij i hi j hj,?_⟩
  simp only [x,L_lib_7351.singleMass] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i hi => hw i (hI hi))
  apply pow_le_pow_right₀ (by linarith)
  have hf := L_lib_7351.forkBound C.output pins C.gates n (fun _ => le_rfl)
  simpa only [f,Finset.card_filter,CircuitLowerBounds.Circuit.size] using hf
