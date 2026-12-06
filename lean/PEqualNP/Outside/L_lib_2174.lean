import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2174_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def feed (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def values (gs : List Gate) (x : List Bool) : List Bool := gs.foldl feed x

def Basis (gs : List Gate) : Prop := (⟨gs,0⟩ : Circuit) |> FanInTwo

def Negs (gs : List Gate) : Nat := PEqualNP.NotBracket.notCount ⟨gs,0⟩

theorem len_values (gs : List Gate) (w : List Bool) :
    (values gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [values]
  | cons g gs ih =>
    simpa [values,List.foldl_cons,feed,Nat.add_comm,Nat.add_left_comm] using ih (feed w g)

theorem append_vals (gs hs : List Gate) (w : List Bool) :
    values (gs++hs) w = values hs (values gs w) := by simp [values,List.foldl_append]

theorem fresh (gs : List Gate) (w : List Bool) (g : Gate) :
    (values (gs++[g]) w).getD (w.length+gs.length) false =
      g.op.eval (g.inputs.map fun i => (values gs w).getD i false) := by
  rw [append_vals]
  simp only [values,List.foldl_cons,List.foldl_nil,feed]
  have hl : (List.foldl feed w gs).length = w.length+gs.length := len_values gs w
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hl]

theorem old (gs hs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length+gs.length) :
    (values (gs++hs) w).getD i false = (values gs w).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc,append_vals]
    change (feed (values (gs++hs) w) g).getD i false = _
    rw [feed,List.getD_append _ _ _ _ (by rw [len_values,List.length_append]; omega)]
    exact ih

theorem op_basis {g : Gate} (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by simpa using h

theorem neg_append (gs hs : List Gate) : Negs (gs++hs) = Negs gs + Negs hs := by
  unfold Negs PEqualNP.NotBracket.notCount
  simp

theorem neg_nil : Negs [] = 0 := rfl

theorem neg_single (g : Gate) [Decidable (g.op = .not)] : Negs [g] = if g.op = .not then 1 else 0 := by
  unfold Negs PEqualNP.NotBracket.notCount
  by_cases h : g.op = .not <;> simp [h]

def lw (w z : List Bool) : Prop := ∀ i, w.getD i false ≤ z.getD i false

theorem op_mono (op : GateOp) (T : List Nat) (w z : List Bool) (h : lw w z)
    (ho : op = .or ∨ op = .and) :
    op.eval (T.map fun i => w.getD i false) ≤ op.eval (T.map fun i => z.getD i false) := by
  rcases ho with rfl | rfl
  · simp only [GateOp.eval,List.any_map]
    rw [Bool.le_iff_imp]
    simp only [List.any_eq_true,Function.comp_apply,id_eq]
    rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(Bool.le_iff_imp.mp (h i)) he⟩
  · simp only [GateOp.eval,List.all_map]
    rw [Bool.le_iff_imp]
    simp only [List.all_eq_true,Function.comp_apply,id_eq]
    exact fun hh i hi => (Bool.le_iff_imp.mp (h i)) (hh i hi)

theorem append_le (w z : List Bool) (l r : Bool) (hl : w.length = z.length)
    (h : lw w z) (hv : l ≤ r) : lw (w++[l]) (z++[r]) := by
  intro i
  by_cases hi : i < w.length
  · rw [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (hl ▸ hi)]
    exact h _
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),hl]
    cases hi' : i - z.length <;> simpa [hi'] using hv

def boundary (k : Nat) (P : Nat → Prop) [DecidablePred P] : Finset Nat := (Finset.range k).filter P

theorem split_count {k : Nat} (p q : Nat → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i < k, p i → q i) : (boundary k p).card ≤ (boundary k q).card :=
  Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1,h _ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_filter.mp hi).2⟩)

theorem swings {k : Nat} (w : Nat → List Bool) (g : Gate)
    (hl : ∀ i < k, (w i).length = (w (i+1)).length)
    (hg : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    [DecidablePred (fun i => ¬ lw (w i) (w (i+1)))]
    [DecidablePred (fun i => ¬ lw (feed (w i) g) (feed (w (i+1)) g))]
    [Decidable (g.op = .not)] :
    (boundary k (fun i => ¬ lw (feed (w i) g) (feed (w (i+1)) g))).card + 1 ≤
      ((boundary k (fun i => ¬ lw (w i) (w (i+1)))).card + 1) *
        (if g.op = .not then 2 else 1) := by
  let bad := boundary k (fun i => ¬ lw (w i) (w (i+1)))
  let P (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
  rcases hg with ho | ho | ho
  · rw [ite_eq_right (by rw [ho]; intro h; cases h),mul_one]
    apply Nat.add_le_add_right
    apply split_count
    intro i hi hp hb
    exact hp (append_le _ _ _ _ (hl i hi) hb (op_mono _ _ _ _ hb (Or.inr ho)))
  · rw [ite_eq_right (by rw [ho]; intro h; cases h),mul_one]
    apply Nat.add_le_add_right
    apply split_count
    intro i hi hp hb
    exact hp (append_le _ _ _ _ (hl i hi) hb (op_mono _ _ _ _ hb (Or.inl ho)))
  · rw [ite_eq_left ho]
    let t (i : Nat) := (g.inputs.map fun j => (w i).getD j false).headD false
    have ht (i : Nat) (h : lw (w i) (w (i+1))) : t i ≤ t (i+1) := by
      unfold t
      cases hh : g.inputs with
      | nil => simp
      | cons i is => simpa using h i
    let ups := boundary k (fun i => t i = false ∧ t (i+1) = true)
    let downs := boundary k (fun i => t i = true ∧ t (i+1) = false)
    have hdown : downs.card ≤ bad.card := by
      apply split_count
      intro i hi hv hle
      have hh := ht i hle
      have ht' := (Bool.le_iff_imp.mp hh hv.1)
      rw [hv.2] at ht'
      contradiction
    have htel : (∑ i ∈ Finset.range k,
        (((t (i+1)).toNat : Int) - ((t i).toNat : Int))) =
          ((t k).toNat : Int) - ((t 0).toNat : Int) :=
      Finset.sum_range_sub (fun i => ((t i).toNat : Int)) k
    have hpoint (i : Nat) : ((t (i+1)).toNat : Int) - ((t i).toNat : Int) =
        (if t i = false ∧ t (i+1) = true then (1:Int) else 0) -
        (if t i = true ∧ t (i+1) = false then (1:Int) else 0) := by cases t i <;> cases t (i+1) <;> decide
    simp_rw [hpoint,Finset.sum_sub_distrib,Finset.sum_boole] at htel
    have hu : ups.card ≤ downs.card+1 := by
      change ((ups.card : Int) - (downs.card : Int)) = _ at htel
      have hi (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
      have hh := hi (t k)
      omega
    have hsub : (boundary k (fun i => ¬ lw (feed (w i) g) (feed (w (i+1)) g))) ⊆ bad ∪ ups := by
      intro i hi
      obtain ⟨hk,hbad⟩ := Finset.mem_filter.mp hi
      by_cases hlo : lw (w i) (w (i+1))
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨hk,?_⟩
        have hh : ¬ P (w i) ≤ P (w (i+1)) := fun hv =>
          hbad (append_le _ _ _ _ (hl i (Finset.mem_range.mp hk)) hlo hv)
        change ¬ g.op.eval _ ≤ g.op.eval _ at hh
        rw [ho] at hh
        change ¬ (!t i) ≤ (!t (i+1)) at hh
        cases he : t i <;> cases hf : t (i+1) <;> simp_all
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,hlo⟩)
    have ht₁ := Finset.card_le_card hsub
    have ht₂ := Finset.card_union_le bad ups
    change (boundary k (fun i => ¬ lw (feed (w i) g) (feed (w (i+1)) g))).card+1 ≤ (bad.card+1)*2
    omega

theorem circuit_bound (gs : List Gate) (k : Nat) (x : Nat → List Bool) (hBasis : Basis gs)
    (hLen : ∀ i < k, (x i).length = (x (i+1)).length)
    (hx : ∀ i < k, lw (x i) (x (i+1))) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (boundary k (fun i => ¬ lw (values gs (x i)) (values gs (x (i+1))))).card + 1 ≤ 2^(Negs gs) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  induction gs using List.reverseRecOn with
  | nil =>
    have h : (boundary k (fun i => ¬ lw (values [] (x i)) (values [] (x (i+1))))).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (Finset.mem_filter.mp hi).2 (hx i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
    simp [h,neg_nil]
  | append_singleton gs g ih =>
    have hb : Basis gs := fun g h => hBasis g (List.mem_append_left _ h)
    have hg := op_basis (hBasis g (by simp)).1
    have he := swings (k:=k) (fun i => values gs (x i)) g
      (fun i h => by rw [len_values,len_values,hLen i h]) hg
    have hE : (if g.op = .not then 2 else 1) = 2^(Negs [g]) := by
      rw [neg_single]; split <;> rfl
    simp only [append_vals,show ∀ w, values [g] w = feed w g from fun _ => rfl]
    rw [neg_append,pow_add,← hE]
    exact he.trans (Nat.mul_le_mul_right _ (ih hb))

def paint (s : Nat → Option Bool) (d : Bool) : Nat → Bool
  | 0 => (s 0).getD d
  | j+1 => (s (j+1)).getD (paint s d j)

theorem paint_hit (s : Nat → Option Bool) (d : Bool) (j : Nat) (b : Bool) (h : s j = some b) :
    paint s d j = b := by cases j <;> simp [paint,h]

theorem paint_change (s : Nat → Option Bool) (d : Bool) (j : Nat)
    (h : paint s d j ≠ paint s d (j+1)) : s (j+1) = some (paint s d (j+1)) := by
  cases hs : s (j+1) with
  | none => exact (h (by simp [paint,hs])).elim
  | some b => rw [paint_hit s d _ _ hs]

theorem paint_const (s : Nat → Option Bool) (d : Bool) (i j : Nat)
    (h : i ≤ j) (hn : ∀ r, i < r → r ≤ j → s r = none) :
    paint s d j = paint s d i := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · rw [paint,hn _ (by omega) le_rfl]
      exact ih (by omega) (fun r h₁ h₂ => hn r h₁ (by omega))

noncomputable def first (s : Nat → Option Bool) (k : Nat) : Bool :=
  if h : ((Finset.range (k+1)).filter (fun j => (s j).isSome)).Nonempty then
    (s (((Finset.range (k+1)).filter (fun j => (s j).isSome)).min' h)).getD false
  else false

theorem paint_previous (s : Nat → Option Bool) (k j : Nat)
    (hj : j < k) (h : paint s (first s k) j ≠ paint s (first s k) (j+1)) :
    ∃ i ≤ j, s i = some (paint s (first s k) j) := by
  classical
  by_contra! hn
  have hnone : ∀ i ≤ j, s i = none := by
    intro i hi
    have hg : ∀ r ≤ j, (s r).isSome → ∃ z ≤ j, s z = some (paint s (first s k) j) := by
      intro r hr hSome
      let A := (Finset.range (j+1)).filter (fun t => (s t).isSome)
      have hA : A.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hSome⟩⟩
      let z := A.max' hA
      have hz := Finset.mem_filter.mp (A.max'_mem hA)
      have hz₁ : z ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hz.1)
      have hzSome : (s z).isSome := hz.2
      have hn (t : Nat) (ht : z < t) (htj : t ≤ j) : s t = none := by
        cases hs : s t with
        | none => rfl
        | some c =>
          have ht' : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp [hs]⟩
          exact (not_lt_of_ge (A.le_max' t ht') ht).elim
      cases hs : s z with
      | none => rw [hs] at hzSome; contradiction
      | some v =>
        exact ⟨z,hz₁,hs.trans (congrArg some
          ((paint_hit s _ z v hs).symm.trans (paint_const s _ z j hz₁ hn).symm))⟩
    cases hs : s i with
    | none => rfl
    | some b =>
      obtain ⟨z,hz,hz'⟩ := hg i hi (by simp [hs])
      exact (hn z hz hz').elim
  have ht := paint_change s _ j h
  let A := (Finset.range (k+1)).filter (fun r => (s r).isSome)
  have ha : A.Nonempty := ⟨j+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp [ht]⟩⟩
  have hmin := A.min'_le (j+1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp [ht]⟩)
  have he : A.min' ha = j+1 := by
    by_contra hh
    have hf : A.min' ha ≤ j := by omega
    have hS := (Finset.mem_filter.mp (A.min'_mem ha)).2
    rw [hnone _ hf] at hS
    contradiction
  have hf : first s k = paint s (first s k) (j+1) := by
    conv_lhs => unfold first; rw [dite_eq_left ha,he,ht]
    rfl
  have h0 : paint s (first s k) 0 = first s k := by simp [paint,hnone 0 (Nat.zero_le _)]
  exact h ((paint_const s _ 0 j (Nat.zero_le _) (fun i _ hi => hnone i hi)).trans (h0.trans hf))

def displays (ps : Nat → List Bool) (u v j : Nat) : Option Bool :=
  if (ps j).getD u false = !( (ps j).getD v false) then some ((ps j).getD u false) else none

theorem paint_bound (ps : Nat → List Bool) (u v k : Nat)
    [DecidablePred (fun i => ¬lw (ps i) (ps (i+1)))]
    [DecidablePred (fun i => paint (displays ps u v) (first (displays ps u v) k) i ≠
      paint (displays ps u v) (first (displays ps u v) k) (i+1))]
    (h : (boundary k (fun i => ¬ lw (ps i) (ps (i+1)))).card + 1 ≤ B) :
    (boundary k (fun i => paint (displays ps u v) (first (displays ps u v) k) i ≠
      paint (displays ps u v) (first (displays ps u v) k) (i+1))).card < B := by
  let s := displays ps u v
  let g := paint s (first s k)
  let T := boundary k (fun i => g i ≠ g (i+1))
  let D := boundary k (fun i => ¬lw (ps i) (ps (i+1)))
  have dec (i : Nat) (b : Bool) (h : s i = some b) :
      (ps i).getD u false = b ∧ (ps i).getD v false = !b := by
    unfold s displays at h
    split at h
    · rename_i he
      have he' := Option.some.inj h
      refine ⟨he',?_⟩
      rw [← he',he]
      cases (ps i).getD v false <;> rfl
    · contradiction
  have sameIn (i j : Nat) (hi : i ≤ j)
      (hs : ∀ t, i ≤ t → t < j → lw (ps t) (ps (t+1))) : lw (ps i) (ps j) := by
    induction j with
    | zero =>
      have he : i=0 := by omega
      subst i
      exact fun _ => le_rfl
    | succ j ih =>
      by_cases he : i=j+1
      · subst i; exact fun _ => le_rfl
      · have h₁ := ih (by omega) (fun t ht ht' => hs t ht (by omega))
        exact fun r => (h₁ r).trans (hs j (by omega) (by omega) r)
  have find (j : Nat) (hj : j ∈ T) : ∃ t ∈ D, t ≤ j ∧ ∀ r ∈ T, r < j → r < t := by
    have hc := (Finset.mem_filter.mp hj).2
    have hkj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have he₁ := paint_change s (first s k) j hc
    obtain ⟨i,hi,hg⟩ := paint_previous s k j hkj hc
    let A := (Finset.range (j+1)).filter (fun r => (s r).isSome)
    have hA : A.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp [hg]⟩⟩
    let z := A.max' hA
    have hz := Finset.mem_filter.mp (A.max'_mem hA)
    have hz₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hz.1)
    have hzSome : (s z).isSome := hz.2
    have hnone (r : Nat) (hr : z < r) (hjr : r ≤ j) : s r = none := by
      cases hr' : s r with
      | none => rfl
      | some c =>
        exact (not_lt_of_ge (A.le_max' r (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),by simp [hr']⟩)) hr).elim
    have hzVal : s z = some (g j) := by
      cases he : s z with
      | none => rw [he] at hzSome; contradiction
      | some c =>
        exact congrArg some
          ((paint_hit s _ z c he).symm.trans (paint_const s _ z j hz₁ hnone).symm)
    have noChange (r : Nat) (hr : z ≤ r) (hr' : r < j) : g r = g (r+1) := by
      have he := hnone (r+1) (by omega) (by omega)
      exact (by simp [g,paint,he])
    have exist : ∃ t, z ≤ t ∧ t ≤ j ∧ ¬lw (ps t) (ps (t+1)) := by
      by_contra! hno
      have hle := sameIn z (j+1) (by omega) (fun t ht hj => hno t ht (by omega))
      have hL := dec z (g j) hzVal
      have hR := dec (j+1) (g (j+1)) he₁
      have hu := hle u
      have hv := hle v
      rw [hL.1,hR.1] at hu
      rw [hL.2,hR.2] at hv
      cases ha : g j <;> cases hb : g (j+1)
      · exact hc (ha.trans hb.symm)
      · have hh := Bool.le_iff_imp.mp (by simpa [ha,hb] using hv : true ≤ false) rfl
        contradiction
      · have hh := Bool.le_iff_imp.mp (by simpa [ha,hb] using hu : true ≤ false) rfl
        contradiction
      · exact hc (ha.trans hb.symm)
    obtain ⟨t,ht,ht',hD⟩ := exist
    refine ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hD⟩,ht',?_⟩
    intro r hr hr'
    by_contra! hle
    exact (Finset.mem_filter.mp hr).2 (noChange r (ht.trans hle) hr')
  have H (j : T) := find j.val j.property
  choose t ht using H
  have hinj : Function.Injective t := by
    intro j r he
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (not_lt_of_ge (he ▸ (ht j).2.1)) ((ht r).2.2 j.val j.property hlt)
    · exact (not_lt_of_ge (he.symm ▸ (ht r).2.1)) ((ht j).2.2 r.val r.property hlt)
  have hc : T.card ≤ D.card := by
    have hf := Fintype.card_le_of_injective (fun j : T => (⟨t j,(ht j).1⟩ : D))
      (fun j r he => hinj (congrArg Subtype.val he))
    simpa using hf
  change D.card + 1 ≤ B at h
  change T.card < B
  omega

abbrev Address (k : Nat) := Fin k → Bool
abbrev Pair (k : Nat) := Address k × Address k

def hit {k : Nat} (p : Pair k) (i : Fin k) : Bool := p.1 i && p.2 i

def weightOf {k : Nat} (p : Pair k) : Nat :=
  (Finset.univ.filter (fun i => hit p i = true)).card

def input {k : Nat} (p : Pair k) : List Bool := List.ofFn p.1 ++ List.ofFn p.2

theorem inp_length {k : Nat} (p : Pair k) : (input p).length = 2*k := by
  simp [input]; omega

theorem inValue_left {k : Nat} (p : Pair k) (i : Fin k) :
    (input p).getD i.val false = p.1 i := by
  rw [input,List.getD_append _ _ _ _ (by simpa using i.isLt)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem inValue_right {k : Nat} (p : Pair k) (i : Fin k) :
    (input p).getD (k+i.val) false = p.2 i := by
  rw [input,List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem input_mono {k : Nat} (p q : Pair k)
    (hL : ∀ i, p.1 i ≤ q.1 i) (hR : ∀ i, p.2 i ≤ q.2 i) : lw (input p) (input q) := by
  intro i
  by_cases h : i < 2*k
  · by_cases he : i < k
    · let j : Fin k := ⟨i,he⟩
      exact (inValue_left p j).symm ▸ (inValue_left q j).symm ▸ hL j
    · let j : Fin k := ⟨i-k,by omega⟩
      have hj : k+j.val=i := by dsimp [j]; omega
      rw [← hj,inValue_right,inValue_right]
      exact hR j
  · rw [List.getD_eq_default (l := input p) false (by rw [inp_length]; omega),
      List.getD_eq_default (l := input q) false (by rw [inp_length]; omega)]

def chainPair {k : Nat} (σ : Equiv.Perm (Fin k)) (z : Fin k → Fin 3) (j : Nat) : Pair k :=
  (fun i => decide ((σ.symm i).val < j ∨ z i = 1),
   fun i => decide ((σ.symm i).val < j ∨ z i = 2))

theorem chain_hit {k : Nat} (p : Equiv.Perm (Fin k)) (z : Fin k → Fin 3) (j : Nat) (i : Fin k) :
    hit (chainPair p z j) i = decide ((p.symm i).val < j) := by
  by_cases h : (p.symm i).val < j
  · simp [chainPair,hit,h]
  · have he : ¬ (z i = 1 ∧ z i = 2) := fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2)
    simpa [chainPair,hit,h] using he

theorem chain_rank {k : Nat} (p : Equiv.Perm (Fin k)) (z : Fin k → Fin 3) (j : Nat) (hj : j ≤ k) :
    weightOf (chainPair p z j) = j := by
  have he : Finset.univ.filter (fun i : Fin k => hit (chainPair p z j) i = true) =
      (Finset.univ : Finset (Fin j)).map ((Fin.castLEEmb hj).trans p.toEmbedding) := by
    ext i
    rw [Finset.mem_filter,Finset.mem_map,chain_hit,decide_eq_true_eq]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      refine ⟨⟨(p.symm i).val,h⟩,?_⟩
      change p (Fin.castLEEmb hj ⟨(p.symm i).val,h⟩) = i
      exact p.apply_symm_apply i
    · rintro ⟨t,rfl⟩
      simpa using t.isLt
  simp [weightOf,he]

theorem chain_mono {k : Nat} (p : Equiv.Perm (Fin k)) (z : Fin k → Fin 3) (j : Nat) :
    lw (input (chainPair p z j)) (input (chainPair p z (j+1))) := by
  apply input_mono <;> intro i <;> rw [Bool.le_iff_imp] <;>
    simp only [chainPair,decide_eq_true_eq] <;> omega

noncomputable def wordData {k : Nat} (p : Pair k) :
    (A : Finset (Fin k)) × ((i : (Aᶜ : Finset (Fin k))) → Fin 3) := by
  classical
  let T := Finset.univ.filter (fun i => hit p i = true)
  exact ⟨T,fun i => if p.1 i.val then 1 else if p.2 i.val then 2 else 0⟩

noncomputable def fromData {k : Nat} (T : Finset (Fin k)) (h : ↥(Tᶜ) → Fin 3) : Pair k := by
  classical
  exact (fun i => if he : i ∈ T then true else decide (h ⟨i,Finset.mem_compl.mpr he⟩ = 1),
    fun i => if he : i ∈ T then true else decide (h ⟨i,Finset.mem_compl.mpr he⟩ = 2))

theorem dataRank {k : Nat} (T : Finset (Fin k)) (h : ↥(Tᶜ) → Fin 3) :
    weightOf (fromData T h) = T.card := by
  classical
  unfold weightOf
  congr 1
  ext i
  by_cases hi : i ∈ T
  · simp [fromData,hit,hi]
  · have he : ¬ (h ⟨i,Finset.mem_compl.mpr hi⟩ = 1 ∧ h ⟨i,Finset.mem_compl.mpr hi⟩ = 2) :=
      fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2)
    simpa [fromData,hit,hi] using he

theorem from_back {k : Nat} (p : Pair k) :
    fromData (wordData p).1 (wordData p).2 = p := by
  classical
  cases p with
  | mk x y =>
    apply Prod.ext <;> funext i <;>
      cases hx : x i <;> cases hy : y i <;>
      simp [fromData,wordData,hit,hx,hy]

theorem data_back {k : Nat} (T : Finset (Fin k)) (h : ↥(Tᶜ) → Fin 3) :
    wordData (fromData T h) = ⟨T,h⟩ := by
  classical
  have hT : (wordData (fromData T h)).1 = T := by
    ext i
    by_cases hi : i ∈ T
    · simp [wordData,fromData,hit,hi]
    · have he : ¬ (h ⟨i,Finset.mem_compl.mpr hi⟩ = 1 ∧ h ⟨i,Finset.mem_compl.mpr hi⟩ = 2) :=
        fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2)
      simpa [wordData,fromData,hit,hi] using he
  apply Sigma.ext hT
  have th {U : Finset (Fin k)} (he : U=T) (g : ↥(Uᶜ) → Fin 3)
      (hg : ∀ i : ↥(Uᶜ), g i = h ⟨i.val,he ▸ i.property⟩) : HEq g h := by
    subst U
    exact heq_of_eq (funext hg)
  apply th hT
  intro i
  have hi : i.val ∉ T :=
    Finset.mem_compl.mp (show i.val ∈ Tᶜ by simpa only [← hT] using i.property)
  let j : ↥(Tᶜ) := ⟨i.val,Finset.mem_compl.mpr hi⟩
  have he : (wordData (fromData T h)).2 i =
      if h j = 1 then 1 else if h j = 2 then 2 else 0 := by
    simp [wordData,fromData,hi,j]
  rw [he]
  have hh : ∀ z : Fin 3, (if z = 1 then 1 else if z = 2 then 2 else 0 : Fin 3) = z := by decide
  exact hh (h j)

noncomputable def rankEquiv (k j : Nat) :
    {p : Pair k // weightOf p = j} ≃
      (T : {T : Finset (Fin k) // T.card=j}) × (↥(T.valᶜ) → Fin 3) where
  toFun p := ⟨⟨(wordData p.val).1,p.property⟩,(wordData p.val).2⟩
  invFun z := ⟨fromData z.1.val z.2,(dataRank _ _).trans z.1.property⟩
  left_inv p := Subtype.ext (from_back p.val)
  right_inv z := by
    rcases z with ⟨⟨T,hT⟩,f⟩
    have he := data_back T f
    have hTrans : ∀ (e : (S : Finset (Fin k)) × (↥(Sᶜ) → Fin 3)) (h : e.1.card=j),
        e = ⟨T,f⟩ → (⟨⟨e.1,h⟩,e.2⟩ : (T : {T : Finset (Fin k) // T.card=j}) × (↥(T.valᶜ) → Fin 3)) =
          ⟨⟨T,hT⟩,f⟩ := by
      intro e h he
      subst e
      rfl
    exact hTrans _ _ he

theorem countRank (k j : Nat) : Nat.card {p : Pair k // weightOf p = j} = k.choose j * 3^(k-j) := by
  classical
  rw [Nat.card_congr (rankEquiv k j),Nat.card_sigma]
  have hk (T : {T : Finset (Fin k) // T.card=j}) : Nat.card (↥(T.valᶜ) → Fin 3) = 3^(k-j) := by
    rw [Nat.card_fun]
    simp [Finset.card_compl,T.property]
  simp only [hk,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ]
  congr 1
  classical
  have he :
      (Finset.univ.filter (fun T : Finset (Fin k) => T.card=j)) = Finset.univ.powersetCard j := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype,he,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

noncomputable def coeCompl {k : Nat} (S : Finset (Fin k)) : ↥(Sᶜ) ≃ ↥((↑S : Set (Fin k))ᶜ) :=
  Equiv.subtypeEquivRight fun i => Finset.mem_compl

noncomputable def permBetween {k : Nat} (S T : Finset (Fin k)) (h : S.card=T.card) :
    Equiv.Perm (Fin k) := by
  classical
  let e₁ : S ≃ T := Finset.equivOfCardEq h
  let e₂ := (coeCompl S).symm.trans ((Finset.equivOfCardEq
    (by rw [Finset.card_compl,Finset.card_compl,h] : (Sᶜ).card=(Tᶜ).card)).trans (coeCompl T))
  exact ((Equiv.Set.sumCompl (↑S : Set (Fin k))).symm.trans (Equiv.sumCongr e₁ e₂)).trans
    (Equiv.Set.sumCompl (↑T : Set (Fin k)))

theorem perm_mem {k : Nat} (S T : Finset (Fin k)) (h : S.card=T.card) (i : Fin k) :
    permBetween S T h i ∈ T ↔ i ∈ S := by
  classical
  unfold permBetween
  by_cases hi : i ∈ S
  · rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem (show i ∈ (↑S : Set (Fin k)) from hi)]
    simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.Set.sumCompl_apply_inl]
    exact iff_of_true (Finset.equivOfCardEq h ⟨i,hi⟩).property hi
  · rw [Equiv.trans_apply,Equiv.trans_apply,
        Equiv.Set.sumCompl_symm_apply_of_notMem (show i ∉ (↑S : Set (Fin k)) from hi)]
    simp only [Equiv.sumCongr_apply,Sum.map_inr,Equiv.Set.sumCompl_apply_inr]
    have hr := (((coeCompl S).symm.trans ((Finset.equivOfCardEq
      (by rw [Finset.card_compl,Finset.card_compl,h] : (Sᶜ).card=(Tᶜ).card)).trans (coeCompl T))) ⟨i,hi⟩).property
    exact iff_of_false hr hi

abbrev Param (k : Nat) := Equiv.Perm (Fin k) × (Fin k → Fin 3)

def takePoint {k : Nat} (j : Nat) (u : Param k) : Pair k := chainPair u.1 u.2 j

theorem baseValue (a b : Bool) (q : Fin 3) (h : ¬ (a && b) = true) :
    (decide (q=1)=a ∧ decide (q=2)=b) ↔
      q = (if a then 1 else if b then 2 else 0 : Fin 3) := by
  revert a b q
  decide +kernel

noncomputable def sameFiber {k j : Nat} (x y : Pair k) (h : weightOf x = weightOf y) :
    {u : Param k // takePoint j u = x} ≃ {u : Param k // takePoint j u = y} := by
  classical
  let S := (wordData x).1
  let T := (wordData y).1
  let e := permBetween S T h
  let E (i : Fin k) : Equiv.Perm (Fin 3) :=
    if hi : i ∈ S then Equiv.refl _ else
      Equiv.swap ((wordData x).2 ⟨i,Finset.mem_compl.mpr hi⟩)
        ((wordData y).2 ⟨e i,Finset.mem_compl.mpr (fun hh => hi ((perm_mem S T h i).mp hh))⟩)
  let τ : Param k ≃ Param k :=
    ⟨fun u => (u.1.trans e,fun i => E (e.symm i) (u.2 (e.symm i))),
      fun u => (u.1.trans e.symm,fun i => (E i).symm (u.2 (e i))),
      fun u => Prod.ext (by simp [Equiv.trans_assoc]) (by funext i; simp),
      fun u => Prod.ext (by simp [Equiv.trans_assoc]) (by funext i; simp)⟩
  have hswap (i : Fin k) (hi : i ∉ S) :
      E i ((wordData x).2 ⟨i,Finset.mem_compl.mpr hi⟩) =
        (wordData y).2 ⟨e i,Finset.mem_compl.mpr (fun hh => hi ((perm_mem S T h i).mp hh))⟩ := by
    simp [E,hi]
  have he1 (u : Param k) (i : Fin k) :
      ((τ u).1.symm (e i)).val = (u.1.symm i).val := by
    simp [τ]
  have he2 (u : Param k) (i : Fin k) : (τ u).2 (e i) = E i (u.2 i) := by simp [τ]
  have some_if (i : Fin k) (hi : i ∉ S) (u : Param k) (hp : ¬ (u.1.symm i).val < j) :
      ((takePoint j u).1 i = x.1 i ∧ (takePoint j u).2 i = x.2 i) ↔
        u.2 i = (wordData x).2 ⟨i,Finset.mem_compl.mpr hi⟩ := by
    have hn : ¬ hit x i = true := fun hh => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    change (decide ((u.1.symm i).val < j ∨ u.2 i = 1) = x.1 i ∧
      decide ((u.1.symm i).val < j ∨ u.2 i = 2) = x.2 i) ↔ _
    simpa only [hp,false_or,wordData] using baseValue (x.1 i) (x.2 i) (u.2 i) hn
  have other_if (i : Fin k) (hi : i ∉ S) (u : Param k) (hp : ¬ (u.1.symm i).val < j) :
      ((takePoint j (τ u)).1 (e i) = y.1 (e i) ∧ (takePoint j (τ u)).2 (e i) = y.2 (e i)) ↔
        (τ u).2 (e i) = (wordData y).2 ⟨e i,Finset.mem_compl.mpr (fun hh => hi ((perm_mem S T h i).mp hh))⟩ := by
    have hn : ¬ hit y (e i) = true := fun hh =>
      hi ((perm_mem S T h i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    change (decide (((τ u).1.symm (e i)).val < j ∨ (τ u).2 (e i) = 1) = y.1 (e i) ∧
      decide (((τ u).1.symm (e i)).val < j ∨ (τ u).2 (e i) = 2) = y.2 (e i)) ↔ _
    rw [he1]
    simpa only [hp,false_or,wordData] using baseValue (y.1 (e i)) (y.2 (e i)) ((τ u).2 (e i)) hn
  have pairEq (u : Param k) (v : Pair k) :
      takePoint j u = v ↔ ∀ i, (takePoint j u).1 i = v.1 i ∧ (takePoint j u).2 i = v.2 i := by
    constructor
    · rintro rfl i; simp
    · exact fun hh => Prod.ext (funext fun i => (hh i).1) (funext fun i => (hh i).2)
  have per (u : Param k) (i : Fin k) :
      ((takePoint j u).1 i = x.1 i ∧ (takePoint j u).2 i = x.2 i) ↔
      ((takePoint j (τ u)).1 (e i) = y.1 (e i) ∧ (takePoint j (τ u)).2 (e i) = y.2 (e i)) := by
    by_cases hi : i ∈ S
    · have hx : x.1 i=true ∧ x.2 i=true := by
        exact Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hi).2
      have hy : y.1 (e i)=true ∧ y.2 (e i)=true := by
        exact Bool.and_eq_true_iff.mp (Finset.mem_filter.mp ((perm_mem S T h i).mpr hi)).2
      have hh₁ : (takePoint j u).1 i = true ∧ (takePoint j u).2 i = true ↔ (u.1.symm i).val < j := by
        rw [← Bool.and_eq_true_iff]
        change hit (chainPair u.1 u.2 j) i = true ↔ _
        rw [chain_hit,decide_eq_true_eq]
      have hh₂ : (takePoint j (τ u)).1 (e i) = true ∧ (takePoint j (τ u)).2 (e i) = true ↔
          ((τ u).1.symm (e i)).val < j := by
        have h' := chain_hit (τ u).1 (τ u).2 j (e i)
        rw [← Bool.and_eq_true_iff]
        change hit (chainPair (τ u).1 (τ u).2 j) (e i) = true ↔ _
        rw [h',decide_eq_true_eq]
      rw [hx.1,hx.2,hy.1,hy.2,hh₁,hh₂,he1]
    · by_cases hp : (u.1.symm i).val < j
      · have hl : ¬ ((takePoint j u).1 i = x.1 i ∧ (takePoint j u).2 i = x.2 i) := by
          intro he
          have hv := chain_hit u.1 u.2 j i
          rw [decide_eq_true hp] at hv
          change (takePoint j u).1 i && (takePoint j u).2 i = true at hv
          rw [he.1,he.2] at hv
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
        have hr : ¬ ((takePoint j (τ u)).1 (e i) = y.1 (e i) ∧ (takePoint j (τ u)).2 (e i) = y.2 (e i)) := by
          intro he
          have hv := chain_hit (τ u).1 (τ u).2 j (e i)
          rw [he1,decide_eq_true hp] at hv
          change (takePoint j (τ u)).1 (e i) && (takePoint j (τ u)).2 (e i) = true at hv
          rw [he.1,he.2] at hv
          exact hi ((perm_mem S T h i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
        exact iff_of_false hl hr
      · rw [some_if i hi u hp,other_if i hi u hp,he2,← hswap i hi]
        exact (E i).injective.eq_iff.symm
  exact τ.subtypeEquiv (fun u => by
    rw [pairEq,pairEq]
    exact ⟨fun h i => by
      have hp := (per u (e.symm i)).mp (h _)
      simpa using hp,fun h i => (per u i).mpr (h _)⟩)

theorem average_chain (k : Nat) (loss : Pair k → Nat) (M : Nat → Nat)
    (hM : ∀ j, M j = Nat.card {p : Pair k // weightOf p = j}) :
    ∃ u : Param k,
      (∑ j : Fin (k+1), M j.val * loss (takePoint j.val u)) ≤ ∑ p : Pair k, loss p := by
  classical
  let P := Param k
  let L (u : P) := ∑ j : Fin (k+1), M j.val * loss (takePoint j.val u)
  have fiber (j : Fin (k+1)) :
      (∑ u : P, M j.val * loss (takePoint j.val u)) =
        Fintype.card P * ∑ p : {p : Pair k // weightOf p = j.val}, loss p.val := by
    let γ : P → {p : Pair k // weightOf p = j.val} := fun u =>
      ⟨takePoint j.val u,chain_rank _ _ _ (by have := j.isLt; omega)⟩
    let p₀ := γ (Equiv.refl _,fun _ => 0)
    let N := Fintype.card {u : P // γ u = p₀}
    have hN (p : {p : Pair k // weightOf p = j.val}) :
        (Finset.univ.filter (fun u : P => γ u = p)).card = N := by
      let E (p : {p : Pair k // weightOf p = j.val}) :
          {u : P // γ u = p} ≃ {u : P // takePoint j.val u = p.val} :=
        Equiv.subtypeEquivRight fun u => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
      have hcard := Fintype.card_congr ((E p).trans ((sameFiber p.val p₀.val
        (p.property.trans p₀.property.symm)).trans (E p₀).symm))
      simpa [N,Fintype.card_subtype] using hcard
    have hU : Fintype.card P = Fintype.card {p : Pair k // weightOf p = j.val}*N := by
      have hq := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset P)
        (Finset.univ : Finset {p : Pair k // weightOf p = j.val}) γ
      simpa [hN] using hq.symm
    calc
      (∑ u : P, M j.val * loss (takePoint j.val u)) =
          ∑ p : {p : Pair k // weightOf p = j.val}, ∑ u ∈ Finset.univ.filter (fun u : P => γ u = p),
            M j.val * loss p.val := (Finset.sum_fiberwise' _ γ (fun p => M j.val * loss p.val)).symm
      _ = _ := by
        simp only [Finset.sum_const,Nat.nsmul_eq_mul,hN]
        rw [hU,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [hM,Nat.card_eq_fintype_card]
        ring
  have equivalent : (∑ j : Fin (k+1), ∑ p : {p : Pair k // weightOf p = j.val}, loss p.val) =
      ∑ p : Pair k, loss p := by
    let index (p : Pair k) : Fin (k+1) := ⟨weightOf p, by
      unfold weightOf
      exact Nat.lt_succ_of_le (card_finset_fin_le _)⟩
    let e : Pair k ≃ (j : Fin (k+1)) × {p : Pair k // weightOf p = j.val} :=
      ⟨fun p => ⟨index p,⟨p,rfl⟩⟩,fun p => p.2.val,fun _ => rfl,fun ⟨j,p⟩ => by
        apply Sigma.ext (Fin.ext p.property)
        have helper (i j' : Fin (k+1)) (e : i=j') (u : {p : Pair k // weightOf p = i.val})
            (v : {p : Pair k // weightOf p = j'.val}) (hv : u.val = v.val) : HEq u v := by
          subst j'
          exact heq_of_eq (Subtype.ext hv)
        exact helper _ _ (Fin.ext p.property) _ _ rfl⟩
    let H : ((j : Fin (k+1)) × {p : Pair k // weightOf p = j.val}) → Nat := fun p => loss p.2.val
    calc
      _ = ∑ p, H p := (Fintype.sum_sigma H).symm
      _ = _ := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have total : (∑ u : P, L u) = Fintype.card P * ∑ p : Pair k, loss p := by
    unfold L
    rw [Finset.sum_comm]
    simp only [fiber,← Finset.mul_sum,equivalent]
  by_contra! h
  have g := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset P))
    (Finset.univ_nonempty_iff.mpr ⟨Equiv.refl _,fun _ => 0⟩) (fun u _ => h u)
  rw [total] at g
  simpa using g

def Good (n : Nat) (G : List Gate) : Prop :=
  Basis G ∧ ReadsBack n ⟨G,0⟩

theorem good_nil (n : Nat) : Good n [] := by
  constructor <;> simp [Basis,FanInTwo,ReadsBack]

theorem good_app {n : Nat} {G H : List Gate} (hG : Good n G)
    (hH : Good (n+G.length) H) : Good n (G++H) := by
  obtain ⟨hb,hr⟩ := hG
  obtain ⟨hb',hr'⟩ := hH
  constructor
  · intro g hg
    exact (List.mem_append.mp hg).elim (hb g) (hb' g)
  · intro j hj i hi
    change j < (G++H).length at hj
    change i ∈ ((G++H).getD j ⟨.or,[]⟩).inputs at hi
    by_cases hj' : j<G.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      simp only [List.length_append] at hj
      have h := hr' (j-G.length) (show j-G.length<H.length by omega) i hi
      omega

theorem good_gate {n : Nat} {g : Gate} (hg : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hl : g.inputs.length ≤ 2) (hr : ∀ i ∈ g.inputs, i < n) : Good n [g] := by
  constructor
  · intro g' hg'
    have he : g'=g := List.mem_singleton.mp hg'
    subst g'
    exact ⟨by rcases hg with h|h|h <;> simp [h],hl⟩
  · intro j hj i hi
    change j<1 at hj
    have hj' : j=0 := by omega
    subst j
    simpa using hr i hi

def Step (n : Nat) (G H : List Gate) (a b : Nat) : Prop :=
  ∃ T : List Gate, H=G++T ∧ Good (n+G.length) T ∧ T.length≤a ∧ Negs T≤b

theorem step_nil (n : Nat) (G : List Gate) : Step n G G 0 0 :=
  ⟨[],by simp,good_nil _,by simp,le_rfl⟩

theorem step_le {n a b A B : Nat} {G H : List Gate} (h : Step n G H a b)
    (ha : a≤A) (hb : b≤B) : Step n G H A B := by
  obtain ⟨T,rfl,ht,hl,hn⟩ := h
  exact ⟨T,rfl,ht,hl.trans ha,hn.trans hb⟩

theorem step_app {n a b a' b' : Nat} {G H J : List Gate}
    (h : Step n G H a b) (h' : Step n H J a' b') : Step n G J (a+a') (b+b') := by
  obtain ⟨T,rfl,ht,hl,hn⟩ := h
  obtain ⟨U,rfl,hu,hl',hn'⟩ := h'
  have he : n+(G++T).length = n+G.length+T.length := by simp [Nat.add_assoc]
  rw [he] at hu
  exact ⟨T++U,by simp [List.append_assoc],good_app ht hu,
    by simpa using Nat.add_le_add hl hl',by rw [neg_append]; exact Nat.add_le_add hn hn'⟩

theorem step_prefix {n a b : Nat} {G H : List Gate} (h : Step n G H a b) : G <+: H := by
  obtain ⟨T,rfl,_,_,_⟩ := h
  exact ⟨T,rfl⟩

def Has {X : Type} (I : X → List Bool) (n : Nat) (G : List Gate) (f : X → Bool) : Prop :=
  ∃ i < n+G.length, ∀ x, (values G (I x)).getD i false = f x

theorem has_prefix {X : Type} {I : X → List Bool} {n : Nat} {G H : List Gate} {f : X → Bool}
    (hI : ∀ x, (I x).length=n) (h : G <+: H) (hf : Has I n G f) : Has I n H f := by
  obtain ⟨T,rfl⟩ := h
  obtain ⟨i,hi,hs⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun x => ?_⟩
  rw [old _ _ _ _ (by simpa only [hI] using hi),hs]

theorem has_eq {X : Type} {I : X → List Bool} {n : Nat} {G : List Gate} {f g : X → Bool}
    (hf : Has I n G f) (he : ∀ x, f x=g x) : Has I n G g := (funext he) ▸ hf

theorem mapHas {X : Type} (I : X → List Bool) (n : Nat) (G : List Gate) (L : List (X → Bool))
    (h : ∀ f ∈ L, Has I n G f) :
    ∃ T : List Nat, T.length=L.length ∧ (∀ i ∈ T, i<n+G.length) ∧
      ∀ x, T.map (fun i => (values G (I x)).getD i false) = L.map (fun f => f x) := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl⟩
  | cons f L ih =>
    obtain ⟨i,hi,hs⟩ := h f List.mem_cons_self
    obtain ⟨T,ht,hb,hd⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    refine ⟨i::T,by simp [ht],?_,fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact hi
      · exact hb j h
    · simp only [List.map_cons,hs x,hd x]

theorem addGate {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    (G : List Gate) (op : GateOp) (hop : op = .and ∨ op = .or ∨ op = .not)
    (L : List (X → Bool)) (hl : L.length ≤ 2) (hL : ∀ f ∈ L, Has I n G f) :
    ∃ H, Step n G H 1 (Negs [⟨op,[]⟩]) ∧
      Has I n H (fun x => op.eval (L.map (fun f => f x))) := by
  obtain ⟨T,ht,hw,hs⟩ := mapHas I n G L hL
  let g : Gate := ⟨op,T⟩
  have hg := good_gate (g := g) hop (ht ▸ hl : T.length ≤ 2) hw
  refine ⟨G++[g], ⟨[g],rfl,hg,le_rfl,?_⟩, ⟨n+G.length,by simp,fun x => ?_⟩⟩
  · classical
    rw [neg_single,neg_single]
  · nth_rw 1 [← hI x]
    rw [fresh]
    change op.eval (T.map (fun i => (values G (I x)).getD i false)) = _
    rw [hs]

theorem addAnd {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {A B : X → Bool} (hA : Has I n G A) (hB : Has I n G B) :
    ∃ H, Step n G H 1 0 ∧ Has I n H (fun x => A x && B x) := by
  simpa [GateOp.eval,Negs,PEqualNP.NotBracket.notCount] using addGate hI G .and (Or.inl rfl) [A,B] (by simp)
    (by intro f hf; simp at hf; rcases hf with rfl|rfl <;> assumption)

theorem addOr {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {A B : X → Bool} (hA : Has I n G A) (hB : Has I n G B) :
    ∃ H, Step n G H 1 0 ∧ Has I n H (fun x => A x || B x) := by
  simpa [GateOp.eval,Negs,PEqualNP.NotBracket.notCount] using addGate hI G .or (Or.inr (Or.inl rfl)) [A,B] (by simp)
    (by intro f hf; simp at hf; rcases hf with rfl|rfl <;> assumption)

theorem addNot {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {A : X → Bool} (hA : Has I n G A) :
    ∃ H, Step n G H 1 1 ∧ Has I n H (fun x => !(A x)) := by
  simpa [GateOp.eval,Negs,PEqualNP.NotBracket.notCount] using addGate hI G .not (Or.inr (Or.inr rfl)) [A] (by simp)
    (by intro f hf; have h := List.mem_singleton.mp hf; subst f; exact hA)

theorem addConstants {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    (G : List Gate) :
    ∃ H, Step n G H 2 0 ∧ Has I n H (fun _ => false) ∧ Has I n H (fun _ => true) := by
  obtain ⟨H,h,h₀⟩ := addGate hI G .or (Or.inr (Or.inl rfl)) [] (by simp) (by simp)
  obtain ⟨J,j,h₁⟩ := addGate hI H .and (Or.inl rfl) [] (by simp) (by simp)
  have e₀ : Step n G H 1 0 := h
  have e₁ : Step n H J 1 0 := j
  exact ⟨J,step_app e₀ e₁,has_prefix hI (step_prefix e₁) h₀,h₁⟩

theorem addCombo {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {A B D : X → Bool} (hA : Has I n G A) (hB : Has I n G B)
    (hD : Has I n G D) :
    ∃ H, Step n G H 2 0 ∧ Has I n H (fun x => (A x && B x) || D x) := by
  obtain ⟨H,h,hAB⟩ := addAnd hI hA hB
  obtain ⟨J,j,hABD⟩ := addOr hI hAB (has_prefix hI (step_prefix h) hD)
  exact ⟨J,step_app h j,hABD⟩

theorem addSelect {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {C A B : X → Bool} (hC : Has I n G C) (hNC : Has I n G (fun x => !(C x)))
    (hA : Has I n G A) (hB : Has I n G B) :
    ∃ H, Step n G H 3 0 ∧ Has I n H (fun x => if C x then A x else B x) := by
  obtain ⟨H,h,hCA⟩ := addAnd hI hC hA
  obtain ⟨J,j,hCAB⟩ := addCombo hI (has_prefix hI (step_prefix h) hNC)
    (has_prefix hI (step_prefix h) hB) hCA
  refine ⟨J,step_app h j,has_eq hCAB ?_⟩
  intro x
  cases hc : C x <;> simp [hc]

theorem addMany {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    (G : List Gate) (p c : Nat) (F : Nat → X → Bool)
    (h : ∀ i<p, ∀ H : List Gate, G <+: H → ∃ J, Step n H J c 0 ∧ Has I n J (F i)) :
    ∃ H, Step n G H (c*p) 0 ∧ ∀ i<p, Has I n H (F i) := by
  induction p with
  | zero => exact ⟨G,by simpa using step_nil n G,by simp⟩
  | succ p ih =>
    obtain ⟨H,hH,hP⟩ := ih (fun i hi => h i (Nat.lt.step hi))
    obtain ⟨J,hJ,hp⟩ := h p (Nat.lt_succ_self p) H (step_prefix hH)
    refine ⟨J,by simpa [Nat.mul_succ] using step_app hH hJ,fun i hi => ?_⟩
    by_cases he : i=p
    · simpa [he] using hp
    · exact has_prefix hI (step_prefix hJ) (hP i (by omega))

def rankPrefix {k : Nat} (t : Nat) (p : Pair k) : Nat :=
  (Finset.univ.filter (fun i : Fin k => i.val<t ∧ hit p i=true)).card

theorem rankPrefix_succ {k : Nat} (t : Fin k) (p : Pair k) :
    rankPrefix (t.val+1) p = rankPrefix t.val p + (hit p t).toNat := by
  let S := Finset.univ.filter (fun i : Fin k => i.val<t.val ∧ hit p i=true)
  have hn : t ∉ S := by simp [S]
  have he : Finset.univ.filter (fun i : Fin k => i.val < t.val+1 ∧ hit p i=true) =
      if hit p t then insert t S else S := by
    ext i
    by_cases he : i=t
    · subst i; cases hv : hit p t <;> simp [S,hv]
    · have ht : i ≤ t ↔ i < t := ⟨fun h => lt_of_le_of_ne h he,le_of_lt⟩
      cases hh : hit p t <;> simp [S,he,ht,hh]
  change (Finset.univ.filter _).card = S.card + _
  rw [he]
  cases hv : hit p t <;> simp [hv,Finset.card_insert_of_notMem hn]

theorem level_step (a i : Nat) (b : Bool) :
    (b && decide (i≤a) || decide (i+1≤a)) = decide (i+1≤a+b.toNat) := by
  cases b
  · simp [Bool.toNat]
  · have he : i+1≤a+1 ↔ i≤a := by omega
    by_cases ha : i≤a
    · simp [Bool.toNat,he,ha]
    · have hb : ¬i+1≤a := by omega
      simp [Bool.toNat,he,ha,hb]

theorem rank_nets (k : Nat) :
    ∃ G, Step (2*k) [] G (2+k+2*k*k) 0 ∧
      Has input (2*k) G (fun (_ : Pair k) => false) ∧ Has input (2*k) G (fun (_ : Pair k) => true) ∧
      ∀ i : Nat, 0 < i → i ≤ k → Has input (2*k) G (fun p : Pair k => decide (i≤weightOf p)) := by
  have hi : ∀ p : Pair k, (input p).length=2*k := inp_length
  obtain ⟨G,hG,hF,hT⟩ := addConstants hi []
  let Q (i : Nat) (p : Pair k) := if h : i < k then hit p ⟨i,h⟩ else false
  obtain ⟨H,hH,hQ⟩ : ∃ H, Step (2*k) G H (1*k) 0 ∧ ∀ i<k, Has input (2*k) H (Q i) := by
    apply addMany hi G k 1 Q
    intro i h J hJ
    let j : Fin k := ⟨i,h⟩
    have hL : Has input (2*k) [] (fun p : Pair k => p.1 j) :=
      ⟨i,by simp; omega,fun p => inValue_left p j⟩
    have hR : Has input (2*k) [] (fun p : Pair k => p.2 j) :=
      ⟨k+i,by simp; omega,fun p => inValue_right p j⟩
    have hp : [] <+: J := ⟨J,rfl⟩
    obtain ⟨U,hU,hV⟩ := addAnd hi (has_prefix hi hp hL) (has_prefix hi hp hR)
    exact ⟨U,hU,has_eq hV (fun p => by simp [Q,h,hit,j])⟩
  have hlevels (t : Nat) (ht : t≤k) :
      ∃ J, Step (2*k) H J (2*k*t) 0 ∧
        ∀ i : Nat, 0 < i → i ≤ k → Has input (2*k) J (fun p : Pair k => decide (i≤rankPrefix t p)) := by
    induction t with
    | zero =>
      refine ⟨H,by simpa using step_nil (2*k) H,fun i h₁ _ => ?_⟩
      exact has_eq (has_prefix hi (step_prefix hH) hF) (fun p => by
        simp [rankPrefix,Nat.ne_of_gt h₁])
    | succ t ih =>
      obtain ⟨J,hJ,hP⟩ := ih (by omega)
      have ht' : t < k := by omega
      let j : Fin k := ⟨t,ht'⟩
      have hr : Has input (2*k) J (fun p : Pair k => hit p j) :=
        has_eq (has_prefix hi (step_prefix hJ) (hQ t ht')) (fun p => by simp [Q,ht',j])
      let F (i : Nat) (p : Pair k) := decide (i+1≤rankPrefix (t+1) p)
      have hu (i : Nat) (h : i<k) (U : List Gate) (hU : J <+: U) :
          ∃ V, Step (2*k) U V 2 0 ∧ Has input (2*k) V (F i) := by
        have hp : Has input (2*k) J (fun p : Pair k => decide (i≤rankPrefix t p)) := by
          by_cases hz : i=0
          · exact has_eq (has_prefix hi ((step_prefix hH).trans (step_prefix hJ)) hT) (fun p => by simp [hz])
          · exact hP i (by omega) (by omega)
        obtain ⟨V,hV,hV'⟩ := addCombo hi (has_prefix hi hU hr) (has_prefix hi hU hp)
          (has_prefix hi hU (hP (i+1) (by omega) (by omega)))
        refine ⟨V,hV,has_eq hV' (fun p => ?_)⟩
        have hS : rankPrefix (t+1) p = rankPrefix t p + (hit p j).toNat := rankPrefix_succ j p
        simp only [F,hS,level_step]
      obtain ⟨V,hV,hW⟩ := addMany hi J k 2 F hu
      refine ⟨V,?_,fun i h₁ h₂ => ?_⟩
      · simpa [Nat.mul_succ] using step_app hJ hV
      · simpa only [F,show i-1+1=i by omega] using hW (i-1) (by omega)
  obtain ⟨J,hJ,hB⟩ := hlevels k le_rfl
  have hZH := step_app hG hH
  have hZJ : Step (2*k) [] J (2+k+2*k*k) 0 := by
    simpa using step_app hZH hJ
  have hGJ := (step_prefix hH).trans (step_prefix hJ)
  refine ⟨J,hZJ,has_prefix hi hGJ hF,has_prefix hi hGJ hT,fun i hp hq => ?_⟩
  refine has_eq (hB i hp hq) (fun p => ?_)
  have he : rankPrefix k p = weightOf p := by simp [rankPrefix,weightOf,Fin.isLt]
  rw [he]

def oddBit (q : Nat) : Bool := decide (q % 2 = 1)

theorem odd_add (q m : Nat) :
    oddBit (q+m) = if oddBit m then !(oddBit q) else oddBit q := by
  unfold oddBit
  by_cases hq : q % 2 = 1 <;> by_cases hm : m % 2 = 1 <;> simp [hq,hm] <;> omega

theorem folded (m i q : Nat) :
    (decide (i≤q) && !(decide (m≤q)) || decide (m+i≤q)) =
      decide (i ≤ if m≤q then q-m else q) := by
  by_cases h : m≤q
  · simp [h]; omega
  · have hn : ¬ m+i≤q := by omega
    simp [h,hn]

theorem decodeZero {X : Type} {I : X → List Bool} {n b : Nat} {G : List Gate} {q : X → Nat}
    (hq : ∀ x,q x ≤ 0) (hF : Has I n G (fun _ => false)) (hT : Has I n G (fun _ => true)) :
    ∃ H, Step n G H (10*0) b ∧ Has I n H (fun x => oddBit (q x)) ∧
      Has I n H (fun x => !(oddBit (q x))) := by
  have he (x : X) : q x=0 := Nat.eq_zero_of_le_zero (hq x)
  exact ⟨G,step_le (step_nil n G) (by omega) (Nat.zero_le _),
    has_eq hF (fun x => by simp [he,oddBit]),has_eq hT (fun x => by simp [he,oddBit])⟩

theorem decodeRank {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    (b p : Nat) (G : List Gate) (q : X → Nat) (hB : p < 2^b) (hq : ∀ x, q x≤p)
    (hF : Has I n G (fun _ => false)) (hT : Has I n G (fun _ => true))
    (hLev : ∀ i : Nat, 0 < i → i ≤ p → Has I n G (fun x => decide (i≤q x))) :
    ∃ H, Step n G H (10*p) b ∧ Has I n H (fun x => oddBit (q x)) ∧
      Has I n H (fun x => !(oddBit (q x))) := by
  induction b generalizing p G q with
  | zero =>
    have hp : p=0 := by simpa using hB
    subst p
    exact decodeZero hq hF hT
  | succ b ih =>
    by_cases hp : p=0
    · subst p; exact decodeZero hq hF hT
    let m := (p+1)/2
    let r := p-m
    have hm : 0 < m ∧ m ≤ p := by dsimp [m]; omega
    have hhalf : m ≤ r+1 ∧ 2*r≤p := by dsimp [r,m]; omega
    have hr : r < 2^b := by rw [pow_succ] at hB; omega
    let C : X → Bool := fun x => decide (m≤q x)
    let q' : X → Nat := fun x => if m≤q x then q x-m else q x
    have hq' (x : X) : q' x ≤ r := by
      have := hq x
      unfold q'
      dsimp [r] at *
      split <;> omega
    have hC : Has I n G C := hLev m hm.1 hm.2
    obtain ⟨H,hH,hNC⟩ := addNot hI hC
    let F (i : Nat) (x : X) := decide (i+1≤q' x)
    have hf (i : Nat) (hi : i<r) (U : List Gate) (hU : H <+: U) :
        ∃ V, Step n U V 2 0 ∧ Has I n V (F i) := by
      have hGU := (step_prefix hH).trans hU
      obtain ⟨V,hV,hv⟩ := addCombo hI
        (has_prefix hI hGU (hLev (i+1) (by omega) (by dsimp [r] at hi; omega)))
        (has_prefix hI hU hNC)
        (has_prefix hI hGU (hLev (m+(i+1)) (by omega) (by dsimp [r] at hi; omega)))
      exact ⟨V,hV,has_eq hv (fun x => folded m (i+1) (q x))⟩
    obtain ⟨J,hJ,hW⟩ := addMany hI H r 2 F hf
    have hGJ := (step_prefix hH).trans (step_prefix hJ)
    have hLift (i : Nat) (h₁ : 0 < i) (h₂ : i ≤ r) : Has I n J (fun x => decide (i≤q' x)) := by
      simpa only [F,show i-1+1=i by omega] using hW (i-1) (by omega)
    obtain ⟨K,hK,hP,hQ⟩ := ih r J q' hr hq' (has_prefix hI hGJ hF)
      (has_prefix hI hGJ hT) hLift
    let A (x : X) := if oddBit m then !(oddBit (q' x)) else oddBit (q' x)
    let B (x : X) := if oddBit m then oddBit (q' x) else !(oddBit (q' x))
    have hA : Has I n K A := by
      cases e : oddBit m
      · simpa [A,e] using hP
      · simpa [A,e] using hQ
    have hB' : Has I n K B := by
      cases e : oddBit m
      · simpa [B,e] using hQ
      · simpa [B,e] using hP
    have hCJ := has_prefix hI (hGJ.trans (step_prefix hK)) hC
    have hC' := has_prefix hI ((step_prefix hJ).trans (step_prefix hK)) hNC
    obtain ⟨U,hU,hu⟩ := addSelect hI hCJ hC' hA hP
    have hKU := step_prefix hU
    obtain ⟨V,hV,hv⟩ := addSelect hI (has_prefix hI hKU hCJ) (has_prefix hI hKU hC')
      (has_prefix hI hKU hB') (has_prefix hI hKU hQ)
    have key (x : X) : (if C x then A x else oddBit (q' x)) = oddBit (q x) := by
      by_cases h : m≤q x
      · have he : q' x + m=q x := by dsimp [q']; rw [if_pos h]; omega
        simpa only [C,decide_eq_true h,if_true,A,he] using (odd_add (q' x) m).symm
      · simp [C,A,q',h]
    refine ⟨V,?_,has_eq (has_prefix hI (step_prefix hV) hu) key, has_eq hv (fun x => ?_)⟩
    · have total := step_app (step_app (step_app (step_app hH hJ) hK) hU) hV
      apply step_le total
      · have e : 2*r≤p := hhalf.2
        omega
      · omega
    · have h := congrArg Bool.not (key x)
      cases hc : C x <;> cases ho : oddBit m <;> simpa [hc,ho,A,B] using h

def runNum (g : Nat → Bool) (j : Nat) : Nat :=
  (boundary j (fun i => g i ≠ g (i+1))).card

theorem runNum_le (g : Nat → Bool) (j : Nat) : runNum g j≤j := by
  unfold runNum boundary
  simpa using Finset.card_filter_le (s := Finset.range j) (p := fun i => g i ≠ g (i+1))

theorem runNum_mono (g : Nat → Bool) : Monotone (runNum g) := by
  intro i j h
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.range_mono h (Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩

theorem runNum_succ (g : Nat → Bool) (j : Nat) :
    runNum g (j+1) = runNum g j + (if g j = g (j+1) then 0 else 1) := by
  have hn : j ∉ (Finset.range j).filter (fun i => g i ≠ g (i+1)) := by simp
  by_cases he : g j = g (j+1) <;>
    simp [runNum,boundary,Finset.range_add_one,Finset.filter_insert,he,Finset.card_insert_of_notMem hn]

theorem runNum_parity (g : Nat → Bool) (j : Nat) :
    g j = if g 0 then !(oddBit (runNum g j)) else oddBit (runNum g j) := by
  induction j with
  | zero => cases h : g 0 <;> simp [h,runNum,boundary,oddBit]
  | succ j ih =>
    rw [runNum_succ]
    by_cases h : g j = g (j+1)
    · rw [if_pos h,Nat.add_zero,← h]
      exact ih
    · have he : g (j+1) = !(g j) := by
        cases h₀ : g j <;> cases h₁ : g (j+1) <;> simp_all
      rw [if_neg h,odd_add,he,ih]
      cases h₀ : g 0 <;> simp [h₀,oddBit]

theorem rank_le {k : Nat} (x : Pair k) : weightOf x≤k :=
  card_finset_fin_le _

theorem upper_proof (k b : Nat) (g : Nat → Bool) (hb : runNum g k < 2^b) :
    ∃ G u v, Good (2*k) G ∧ Negs G ≤ b ∧ u < 2*k+G.length ∧ v < 2*k+G.length ∧
      G.length ≤ 8*(k+1)^2 ∧ ∀ p : Pair k,
        ((values G (input p)).getD u false,(values G (input p)).getD v false) =
        (g (weightOf p),!(g (weightOf p))) := by
  have hi : ∀ p : Pair k, (input p).length=2*k := inp_length
  obtain ⟨G,hG,hF,hT,hLev⟩ := rank_nets k
  let q : Pair k → Nat := fun p => runNum g (weightOf p)
  have hq (x : Pair k) : q x ≤ runNum g k := runNum_mono g (rank_le x)
  have hL (i : Nat) (h₁ : 0 < i) (h₂ : i≤runNum g k) : Has input (2*k) G (fun p => decide (i≤q p)) := by
    have e : ∃ j, i≤runNum g j := ⟨k,h₂⟩
    let t := Nat.find e
    have ht : t≤k := Nat.find_min' e h₂
    have hh (p : Pair k) : i≤q p ↔ t ≤ weightOf p :=
      ⟨Nat.find_min' e,fun h => (Nat.find_spec e).trans (runNum_mono g h)⟩
    have hw : Has input (2*k) G (fun p : Pair k => decide (t≤weightOf p)) := by
      by_cases he : t=0
      · exact has_eq hT (fun p => by simp [he])
      · exact hLev t (by omega) ht
    exact has_eq hw (fun p => by simp [hh p])
  obtain ⟨H,hH,hP,hN⟩ := decodeRank hi b (runNum g k) G q hb hq hF hT hL
  have SZ := step_app hG hH
  obtain ⟨L,hL',hg,hlen,hn⟩ := SZ
  simp only [List.nil_append,List.length_nil,Nat.add_zero,Nat.zero_add] at hL' hg hn
  have hlen' : H.length ≤ 8*(k+1)^2 := by
    rw [hL']
    have hA := runNum_le g k
    nlinarith [Nat.zero_le (k*k)]
  have hOut (p : Pair k) : g (weightOf p) = if g 0 then !(oddBit (q p)) else oddBit (q p) :=
    runNum_parity g (weightOf p)
  have hPos : Has input (2*k) H (fun p : Pair k => g (weightOf p)) := by
    cases he : g 0
    · exact has_eq hP (fun p => by simpa [he] using (hOut p).symm)
    · exact has_eq hN (fun p => by simpa [he] using (hOut p).symm)
  have hNeg : Has input (2*k) H (fun p : Pair k => !(g (weightOf p))) := by
    cases he : g 0
    · exact has_eq hN (fun p => by simp [hOut p,he])
    · exact has_eq hP (fun p => by simp [hOut p,he])
  obtain ⟨u,hu,hU⟩ := hPos
  obtain ⟨v,hv,hV⟩ := hNeg
  exact ⟨H,u,v,hL'.symm ▸ hg,hL'.symm ▸ hn,hu,hv,hlen',fun p => Prod.ext (hU p) (hV p)⟩

def multiplicity (k j : Nat) : Nat := (k.choose j)*3^(k-j)

def tapPair {k : Nat} (G : List Gate) (u v : Nat) (p : Pair k) : Bool × Bool :=
  let W := values G (input p)
  (W.getD u false,W.getD v false)

def penalty {k : Nat} (G : List Gate) (u v : Nat) (f : Nat → Bool) (w : Nat → Nat)
    (p : Pair k) : Nat :=
  if tapPair G u v p = (f (weightOf p),!(f (weightOf p))) then 0 else w (weightOf p)

def gCost (k : Nat) (g f : Nat → Bool) (w : Nat → Nat) : Nat :=
  ∑ j : Fin (k+1), if g j.val = f j.val then 0 else multiplicity k j.val * w j.val

theorem lower_proof (k b : Nat) (f : Nat → Bool) (w : Nat → Nat)
    (G : List Gate) (u v : Nat) (hg : Basis G) (hb : Negs G ≤ b) :
    ∃ g, runNum g k < 2^b ∧ gCost k g f w ≤ ∑ p : Pair k, penalty G u v f w p := by
  classical
  obtain ⟨a,ha⟩ := average_chain k (penalty G u v f w) (multiplicity k) (fun j => (countRank k j).symm)
  let x : Nat → List Bool := fun i => input (takePoint i a)
  let ps : Nat → List Bool := fun i => values G (x i)
  letI : DecidablePred (fun i => ¬lw (ps i) (ps (i+1))) := fun _ => Classical.propDecidable _
  let disp := displays ps u v
  let g := paint disp (first disp k)
  have hD : (boundary k (fun i => ¬lw (ps i) (ps (i+1)))).card+1 ≤ 2^b := by
    exact (circuit_bound G k x hg (by simp [x,inp_length]) (fun i _ => chain_mono a.1 a.2 i)).trans
      (Nat.pow_le_pow_right (by decide) hb)
  refine ⟨g,paint_bound ps u v k hD,?_⟩
  apply le_trans _ ha
  apply Finset.sum_le_sum
  intro j _
  let p := takePoint j.val a
  have hr : weightOf p=j.val := chain_rank a.1 a.2 _ (by have := j.isLt; omega)
  change (if g j.val = f j.val then 0 else multiplicity k j.val * w j.val) ≤
    multiplicity k j.val * penalty G u v f w p
  by_cases h : tapPair G u v p = (f j.val,!(f j.val))
  · have hA : (ps j.val).getD u false = f j.val := congrArg Prod.fst h
    have hB : (ps j.val).getD v false = !(f j.val) := congrArg Prod.snd h
    have hShow : disp j.val = some (f j.val) := by
      unfold disp displays
      rw [hA,hB]
      simp
    have he : g j.val = f j.val := paint_hit disp _ _ _ hShow
    simp [he]
  · simp only [penalty,hr,if_neg h]
    split <;> simp

theorem rank_agree {k : Nat} (x y : Address k)
    [DecidablePred (fun i : Fin k => x i = true ∧ y i = true)] :
    (Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true)).card = weightOf (x,y) := by
  unfold weightOf
  congr 1
  ext i
  simp [hit]

theorem runs_agree (g : Nat → Bool) (k : Nat) [DecidablePred (fun j => g j ≠ g (j+1))] :
    ((Finset.range k).filter (fun j => g j ≠ g (j+1))).card = runNum g k := by
  unfold runNum boundary
  congr 1
  ext j
  simp

theorem cost_agree (k : Nat) (g f : Nat → Bool) (w : Nat → Nat) [DecidablePred (fun j => g j = f j)] :
    (Finset.range (k+1)).sum (fun j => if g j = f j then 0 else (k.choose j)*3^(k-j)*w j) =
      gCost k g f w := by
  unfold gCost
  let F (j : Nat) := if g j = f j then 0 else (k.choose j)*3^(k-j)*w j
  calc
    _ = ∑ j : Fin (k+1), F j.val := (Fin.sum_univ_eq_sum_range F (k+1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : g j.val = f j.val <;> simp [F,multiplicity,h]

theorem penalty_agree {k : Nat} (G : List Gate) (u v : Nat) (f : Nat → Bool) (w : Nat → Nat)
    (p : Pair k) (j : Nat) (h : j=weightOf p)
    [Decidable (tapPair G u v p = (f j, !(f j)))] :
    penalty G u v f w p = if tapPair G u v p = (f j, !(f j)) then 0 else w j := by
  subst j
  by_cases hp : tapPair G u v p = (f (weightOf p), !(f (weightOf p))) <;> simp [penalty,hp]

end PEqualNP.Outside.L_lib_2174_aux

theorem PEqualNP.Outside.L_lib_2174 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k b : Nat) (f : Nat → Bool) (weight : Nat → Nat),
  let V := Fin k → Bool
  let rank := fun x y : V => (Finset.univ.filter
    (fun i : Fin k => x i = true ∧ y i = true)).card
  let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k) C ∧
    PEqualNP.NotBracket.notCount C ≤ b ∧ u < 2*k+C.size ∧ v < 2*k+C.size
  let taps := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) (x y : V) =>
    let ws := C.wires (List.ofFn x ++ List.ofFn y)
    (ws.getD u false, ws.getD v false)
  let loss := fun C u v => Finset.univ.sum (fun x : V => Finset.univ.sum (fun y : V =>
    let j := rank x y
    if taps C u v x y = (f j, !(f j)) then 0 else weight j))
  let runsOK := fun g : Nat → Bool =>
    ((Finset.range k).filter (fun j => g j ≠ g (j+1))).card < 2^b
  let cost := fun g : Nat → Bool => (Finset.range (k+1)).sum (fun j =>
    if g j = f j then 0 else (k.choose j)*3^(k-j)*weight j)
  (∀ C u v, legal C u v → ∃ g, runsOK g ∧ cost g ≤ loss C u v) ∧
  (∀ g, runsOK g → ∃ C u v, legal C u v ∧ C.size ≤ 8*(k+1)^2 ∧
    ∀ x y, taps C u v x y = (g (rank x y), !(g (rank x y)))) := by
  intro k b f w
  dsimp only
  constructor
  · intro C u v hv
    obtain ⟨g,hg,hc⟩ := PEqualNP.Outside.L_lib_2174_aux.lower_proof k b f w C.gates u v hv.1 hv.2.2.1
    refine ⟨g,?_,?_⟩
    · rwa [PEqualNP.Outside.L_lib_2174_aux.runs_agree]
    · rw [@PEqualNP.Outside.L_lib_2174_aux.cost_agree k g f w (fun _ => Classical.propDecidable _)]
      refine hc.trans_eq ?_
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr (by ext; simp)
      intro x _
      apply Finset.sum_congr (by ext; simp)
      intro y _
      have he := @PEqualNP.Outside.L_lib_2174_aux.rank_agree k x y (fun _ => Classical.propDecidable _)
      exact @PEqualNP.Outside.L_lib_2174_aux.penalty_agree k C.gates u v f w (x,y) _ he (Classical.propDecidable _)
  · intro g hg
    have hg' : PEqualNP.Outside.L_lib_2174_aux.runNum g k < 2^b := by
      rw [← @PEqualNP.Outside.L_lib_2174_aux.runs_agree g k (fun _ => Classical.propDecidable _)]
      exact hg
    obtain ⟨G,u,v,hGood,hN,hu,hv,hSize,hOut⟩ := PEqualNP.Outside.L_lib_2174_aux.upper_proof k b g hg'
    refine ⟨⟨G,0⟩,u,v,⟨hGood.1,hGood.2,hN,hu,hv⟩,hSize,fun x y => ?_⟩
    rw [PEqualNP.Outside.L_lib_2174_aux.rank_agree]
    exact hOut (x,y)
