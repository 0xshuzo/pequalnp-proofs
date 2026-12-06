import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2424

variable {d : ℕ}

abbrev Cube (d : ℕ) := Fin d → Bool

def corr (a b : Bool) : ℤ := if a = b then 1 else -1

def face (i : Fin d) (v : Bool) (x : Cube d) : Cube d := Function.update x i v

def pairSum (i : Fin d) (f : Cube d → ℤ) (x : Cube d) : ℤ :=
  f (face i false x) + f (face i true x)

private theorem totalPair (i : Fin d) (f : Cube d → ℤ) :
    ∑ x, pairSum i f x = 2 * ∑ x, f x := by
  classical
  let e : Cube d ≃ Cube d :=
    { toFun := fun x => face i (!(x i)) x
      invFun := fun x => face i (!(x i)) x
      left_inv := by intro x; ext j; by_cases h : j = i <;> simp [face, h, Function.update]
      right_inv := by intro x; ext j; by_cases h : j = i <;> simp [face, h, Function.update] }
  have h (x : Cube d) : pairSum i f x = f x + f (e x) := by
    have same : face i (x i) x = x := Function.update_eq_self _ _
    cases h : x i <;> simp_all [pairSum, e, add_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib, e.sum_comp, two_mul]

private theorem zeroTerms {α : Type*} [Fintype α] (f : α → ℤ)
    (h : ∀ x, 0 ≤ f x) (s : ∑ x, f x = 0) (x : α) : f x = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp s x (Finset.mem_univ _)

private theorem zeroFace (i : Fin d) (f : Cube d → ℤ) (hs : ∑ x, f x = 0)
    (hn : ∀ x, 0 ≤ pairSum i f x) : ∀ x, pairSum i f x = 0 :=
  zeroTerms _ hn (by rw [totalPair, hs]; simp)

private theorem zeroSquare (i k : Fin d) (f : Cube d → ℤ) (hs : ∑ x, f x = 0)
    (hn : ∀ x, 0 ≤ pairSum i (pairSum k f) x) : ∀ x, pairSum i (pairSum k f) x = 0 :=
  zeroTerms _ hn (by rw [totalPair, totalPair, hs]; simp)

private theorem squareBits (f₀ f₁ g₀ g₁ : Bool) (hf : f₀ ≤ f₁) (hg : g₀ ≤ g₁) :
    let s := corr f₀ g₀ + corr f₁ true + corr true g₁ + corr true true
    0 ≤ s ∧ (s = 0 → f₀ = f₁) := by
  revert f₀ f₁ g₀ g₁
  decide +kernel

private theorem faceMono (i : Fin d) (x : Cube d) : face i false x ≤ face i true x := by
  intro k
  by_cases h : k = i <;> simp [face, Function.update, h]

private theorem rigidSquare (i k : Fin d) (hik : i ≠ k) (f g : Cube d → Bool)
    (mf : Monotone f) (mg : Monotone g)
    (fi : ∀ x, x i = true → f x = true) (gk : ∀ x, x k = true → g x = true)
    (hs : ∑ x, corr (f x) (g x) = 0) (x : Cube d) :
    f (face k false x) = f (face k true x) := by
  let l := fun x => corr (f x) (g x)
  let z := fun (a b : Bool) (x : Cube d) => face k b (face i a x)
  have sq (y : Cube d) : 0 ≤ pairSum i (pairSum k l) y ∧
      (pairSum i (pairSum k l) y = 0 → f (z false false y) = f (z false true y)) := by
    have gf (a : Bool) : g (z a true y) = true := gk _ (by simp [z, face])
    have ff (a : Bool) : f (z true a y) = true := fi _ (by simp [z, face, hik])
    have gm : z false false y ≤ z true false y := by
      intro j
      by_cases hj : j = k <;> by_cases hj' : j = i <;> simp [z, face, Function.update, *]
    change 0 ≤ corr (f (z false false y)) (g (z false false y)) +
        corr (f (z false true y)) (g (z false true y)) +
        (corr (f (z true false y)) (g (z true false y)) +
        corr (f (z true true y)) (g (z true true y))) ∧ _
    unfold pairSum l
    simpa only [z, gf, ff, add_assoc] using
      squareBits _ _ _ _ (mf (faceMono k (face i false y))) (mg gm)
  have eq := (sq x).2 (zeroSquare i k l hs (fun y => (sq y).1) x)
  cases h : x i with
  | false =>
    have same : face i false x = x := h ▸ Function.update_eq_self _ _
    simpa only [z, same] using eq
  | true => rw [fi _ (by simp [face, hik, h]), fi _ (by simp [face, hik, h])]

private theorem connect (f : Cube d → Bool) (x y : Cube d)
    (he : ∀ i, x i ≠ y i → ∀ z, f (face i false z) = f (face i true z)) : f x = f y := by
  classical
  have aux (s : Finset (Fin d)) : f (s.piecewise y x) = f x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert, ← ih]
      let z := s.piecewise y x
      have hh : z i = x i := by simp [z, hi]
      have self : face i (x i) z = z := hh ▸ Function.update_eq_self _ _
      change f (face i (y i) z) = f z
      apply Eq.trans _ (congrArg f self)
      cases hx : x i <;> cases hy : y i <;> first
        | rfl
        | exact he i (by simp [hx, hy]) z
        | exact (he i (by simp [hx, hy]) z).symm
  simpa using (aux Finset.univ).symm

def atom (i : Fin d) : Cube d := fun j => decide (j = i)

private theorem rigidity {R : Type*} [Fintype R] (F : R → Cube d → Bool)
    (mono : ∀ r, Monotone (F r))
    (bot : ∀ r, F r (fun _ => false) = false)
    (nonc : ∀ r, ∃ x y, F r x ≠ F r y)
    (sep : ∀ x y, x ≠ y → ∃ r, F r x ≠ F r y)
    (ort : ∀ r s, r ≠ s → ∑ x, corr (F r x) (F s x) = 0) :
    ∃ p : Fin d ≃ R, ∀ i x, F (p i) x = x i := by
  classical
  have hit (i : Fin d) : ∃ r, F r (atom i) = true := by
    obtain ⟨r,hr⟩ := sep (fun _ => false) (atom i) (by
      intro h; simpa [atom] using congrFun h i)
    exact ⟨r, by simpa [bot] using hr⟩
  choose p hp using hit
  have upper (i : Fin d) (r : R) (h : F r (atom i) = true) (x : Cube d) (hx : x i = true) :
      F r x = true := by
    have le : atom i ≤ x := by
      intro j; by_cases e : j = i <;> simp [atom, e, hx]
    exact le_antisymm (Bool.le_true _) (h ▸ mono r le)
  have uniq (i : Fin d) (r : R) (hr : F r (atom i) = true) : r = p i := by
    by_contra hn
    let f := fun x => corr (F r x) (F (p i) x)
    have hnneg (x) : 0 ≤ pairSum i f x := by
      have v : face i true x i = true := by simp [face]
      simp only [pairSum, f, upper i r hr _ v, upper i _ (hp i) _ v, corr]
      split <;> decide
    let z : Cube d := fun _ => false
    have h0 : face i false z = z := Function.update_eq_self _ _
    have h1 : face i true z i = true := by simp [face]
    have e := zeroFace i f (ort _ _ hn) hnneg z
    simp [pairSum, f, h0, upper i r hr _ h1, upper i _ (hp i) _ h1, corr, z, bot] at e
  have inj : Function.Injective p := by
    intro i k eq
    by_contra hk
    obtain ⟨r, hr⟩ := sep (atom i) (atom k) (by
      intro h; simpa [atom, hk] using congrFun h i)
    cases hi : F r (atom i) <;> cases hj : F r (atom k) <;> simp_all only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true] 
    · have e := uniq k r hj
      exact Bool.noConfusion ((hi.symm.trans (by simpa [e, ← eq] using hp i)))
    · have e := uniq i r hi
      exact Bool.noConfusion ((hj.symm.trans (by simpa [e, eq] using hp k)))
  have proj (i : Fin d) (x : Cube d) : F (p i) x = x i := by
    cases h : x i with
    | true => exact upper i _ (hp i) _ h
    | false =>
      rw [← bot (p i)]
      apply connect
      intro k hk z
      have ne : i ≠ k := by rintro rfl; exact hk h
      exact rigidSquare i k ne _ _ (mono _) (mono _) (upper i _ (hp i))
        (upper k _ (hp k)) (ort _ _ (inj.ne ne)) z
  have surj : Function.Surjective p := by
    intro r
    by_contra! h
    obtain ⟨x,y,hn⟩ := nonc r
    apply hn
    apply connect
    intro i _ z
    let f := fun x => corr (F r x) (x i)
    have hs : ∑ x, f x = 0 := by simpa only [proj, f] using ort r (p i) (Ne.symm (h i))
    have bits (a b : Bool) (le : a ≤ b) : 0 ≤ corr a false + corr b true ∧
        (corr a false + corr b true = 0 → a = b) := by revert a b; decide +kernel
    have loc (w : Cube d) : 0 ≤ pairSum i f w ∧
        (pairSum i f w = 0 → F r (face i false w) = F r (face i true w)) := by
      simpa only [pairSum, f, face, Function.update_self] using
        bits _ _ (mono r (faceMono i w))
    exact (loc z).2 (zeroFace i f hs (fun w => (loc w).1) z)
  exact ⟨Equiv.ofBijective p ⟨inj,surj⟩, proj⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

noncomputable def lamp (p : ℕ) (i : Fin p) (S : Finset (Fin p)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)

noncomputable abbrev hot {p} (i : Fin p) := lamp p i Finset.univ

noncomputable def rows {n m} (A : Fin n → Fin m → Bool) (T : Finset (Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  T.filter (fun i => ∃ j k, A i j ≠ A i k)

def Bank {n m d} (A : Fin n → Fin m → Bool) (T : Finset (Fin n)) (B : Fin m → Cube d) :=
  ∃ (H M : Circuit) (tap : Fin d → ℕ), Monotone2 H ∧ Monotone2 M ∧
    ReadsBack (n+m) H ∧ ReadsBack (n+d) M ∧ (∀ h, tap h < n+m+H.size) ∧
    M.output < n+d+M.size ∧
    (∀ j h, B j h = !((H.wires (List.replicate n false ++ hot j)).getD (tap h) false)) ∧
    ∀ i j, M.eval (hot i ++ List.ofFn (fun h =>
      !((H.wires (lamp n i (Finset.univ \ T) ++ hot j)).getD (tap h) false))) = A i j

private theorem appendLE {a b c e : List Bool} (hl : a.length = b.length)
    (hab : ∀ j, a.getD j false ≤ b.getD j false) (hce : ∀ j, c.getD j false ≤ e.getD j false)
    (j : ℕ) : (a ++ c).getD j false ≤ (b ++ e).getD j false := by
  by_cases hj : j < a.length
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (hl ▸ hj)]; exact hab _
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
    exact hce _

private theorem wireLE (C : Circuit) (hc : Monotone2 C) (u v : List Bool) (hl : u.length = v.length)
    (hv : ∀ j, u.getD j false ≤ v.getD j false) (j : ℕ) :
    (C.wires u).getD j false ≤ (C.wires v).getD j false := by
  unfold Circuit.wires
  have hop : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := fun g hg => by simpa using (hc g hg).1
  generalize C.gates = gs at hop ⊢
  induction gs generalizing u v with
  | nil => exact hv j
  | cons g gs ih =>
    simp only [List.foldl_cons]
    refine ih _ _ (by simpa using hl) ?_ (fun a ha => hop a (by simp [ha]))
    apply appendLE hl hv
    intro k
    cases k with
    | succ k => simp [List.getD]
    | zero =>
      simp only [List.getD_cons_zero, Bool.le_iff_imp]
      rcases hop g (by simp) with ho | ho
      · simp only [ho, GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, id_eq]
        exact fun hp i hi => Bool.le_iff_imp.mp (hv i) (hp i hi)
      · simp only [ho, GateOp.eval, List.any_eq_true, List.mem_map, exists_exists_and_eq_and, id_eq]
        exact fun ⟨i, hi, hp⟩ => ⟨i, hi, Bool.le_iff_imp.mp (hv i) hp⟩

private theorem fnLE {x y : Cube d} (h : x ≤ y) (j : ℕ) :
    (List.ofFn x).getD j false ≤ (List.ofFn y).getD j false := by
  by_cases hj : j < d
  · rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getD_eq_getElem _ _ (by simpa using hj)]
    simpa only [List.getElem_ofFn] using h ⟨j,hj⟩
  · rw [List.getD_eq_default, List.getD_eq_default] <;> simp <;> omega

private theorem diffSum {m : ℕ} (f g : Fin m → Bool)
    (h : 2*(Finset.univ.filter (fun j => f j ≠ g j)).card = m) : ∑ j, corr (f j) (g j) = 0 := by
  classical
  have e (j) : corr (f j) (g j) = 1 - 2 * (if f j ≠ g j then 1 else 0 : ℤ) := by
    by_cases h : f j = g j <;> simp [corr, h]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

private theorem necessary {n d} (A : Fin n → Fin (2^d) → Bool) (T : Finset (Fin n))
    (sep : ∀ j k, j ≠ k → ∃ i ∈ T, A i j ≠ A i k)
    (dist : ∀ i ∈ rows A T, ∀ k ∈ rows A T, i ≠ k →
      2*(Finset.univ.filter (fun j => A i j ≠ A k j)).card = 2^d)
    (B : Fin (2^d) → Cube d) (hb : Bank A T B) :
    (∃ p : Fin d ≃ ↥(rows A T), ∀ j h, B j h = A (p h).val j) ∧
    ∃ u, ∀ i, A i u = true → ∀ k, A i k = true := by
  classical
  obtain ⟨H,M,tap,hH,hM,_,_,_,_,base,read⟩ := hb
  let C := fun i (j : Fin (2^d)) h => !((H.wires (lamp n i (Finset.univ \ T) ++ hot j)).getD (tap h) false)
  let D := fun (i : Fin n) (x : Cube d) => M.eval (hot i ++ List.ofFn x)
  have read' (i j) : D i (C i j) = A i j := read i j
  have dm (i) : Monotone (D i) := fun x y h => wireLE M hM _ _ (by simp)
    (appendLE rfl (fun _ => le_rfl) (fnLE h)) _
  have guarded (i) (hi : i ∈ T) (j) : C i j = B j := by
    have empty : lamp n i (Finset.univ \ T) = List.replicate n false := by
      apply List.ext_getElem <;> simp [lamp]
      aesop
    funext h
    simpa only [C, empty] using (base j h).symm
  have prot (i) (hi : i ∈ T) (j) : D i (B j) = A i j := guarded i hi j ▸ read' i j
  have inj : Function.Injective B := by
    intro j k eq
    by_contra h
    obtain ⟨i,hi,ne⟩ := sep j k h
    exact ne (by rw [← prot i hi j, ← prot i hi k, eq])
  have bij := (Fintype.bijective_iff_injective_and_card B).2
    ⟨inj, by simp [Cube]⟩
  let e := Equiv.ofBijective B bij
  have enc (x : Cube d) : B (e.symm x) = x := e.apply_symm_apply x
  let F := fun (r : ↥(rows A T)) => D r.val
  have mem (r : ↥(rows A T)) : r.val ∈ T ∧ ∃ j k, A r.val j ≠ A r.val k := by
    simpa [rows] using r.property
  have row (r : ↥(rows A T)) (j) : F r (B j) = A r.val j := prot _ (mem r).1 _
  have nonc (r : ↥(rows A T)) : ∃ x y, F r x ≠ F r y := by
    obtain ⟨j,k,h⟩ := (mem r).2
    exact ⟨B j,B k,by simpa only [row] using h⟩
  have low (r : ↥(rows A T)) : F r (fun _ => false) = false := by
    by_contra! h
    have all (x : Cube d) : F r x = true := Bool.le_iff_imp.mp
      (dm r.val (show (fun _ => false) ≤ x from fun _ => Bool.false_le _)) (by simpa using h)
    obtain ⟨x,y,hxy⟩ := nonc r
    exact hxy ((all x).trans (all y).symm)
  have split (x y : Cube d) (h : x ≠ y) : ∃ r, F r x ≠ F r y := by
    obtain ⟨i,hi,hd⟩ := sep _ _ (e.symm.injective.ne h)
    let r : ↥(rows A T) := ⟨i, by
      simp only [rows, Finset.mem_filter]
      exact ⟨hi,_,_,hd⟩⟩
    exact ⟨r, by rw [← enc x, ← enc y, row, row]; exact hd⟩
  have ort (r s : ↥(rows A T)) (h : r ≠ s) : ∑ x, corr (F r x) (F s x) = 0 := by
    rw [← e.sum_comp]
    simpa only [e, Equiv.ofBijective_apply, row] using
      diffSum _ _ (dist _ r.property _ s.property (Subtype.val_injective.ne h))
  obtain ⟨p,hp⟩ := rigidity F (fun r => dm r.val) low nonc split ort
  refine ⟨⟨p,fun j h => (hp h (B j)).symm.trans (row _ _)⟩, e.symm (fun _ => false), ?_⟩
  intro i hi k
  apply Bool.le_iff_imp.mp _ hi
  rw [← read' i _, ← read' i k]
  apply dm
  intro h
  have le := wireLE H hH (List.replicate n false ++ hot (e.symm (fun _ => false)))
    (lamp n i (Finset.univ \ T) ++ hot (e.symm (fun _ => false))) (by simp [lamp])
    (appendLE (by simp [lamp]) (fun j => by by_cases h : j < n <;> simp [List.getD, h])
      (fun _ => le_rfl)) (tap h)
  have eq := (base (e.symm (fun _ => false)) h).symm.trans (congrFun (enc (fun _ => false)) h)
  have ht : (H.wires (List.replicate n false ++ hot (e.symm (fun _ => false)))).getD (tap h) false = true :=
    by simpa using eq
  have he := Bool.le_iff_imp.mp le ht
  change (!((H.wires _).getD (tap h) false)) ≤ _
  rw [he]
  exact Bool.false_le _

private theorem wireShape (C : Circuit) (x : List Bool) :
    ∃ t, C.wires x = x ++ t ∧ t.length = C.size := by
  unfold Circuit.wires Circuit.size
  induction C.gates generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨t,ht,hl⟩ := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    exact ⟨_ :: t, by simpa [List.foldl_cons, List.append_assoc] using ht, by simp [hl]⟩

private def Stored {I : Type} (b : ℕ) (X : I → List Bool) (C : Circuit) (p : I → Prop) :=
  ∃ w < b + C.size, ∀ x, (C.wires (X x)).getD w false = true ↔ p x

private theorem synthesis {I : Type} [Fintype I] (b : ℕ) (X : I → List Bool)
    (hl : ∀ x, (X x).length = b) :
    ∃ C : Circuit, Monotone2 C ∧ ReadsBack b C ∧ ∀ p : I → Prop,
      (∀ x y, p x → ¬p y → ∃ w < b, (X x).getD w false = true ∧ (X y).getD w false = false) →
      Stored b X C p := by
  classical
  let ok := fun (S : Finset (I → Prop)) => ∃ C : Circuit, Monotone2 C ∧ ReadsBack b C ∧
    ∀ f ∈ S, Stored b X C f
  let choices := Finset.univ.filter ok
  have h0 : ∅ ∈ choices := Finset.mem_filter.mpr ⟨by simp, ⟨⟨[],0⟩,by simp [Monotone2],
    by simp [ReadsBack],by simp⟩⟩
  obtain ⟨S,hS,hm⟩ := choices.exists_max_image Finset.card ⟨_,h0⟩
  obtain ⟨C,mono,back,stored⟩ := (Finset.mem_filter.mp hS).2
  have incl (f : I → Prop) (hf : ok (insert f S)) : f ∈ S := by
    by_contra h
    have le := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
    simp [Finset.card_insert_of_notMem h] at le
  have inp (w : ℕ) (hw : w < b) : (fun x => (X x).getD w false = true) ∈ S := by
    apply incl
    refine ⟨C,mono,back,?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hh
    · refine ⟨w,by omega,fun x => ?_⟩
      obtain ⟨t,ht,_⟩ := wireShape C (X x)
      rw [ht,List.getD_append _ _ _ _ (by simpa [hl] using hw)]
    · exact stored _ hh
  have gate (g : Gate) (hg : g.op = .and ∨ g.op = .or) (fan : g.inputs.length ≤ 2)
      (valid : ∀ i ∈ g.inputs, i < b + C.size) :
      (fun x => g.op.eval (g.inputs.map fun i => (C.wires (X x)).getD i false) = true) ∈ S := by
    apply incl
    let E : Circuit := ⟨C.gates ++ [g],0⟩
    have ev (x) : E.wires (X x) = C.wires (X x) ++
        [g.op.eval (g.inputs.map fun i => (C.wires (X x)).getD i false)] := by
      simp [E, Circuit.wires, List.foldl_append]
    have len (x) : (C.wires (X x)).length = b + C.size := by
      obtain ⟨t,ht,hh⟩ := wireShape C (X x); simp [ht,hl,hh]
    have size : E.size = C.size + 1 := by simp [E,Circuit.size]
    refine ⟨E,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact mono _ h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨by simpa using hg,fan⟩
    · intro j hj i hi
      change i ∈ ((C.gates ++ [g]).getD j ⟨.or,[]⟩).inputs at hi
      by_cases h : j < C.gates.length
      · rw [List.getD_append _ _ _ _ h] at hi; exact back _ h _ hi
      · have eq : j = C.gates.length := by
          change j = C.size
          change j < E.size at hj
          change ¬ j < C.size at h
          omega
        subst j
        rw [List.getD_append_right _ _ _ _ le_rfl] at hi
        exact valid _ (by simpa using hi)
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | h
      · exact ⟨b+C.size,by omega,fun x => by
          rw [ev,List.getD_append_right _ _ _ _ (by rw [len])]; simp [len]⟩
      · obtain ⟨w,hw,hf⟩ := stored f h
        exact ⟨w,by omega,fun x => by rw [ev,List.getD_append _ _ _ _ (by simpa [len] using hw)]; exact hf x⟩
  have tt : (fun _ => True) ∈ S := by
    simpa [GateOp.eval] using gate ⟨.and,[]⟩ (Or.inl rfl) (by decide) (by simp)
  have ff : (fun _ => False) ∈ S := by
    simpa [GateOp.eval] using gate ⟨.or,[]⟩ (Or.inr rfl) (by decide) (by simp)
  have both {p q : I → Prop} (hp : p ∈ S) (hq : q ∈ S) :
      (fun x => p x ∧ q x) ∈ S ∧ (fun x => p x ∨ q x) ∈ S := by
    obtain ⟨v,hv,ev⟩ := stored _ hp
    obtain ⟨w,hw,ew⟩ := stored _ hq
    simp only [List.getD] at ev ew
    constructor
    · simpa [GateOp.eval,ev,ew] using gate ⟨.and,[v,w]⟩ (Or.inl rfl) (by simp) (by simpa using And.intro hv hw)
    · simpa [GateOp.eval,ev,ew] using gate ⟨.or,[v,w]⟩ (Or.inr rfl) (by simp) (by simpa using And.intro hv hw)
  have folds {J : Type} (s : Finset J) (f : J → I → Prop) (hf : ∀ j ∈ s, f j ∈ S) :
      (fun x => ∀ j ∈ s, f j x) ∈ S ∧ (fun x => ∃ j ∈ s, f j x) ∈ S := by
    induction s using Finset.induction_on with
    | empty => simpa using And.intro tt ff
    | insert a s h ih =>
      obtain ⟨u,v⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have ha := hf a (Finset.mem_insert_self ..)
      simpa only [Finset.forall_mem_insert,Finset.exists_mem_insert] using
        And.intro (both ha u).1 (both ha v).2
  refine ⟨C,mono,back,fun p sep => stored _ ?_⟩
  let term := fun (a x : I) => ∀ j ∈ (Finset.range b).filter (fun j => (X a).getD j false = true),
    (X x).getD j false = true
  have terms (a) : term a ∈ S := (folds _ _ (fun j hj => inp j (Finset.mem_range.mp
    (Finset.mem_filter.mp hj).1))).1
  have full := (folds (Finset.univ.filter p) term (fun a _ => terms a)).2
  convert full using 1
  funext x
  apply propext
  constructor
  · exact fun hx => ⟨x,by simp [hx],fun j hj => (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨a,ha,h⟩
    by_contra hn
    obtain ⟨w,hw,ht,hf⟩ := sep a x (Finset.mem_filter.mp ha).2 hn
    exact Bool.noConfusion (hf.symm.trans (h w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw,ht⟩)))

private theorem atFn {p} (f : Fin p → Bool) (i : Fin p) : (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem front {p} (f : Fin p → Bool) (L : List Bool) (i : Fin p) :
    (List.ofFn f ++ L).getD i.val false = f i := by
  rw [List.getD_append _ _ _ _ (by simp),atFn]

private theorem rear {p b} (L : List Bool) (hl : L.length = b) (f : Fin p → Bool) (i : Fin p) :
    (L ++ List.ofFn f).getD (b+i.val) false = f i := by
  rw [List.getD_append_right _ _ _ _ (by omega),hl,Nat.add_sub_cancel_left,atFn]

private theorem eqBool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem sufficient {n d} (A : Fin n → Fin (2^d) → Bool) (T : Finset (Fin n))
    (sep : ∀ j k, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) (card : (rows A T).card = d)
    (u : Fin (2^d)) (hu : ∀ i, A i u = true → ∀ k, A i k = true) :
    ∃ B : Fin (2^d) → Cube d, Bank A T B := by
  classical
  let m := 2^d
  let p : Fin d ≃ ↥(rows A T) := Fintype.equivOfCardEq (by simpa using card.symm)
  let B : Fin m → Cube d := fun j h => A (p h).val j
  have inRows (i) (ht : i ∈ T) {j k} (ne : A i j ≠ A i k) : i ∈ rows A T := by
    simp only [rows,Finset.mem_filter]
    exact ⟨ht,j,k,ne⟩
  have zero (h) : B u h = false := by
    obtain ⟨_,j,k,ne⟩ : (p h).val ∈ T ∧ ∃ j k, A (p h).val j ≠ A (p h).val k := by
      simpa [rows] using (p h).property
    cases e : A (p h).val u with
    | false => exact e
    | true => exact (ne ((hu _ e j).trans (hu _ e k).symm)).elim
  have nz (j : Fin m) (ne : j ≠ u) : ∃ h, B j h = true := by
    obtain ⟨i,ht,hne⟩ := sep j u ne
    let r : ↥(rows A T) := ⟨i,inRows i ht hne⟩
    let h := p.symm r
    have he : (p h).val = i := congrArg Subtype.val (p.apply_symm_apply r)
    have a : A i u = false := by simpa only [B,he] using zero h
    exact ⟨h,by simpa [B,he,a] using hne⟩
  let mark := fun (o : Option (Fin n)) => List.ofFn fun i : Fin n => decide (o = some i)
  let tag := fun (i : Fin n) => if i ∈ T then none else some i
  let cut := fun (o : Option (Fin n)) (j : Fin m) (h : Fin d) =>
    match o with
    | none => B j h
    | some i => B j h && A i j
  have mark0 : mark none = List.replicate n false := by
    apply List.ext_getElem <;> simp [mark]
  have markI (i) : mark (tag i) = lamp n i (Finset.univ \ T) := by
    apply List.ext_getElem
    · simp [mark,lamp]
    · intro j hj _
      have hj' : j < n := by simpa [mark] using hj
      by_cases e : i = ⟨j,hj'⟩ <;> by_cases ht : i ∈ T <;> simp_all [mark,lamp,tag]
  let X := fun (s : Option (Fin n) × Fin m) => mark s.1 ++ hot s.2
  obtain ⟨H,hH,bH,gen⟩ := synthesis (n+m) X (by simp [X,mark,hot,lamp])
  have tapEx (h) : Stored (n+m) X H (fun s => cut s.1 s.2 h = false) := by
    apply gen
    rintro ⟨o,j⟩ ⟨o',k⟩ ha hb
    change cut o j h = false at ha
    change ¬cut o' k h = false at hb
    by_cases jk : j = k
    · subst k
      cases o with
      | none =>
        cases o' <;> simp_all [cut]
      | some i =>
        have ne : o' ≠ some i := by rintro rfl; exact hb ha
        refine ⟨i.val,lt_of_lt_of_le i.isLt (Nat.le_add_right ..),?_,?_⟩ <;>
          simp only [X,mark,front] <;> simp [ne]
    · refine ⟨n+j.val, by have := j.isLt; omega, ?_, ?_⟩ <;>
        simp only [X,hot,lamp,rear _ (show (mark _).length = n by simp [mark])] <;> simp [Ne.symm jk]
  choose tap bound tapVal using tapEx
  have sig (o) (j) (h) : (!((H.wires (mark o ++ hot j)).getD (tap h) false)) = cut o j h := by
    have he := tapVal h (o,j)
    change (H.wires (mark o ++ hot j)).getD (tap h) false = true ↔ cut o j h = false at he
    cases hw : (H.wires (mark o ++ hot j)).getD (tap h) false <;> cases hc : cut o j h <;> simp_all
  let Y := fun (s : Fin n × Fin m) => hot s.1 ++ List.ofFn (cut (tag s.1) s.2)
  obtain ⟨M,hM,bM,genM⟩ := synthesis (n+d) Y (by simp [Y,hot,lamp])
  have output : Stored (n+d) Y M (fun s => A s.1 s.2 = true) := by
    apply genM
    rintro ⟨i,j⟩ ⟨r,k⟩ ha hb
    change A i j = true at ha
    change ¬A r k = true at hb
    by_cases ir : i = r
    · subst r
      have hf : A i k = false := by simpa using hb
      suffices ex : ∃ h, cut (tag i) j h = true ∧ cut (tag i) k h = false by
        obtain ⟨h,hh,hk⟩ := ex
        refine ⟨n+h.val,by have := h.isLt; omega,?_,?_⟩ <;>
          simpa only [Y,rear _ (show (hot i).length = n by simp [hot,lamp])] 
      by_cases ht : i ∈ T
      · let r : ↥(rows A T) := ⟨i,inRows i ht (j := j) (k := k) (by rw [ha,hf]; decide)⟩
        have he : (p (p.symm r)).val = i := congrArg Subtype.val (p.apply_symm_apply r)
        exact ⟨p.symm r,by simp [tag,ht,cut,B,r,ha,hf]⟩
      · have ju : j ≠ u := by rintro rfl; exact hb (hu i ha k)
        obtain ⟨h,hh⟩ := nz j ju
        exact ⟨h,by simp [tag,ht,cut,hh,ha,hf]⟩
    · refine ⟨i.val,by have := i.isLt; omega,?_,?_⟩ <;>
        simp only [Y,hot,lamp,front] <;> simp [Ne.symm ir]
  obtain ⟨out,hout,ev⟩ := output
  refine ⟨B,H,⟨M.gates,out⟩,tap,hH,hM,bH,bM,bound,hout,?_,?_⟩
  · intro j h
    simpa only [mark0,cut] using (sig none j h).symm
  · intro i j
    have eq : (fun h => !((H.wires (lamp n i (Finset.univ \ T) ++ hot j)).getD (tap h) false))
        = cut (tag i) j := by funext h; rw [← markI]; exact sig _ _ _
    rw [eq]
    exact eqBool (ev (i,j))

end PEqualNP.Outside.L_lib_2424

open PEqualNP.Outside.L_lib_2424

theorem PEqualNP.Outside.L_lib_2424 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d n : ℕ), 0 < d →
  let m := 2^d
  ∀ (A : Fin n → Fin m → Bool) (T : Finset (Fin n)),
  let live := T.filter (fun i => ∃ j k, A i j ≠ A i k)
  (∀ i ∈ live, ∀ k ∈ live, i ≠ k →
    2*(Finset.univ.filter (fun j => A i j ≠ A k j)).card = m) →
  (∀ j k : Fin m, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) →
  let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
    List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
  let realizes := fun (B : Fin m → Fin d → Bool) =>
    ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin d → ℕ),
      PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+d) M ∧
      (∀ h, tap h < n+m+H.size) ∧ M.output < n+d+M.size ∧
      (∀ j, let w := H.wires (List.replicate n false ++ lit m j Finset.univ)
            ∀ h, B j h = !(w.getD (tap h) false)) ∧
      ∀ i j, let w := H.wires (lit n i (Finset.univ \ T) ++ lit m j Finset.univ)
             M.eval (lit n i Finset.univ ++ List.ofFn (fun h =>
               !(w.getD (tap h) false))) = A i j
  ((∃ B, realizes B) ↔ live.card = d ∧ ∃ u, ∀ i, A i u = true → ∀ k, A i k = true) ∧
    ∀ B, realizes B → ∃ p : Fin d ≃ ↥live, ∀ j h, B j h = A (p h).val j) := by
  intro d n _ m A T live dist sep lit realizes
  have hb (B : Fin m → Cube d) : realizes B ↔ Bank A T B := by
    simp only [realizes,lit,Bank,hot,lamp,Finset.mem_sdiff,Finset.mem_univ,true_and,and_true]
  have liveEq : live = rows A T := by ext i; simp [live,rows]
  simp only [hb,liveEq]
  have dist' : ∀ i ∈ rows A T, ∀ k ∈ rows A T, i ≠ k →
      2*(Finset.univ.filter (fun j => A i j ≠ A k j)).card = 2^d := by
    intro i hi k hk ne
    convert dist i (liveEq ▸ hi) k (liveEq ▸ hk) ne using 1
    congr!
  have nec := necessary A T sep dist'
  refine ⟨⟨?_,?_⟩,fun B hb => (nec B hb).1⟩
  · rintro ⟨B,hb⟩
    obtain ⟨⟨p,_⟩,hu⟩ := nec B hb
    exact ⟨by simpa using (Fintype.card_congr p).symm,hu⟩
  · rintro ⟨hc,u,hu⟩
    exact sufficient A T sep hc u hu
