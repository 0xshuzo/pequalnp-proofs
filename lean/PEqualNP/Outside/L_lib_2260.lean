import PEqualNP.Defs
import Mathlib.Analysis.Real.Sqrt

namespace PEqualNP.Outside.L_lib_2260

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private abbrev Query (n m : ℕ) := Fin n × Fin m

private def val {n m : ℕ} (g : List Gate) (i : ℕ) (x : Query n m) : Bool :=
  (Circuit.wires ⟨g,0⟩ (PEqualNP.Represents.oneEach x.1 x.2)).getD i false

private lemma wire_len (g : List Gate) (x : List Bool) :
    (Circuit.wires ⟨g,0⟩ x).length = x.length+g.length := by
  induction g generalizing x with
  | nil => simp [Circuit.wires]
  | cons a g ih =>
    simp only [Circuit.wires, List.foldl_cons]
    change (Circuit.wires ⟨g,0⟩ (x ++ [_])).length = _
    rw [ih]
    simp
    omega

private lemma wire_get (g : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (Circuit.wires ⟨g,0⟩ x).getD i false = x.getD i false := by
  induction g generalizing x with
  | nil => rfl
  | cons a g ih =>
    change (Circuit.wires ⟨g,0⟩ (x++[_])).getD i false = _
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

private lemma val_old {n m : ℕ} (p q : List Gate) (i : ℕ)
    (hi : i < n+m+p.length) (x : Query n m) : val (p++q) i x = val p i x := by
  unfold val Circuit.wires
  rw [List.foldl_append]
  apply wire_get
  change i < (Circuit.wires ⟨p,0⟩ (PEqualNP.Represents.oneEach x.1 x.2)).length
  simpa [wire_len, PEqualNP.Represents.oneEach] using hi

private lemma val_gate {n m : ℕ} (p : List Gate) (g : Gate) (x : Query n m) :
    val (p++[g]) (n+m+p.length) x = g.op.eval (g.inputs.map (fun i => val p i x)) := by
  have h : (Circuit.wires ⟨p,0⟩ (PEqualNP.Represents.oneEach x.1 x.2)).length =
      n+m+p.length := by simp [wire_len, PEqualNP.Represents.oneEach]
  simp only [val, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
  rw [← h]
  simp

private def legal (N : ℕ) (g : List Gate) : Prop :=
  (∀ z ∈ g, (z.op = .and ∨ z.op = .or) ∧ z.inputs.length ≤ 2) ∧ ReadsBack N ⟨g,0⟩

private lemma legal_push {N : ℕ} {p : List Gate} (hp : legal N p) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (hb : ∀ i ∈ g.inputs, i < N+p.length) : legal N (p++[g]) := by
  refine ⟨?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hp.1 z hz
    · rw [List.mem_singleton] at hz
      exact hz ▸ hg
  · intro j hj i hi
    change i ∈ ((p++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j < p.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hp.2 j h i hi
    · have he : j = p.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      exact hb i hi

private def Has {n m : ℕ} (p : List Gate) (i : ℕ) (f : Query n m → Bool) : Prop :=
  i < n+m+p.length ∧ ∀ x, val p i x = f x

private lemma keep {n m : ℕ} {p : List Gate} {i : ℕ} {f : Query n m → Bool}
    (h : Has p i f) (q : List Gate) : Has (p++q) i f := by
  refine ⟨?_,fun x => (val_old p q i h.1 x).trans (h.2 x)⟩
  have hb := h.1
  simp only [List.length_append]
  omega

private lemma left_wire {n m : ℕ} (p : List Gate) (i : Fin n) :
    Has p i.val (fun x : Query n m => decide (i = x.1)) := by
  refine ⟨by have := i.isLt; omega, ?_⟩
  intro x
  unfold val
  rw [wire_get p _ _ (by simp [PEqualNP.Represents.oneEach]; have := i.isLt; omega)]
  simp only [PEqualNP.Represents.oneEach]
  rw [List.getD_append _ _ _ _ (by simpa using i.isLt)]
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

private lemma right_wire {n m : ℕ} (p : List Gate) (i : Fin m) :
    Has p (n+i.val) (fun x : Query n m => decide (i = x.2)) := by
  refine ⟨by have := i.isLt; omega, ?_⟩
  intro x
  unfold val
  rw [wire_get p _ _ (by simp [PEqualNP.Represents.oneEach])]
  simp only [PEqualNP.Represents.oneEach, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

private def bin (b : Bool) (x y : Bool) := if b then x && y else x || y

private def gate (b : Bool) (i j : ℕ) : Gate := ⟨if b then .and else .or,[i,j]⟩

private lemma add_bin {n m : ℕ} {p : List Gate} {i j : ℕ} {f h : Query n m → Bool}
    (b : Bool) (hi : Has p i f) (hj : Has p j h) :
    Has (p++[gate b i j]) (n+m+p.length) (fun x => bin b (f x) (h x)) := by
  refine ⟨by simp, ?_⟩
  intro x
  rw [val_gate]
  cases b <;> simp [gate, GateOp.eval, bin, hi.2, hj.2]

private lemma legal_bin {N : ℕ} {p : List Gate} (h : legal N p) (b : Bool) {i j : ℕ}
    (hi : i < N+p.length) (hj : j < N+p.length) : legal N (p++[gate b i j]) := by
  apply legal_push h
  · cases b <;> simp [gate]
  · intro k hk
    change k ∈ [i,j] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption

private def Gen {n m : ℕ} (p : List Gate) (budget : ℕ) (f : Query n m → Bool) : Prop :=
  ∀ q, legal (n+m) (p++q) → ∃ r i, legal (n+m) ((p++q)++r) ∧ r.length ≤ budget ∧
    Has ((p++q)++r) i f

private lemma from_wire {n m : ℕ} {p : List Gate} {i : ℕ} {f : Query n m → Bool}
    (h : Has p i f) : Gen p 0 f := by
  intro q hq
  exact ⟨[],i,by simpa using hq,by simp,by simpa using keep h q⟩

private lemma gen_le {n m : ℕ} {p : List Gate} {b c : ℕ} {f : Query n m → Bool}
    (h : Gen p b f) (hbc : b ≤ c) : Gen p c f := by
  intro q hq
  obtain ⟨r,i,hr,hl,hi⟩ := h q hq
  exact ⟨r,i,hr,hl.trans hbc,hi⟩

private lemma gen_eq {n m : ℕ} {p : List Gate} {b : ℕ} {f g : Query n m → Bool}
    (h : Gen p b f) (e : ∀ x, f x = g x) : Gen p b g := by
  intro q hq
  obtain ⟨r,i,hr,hl,hi⟩ := h q hq
  exact ⟨r,i,hr,hl,hi.1,fun x => (hi.2 x).trans (e x)⟩

private lemma gen_bin {n m : ℕ} {p : List Gate} {a b : ℕ} {f g : Query n m → Bool}
    (x : Bool) (hf : Gen p a f) (hg : Gen p b g) :
    Gen p (a+b+1) (fun y => bin x (f y) (g y)) := by
  intro q hq
  obtain ⟨r,i,hr,hrl,hi⟩ := hf q hq
  obtain ⟨s,j,hs,hsl,hj⟩ := hg (q++r) (by simpa only [List.append_assoc] using hr)
  simp only [← List.append_assoc] at hs hj
  have hi' := keep hi s
  refine ⟨r++s++[gate x i j],n+m+(((p++q)++r)++s).length,?_,?_,?_⟩
  · simpa only [List.append_assoc] using legal_bin hs x hi'.1 hj.1
  · simp only [List.length_append,List.length_singleton]
    omega
  · simpa only [List.append_assoc] using add_bin x hi' hj

private lemma gen_any_list {n m : ℕ} {p : List Gate} {z : ℕ} {α : Type}
    (hz : Has p z (fun _ : Query n m => false)) (f : α → Query n m → Bool)
    (xs : List α) (w : α → ℕ) (hi : ∀ i ∈ xs, Has p (w i) (f i)) :
    Gen p (xs.length-1) (fun x => xs.any (fun i => f i x)) := by
  induction xs with
  | nil => simpa using from_wire hz
  | cons a xs ih =>
    cases xs with
    | nil => simpa using from_wire (hi a (by simp))
    | cons b xs =>
      have hx := gen_bin false (from_wire (hi a (by simp)))
        (ih (fun i hm => hi i (List.mem_cons_of_mem _ hm)))
      simpa [bin,Nat.add_comm] using hx

private lemma gen_any {n m : ℕ} {p : List Gate} {z : ℕ} {α : Type}
    (hz : Has p z (fun _ : Query n m => false)) (f : α → Query n m → Bool)
    (s : Finset α) (w : α → ℕ) (hi : ∀ i ∈ s, Has p (w i) (f i)) :
    Gen p (s.card-1) (fun x => decide (∃ i ∈ s, f i x = true)) := by
  classical
  have h := gen_any_list hz f s.toList w (fun i hm => hi i (Finset.mem_toList.mp hm))
  have e (x : Query n m) :
      s.toList.any (fun i => f i x) = decide (∃ i ∈ s, f i x = true) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  simpa only [Finset.length_toList,e] using h

private lemma gen_union {n m : ℕ} {p : List Gate} {z : ℕ} {α : Type}
    (hz : Has p z (fun _ : Query n m => false)) (f : α → Query n m → Bool)
    (s : Finset α) (b : α → ℕ) (hi : ∀ i ∈ s, Gen p (b i) (f i)) :
    Gen p (∑ i ∈ s, (b i+1)) (fun x => decide (∃ i ∈ s, f i x = true)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using from_wire hz
  | insert a s ha ih =>
    have ht := gen_bin false (hi a (by simp))
      (ih (fun i hm => hi i (Finset.mem_insert_of_mem hm)))
    have e (x : Query n m) :
        bin false (f a x) (decide (∃ i ∈ s, f i x = true)) =
          decide (∃ i ∈ insert a s, f i x = true) := by
      apply Bool.eq_iff_iff.mpr
      simp [bin,Finset.mem_insert,exists_eq_or_imp]
    simpa only [e,Finset.sum_insert ha, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

private lemma gen_many {n m : ℕ} {p : List Gate} {α : Type} (s : Finset α)
    (f : α → Query n m → Bool) (b : α → ℕ) (hi : ∀ i ∈ s, Gen p (b i) (f i))
    (hp : legal (n+m) p) :
    ∃ (q : List Gate) (v : α → ℕ), legal (n+m) (p++q) ∧ q.length ≤ ∑ i ∈ s, b i ∧
      ∀ i ∈ s, Has (p++q) (v i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],fun _ => 0,by simpa using hp,by simp,by simp⟩
  | insert a s ha ih =>
    obtain ⟨q,v,hq,hql,hv⟩ := ih (fun i hm => hi i (Finset.mem_insert_of_mem hm))
    obtain ⟨r,j,hr,hrl,hj⟩ := hi a (by simp) q hq
    refine ⟨q++r,fun i => if i = a then j else v i,?_,?_,?_⟩
    · simpa only [List.append_assoc] using hr
    · simp only [List.length_append, Finset.sum_insert ha]
      omega
    · intro i hm
      by_cases h : i = a
      · subst i
        simpa only [ite_true, List.append_assoc] using hj
      · simpa only [h, ite_false, List.append_assoc] using
          keep (hv i (Finset.mem_of_mem_insert_of_ne hm h)) r

private def fiber {a : ℕ} {α : Type} [DecidableEq α] (key : Fin a → α) (k : α) :=
  Finset.univ.filter (fun i => key i = k)

private lemma left_group {n m : ℕ} {p : List Gate} {z : ℕ} {α : Type} [DecidableEq α]
    (hz : Has p z (fun _ : Query n m => false)) (key : Fin n → α) (k : α) :
    Gen p ((fiber key k).card-1) (fun x : Query n m => decide (key x.1 = k)) := by
  have h := gen_any hz (fun i (x : Query n m) => decide (i = x.1))
    (fiber key k) Fin.val (fun i _ => left_wire p i)
  apply gen_eq h
  intro x
  apply decide_eq_decide.mpr
  simp [fiber]

private lemma right_group {n m : ℕ} {p : List Gate} {z : ℕ} {α : Type} [DecidableEq α]
    (hz : Has p z (fun _ : Query n m => false)) (key : Fin m → α) (k : α) :
    Gen p ((fiber key k).card-1) (fun x : Query n m => decide (key x.2 = k)) := by
  have h := gen_any hz (fun i (x : Query n m) => decide (i = x.2))
    (fiber key k) (fun i => n+i.val) (fun i _ => right_wire p i)
  apply gen_eq h
  intro x
  apply decide_eq_decide.mpr
  simp [fiber]

private lemma fiber_sum {a : ℕ} {α : Type} [DecidableEq α] (key : Fin a → α) (s : Finset α) :
    ∑ h ∈ s, (fiber key h).card ≤ a := by
  simp only [fiber, Finset.sum_card_fiberwise_eq_card_filter]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin a)) (fun i => key i ∈ s)

private lemma pattern_count {n s d : ℕ} (K : Fin n → Finset (Fin s))
    (hK : ∀ i, (K i).card ≤ d) :
    (Finset.univ.image K).card ≤ (s+1)^d := by
  classical
  let decode (f : Fin d → Option (Fin s)) := Finset.univ.filter (fun j => ∃ i, f i = some j)
  have enc (S : Finset (Fin s)) (hS : S.card ≤ d) :
      ∃ g : Fin d → Option (Fin s), decode g = S := by
    let g (i : Fin d) := if h : i.val < S.card then
      some (S.equivFin.symm ⟨i.val,h⟩).val else none
    refine ⟨g,?_⟩
    ext j
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : i.val < S.card
      · simp only [g, dif_pos h, Option.some.injEq] at hi
        exact hi ▸ (S.equivFin.symm ⟨i.val,h⟩).property
      · simp [g,h] at hi
    · intro hj
      let h := S.equivFin ⟨j,hj⟩
      refine ⟨Fin.castLE hS h,?_⟩
      have hh : (Fin.castLE hS h).val < S.card := h.isLt
      simp [g, hh, h]
  have sub : Finset.univ.image K ⊆ Finset.univ.image decode := by
    intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨g,hg⟩ := enc (K i) (hK i)
    exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,hg⟩
  exact (Finset.card_le_card sub).trans (by
    simpa [Nat.add_comm] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin d → Option (Fin s)))) (f := decode)))

private lemma circuitMain (n m s d : ℕ) (A : Fin n → Fin m → Bool)
    (rowPart : Fin n → ℕ) (colPart : Fin m → ℕ)
    (hs : ∀ h, (fiber colPart h).card ≤ s)
    (hd : ∀ i, (Finset.univ.filter (fun j => rowPart i = colPart j ∧ A i j = true)).card ≤ d)
    (F : Finset (Fin n × Fin m)) :
    ∃ C : Circuit,
      (∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      ReadsBack (n+m) C ∧ C.output < n+m+C.size ∧
      C.size ≤ 2*(n+m) + (d+1)*(s+1)^d + 4 + 2*F.card ∧
      ∀ i j, C.eval (PEqualNP.Represents.oneEach i j) =
        decide ((rowPart i = colPart j ∧ A i j = true) ∨ (i,j) ∈ F) := by
  classical
  let re (h : ℕ) : (↑(fiber colPart h) : Type) ↪ Fin s :=
    (fiber colPart h).equivFin.toEmbedding.trans (Fin.castLEEmb (hs h))
  let rank (j : Fin m) : Fin s := re (colPart j) ⟨j,by simp [fiber]⟩
  have rank_eq (j : Fin m) (h : ℕ) (hj : colPart j = h) :
      rank j = re h ⟨j,by simp [fiber,hj]⟩ := by
    subst h
    rfl
  have rank_inj {i j : Fin m} (hp : colPart i = colPart j) (hr : rank i = rank j) : i = j := by
    have hi : i ∈ fiber colPart (colPart j) := by simp [fiber,hp]
    have h : re (colPart j) ⟨i,hi⟩ = re (colPart j) ⟨j,by simp [fiber]⟩ := by
      exact (rank_eq i (colPart j) hp).symm.trans hr
    exact congrArg Subtype.val ((re (colPart j)).injective h)
  let p₀ : List Gate := [⟨.or,[]⟩]
  have p₀ok : legal (n+m) p₀ := legal_push (p := []) (by simp [legal,ReadsBack])
    ⟨.or,[]⟩ (by simp) (by simp)
  have z₀ : Has p₀ (n+m) (fun _ : Query n m => false) := by
    refine ⟨by simp [p₀],?_⟩
    intro x
    simpa [GateOp.eval] using val_gate (n := n) (m := m) [] ⟨.or,[]⟩ x
  obtain ⟨q,w,hq,hql,hw⟩ := gen_many Finset.univ
    (fun a (x : Query n m) => decide (rank x.2 = a))
    (fun a => (fiber rank a).card-1) (fun a _ => right_group z₀ rank a) p₀ok
  let p := p₀++q
  have hql' : q.length ≤ m := hql.trans ((Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)).trans
    (fiber_sum rank Finset.univ))
  have hz : Has p (n+m) (fun _ : Query n m => false) := keep z₀ q
  let pk := (Finset.univ.image rowPart) ∩ (Finset.univ.image colPart)
  let pb (h : ℕ) := ((fiber rowPart h).card-1) + ((fiber colPart h).card-1) + 1
  let pf (h : ℕ) (x : Query n m) := bin true (decide (rowPart x.1 = h)) (decide (colPart x.2 = h))
  have gPart : Gen p (n+m) (fun x : Query n m => decide (rowPart x.1 = colPart x.2)) := by
    have h := gen_union hz pf pk pb (fun k _ => gen_bin true (left_group hz rowPart k) (right_group hz colPart k))
    have hb : ∑ h ∈ pk, (pb h+1) ≤ n+m := by
      have hsum : ∑ h ∈ pk, (pb h+1) = (∑ h ∈ pk, (fiber rowPart h).card) +
          ∑ h ∈ pk, (fiber colPart h).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun h hm => ?_)
        obtain ⟨i,_,hei⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hm).1
        obtain ⟨j,_,hej⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hm).2
        have h₁ : 0 < (fiber rowPart h).card := Finset.card_pos.mpr ⟨i,by simp [fiber,hei]⟩
        have h₂ : 0 < (fiber colPart h).card := Finset.card_pos.mpr ⟨j,by simp [fiber,hej]⟩
        dsimp only [pb]
        omega
      rw [hsum]
      exact Nat.add_le_add (fiber_sum rowPart pk) (fiber_sum colPart pk)
    have e (x : Query n m) : decide (∃ h ∈ pk, pf h x = true) =
        decide (rowPart x.1 = colPart x.2) := by
      apply decide_eq_decide.mpr
      simp only [pf, bin, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h,_,ha,hb⟩
        exact ha.trans hb.symm
      · intro he
        exact ⟨rowPart x.1, Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Finset.mem_image.mpr ⟨x.2,Finset.mem_univ _,he.symm⟩⟩,rfl,he.symm⟩
    simpa only [e] using gen_le h hb
  let K (i : Fin n) := (Finset.univ.filter (fun j => rowPart i = colPart j ∧ A i j = true)).image rank
  have hK (i : Fin n) : (K i).card ≤ d :=
    (Finset.card_image_le (f := rank)).trans (hd i)
  let ks := Finset.univ.image K
  let kb (U : Finset (Fin s)) := (fiber K U).card-1 + (U.card-1) + 1
  let kf (U : Finset (Fin s)) (x : Query n m) := bin true (decide (K x.1 = U))
    (decide (rank x.2 ∈ U))
  have gPat : Gen p (n+(d+1)*(s+1)^d) (fun x : Query n m => decide (rank x.2 ∈ K x.1)) := by
    have gTerm (U : Finset (Fin s)) : Gen p (U.card-1) (fun x : Query n m => decide (rank x.2 ∈ U)) := by
      have h := gen_any hz (fun a (x : Query n m) => decide (rank x.2 = a))
        U w (fun i _ => hw i (Finset.mem_univ _))
      apply gen_eq h
      intro x
      apply decide_eq_decide.mpr
      simp
    have h := gen_union hz kf ks kb (fun U _ => gen_bin true (left_group hz K U) (gTerm U))
    have hb : ∑ U ∈ ks, (kb U+1) ≤ n+(d+1)*(s+1)^d := by
      calc
      _ ≤ ∑ U ∈ ks, ((fiber K U).card+(d+1)) := by
          apply Finset.sum_le_sum
          intro U hm
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
          have h₁ : 0 < (fiber K (K i)).card := Finset.card_pos.mpr ⟨i,by simp [fiber]⟩
          have h₂ := hK i
          dsimp only [kb]
          omega
      _ = (∑ U ∈ ks, (fiber K U).card) + (d+1)*ks.card := by
          simp [Finset.sum_add_distrib, mul_comm]
      _ ≤ _ := Nat.add_le_add (fiber_sum K ks)
          (Nat.mul_le_mul_left _ (pattern_count K hK))
    have e (x : Query n m) : decide (∃ U ∈ ks, kf U x = true) =
        decide (rank x.2 ∈ K x.1) := by
      apply decide_eq_decide.mpr
      simp only [kf, bin, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨U,_,rfl,hU⟩
        exact hU
      · intro hU
        exact ⟨K x.1, Finset.mem_image_of_mem _ (Finset.mem_univ _),rfl,hU⟩
    simpa only [e] using gen_le h hb
  let cf (u : Query n m) (x : Query n m) := bin true (decide (u.1 = x.1)) (decide (u.2 = x.2))
  have gCross : Gen p (2*F.card) (fun x : Query n m => decide (x ∈ F)) := by
    have h := gen_union hz cf F (fun _ => 1) (fun u _ =>
      gen_bin true (from_wire (left_wire p u.1)) (from_wire (right_wire p u.2)))
    apply gen_eq (gen_le h (by simp [mul_comm]))
    intro x
    apply decide_eq_decide.mpr
    simp only [cf, bin, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u,hu,h₁,h₂⟩
      exact (Prod.ext h₁ h₂) ▸ hu
    · exact fun hx => ⟨x,hx,rfl,rfl⟩
  have f := gen_bin false (gen_bin true gPart gPat) gCross
  obtain ⟨r,i,hr,hrl,hi⟩ := f [] (by simpa using hq)
  simp only [List.append_nil] at hr hi
  refine ⟨⟨p++r,i⟩,hr.1,hr.2,hi.1,?_,?_⟩
  · simp only [Circuit.size, p, p₀, List.length_append, List.length_singleton]
    omega
  · intro u v
    change val (p++r) i (u,v) = _
    rw [hi.2]
    apply Bool.eq_iff_iff.mpr
    simp only [bin, Bool.false_eq_true, ite_false, ite_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Prod.fst, Prod.snd]
    constructor
    · rintro (⟨hp,hv⟩ | he)
      · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hv
        obtain ⟨_,hP,hA⟩ := Finset.mem_filter.mp hj
        have he' := rank_inj (hP.symm.trans hp) he
        exact Or.inl ⟨hp, he' ▸ hA⟩
      · exact Or.inr he
    · rintro (⟨hp,hA⟩ | he)
      · exact Or.inl ⟨hp,Finset.mem_image.mpr ⟨v,by simp [hp,hA],rfl⟩⟩
      · exact Or.inr he

private lemma splitCharge {r t b w s : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hw : r^2 < w) (hs : s ≤ t + b * Real.sqrt w)
    {a c : ℝ} (ha : a*w ≤ 2*t*r^2) (hc : c*Real.sqrt w ≤ 5*b*r^2) :
    ∃ A C : ℝ, A+C ≤ 3*t+6*b*r ∧
      s*r^2 + w*(a+c) ≤ w*(A+C) ∧
      ∀ u : ℝ, 0 ≤ u → 3*u ≤ 2*w →
        A*u ≤ 2*t*r^2 ∧ C*Real.sqrt u ≤ 5*b*r^2 := by
  have wp : 0 < w := lt_of_le_of_lt (sq_nonneg r) hw
  let q := Real.sqrt w
  have qp : 0 < q := Real.sqrt_pos.2 wp
  have qq : q^2 = w := Real.sq_sqrt wp.le
  have rq : r ≤ q := by nlinarith
  let A := 3*t*r^2/w
  let C := 6*b*r^2/q
  have Aw : A*w = 3*t*r^2 := div_mul_cancel₀ _ wp.ne'
  have Cq : C*q = 6*b*r^2 := div_mul_cancel₀ _ qp.ne'
  have Ap : 0 ≤ A := by dsimp [A]; positivity
  have Cp : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨A,C,add_le_add ?_ ?_,?_,?_⟩
  · apply (div_le_iff₀ wp).2
    exact mul_le_mul_of_nonneg_left hw.le (by positivity)
  · apply (div_le_iff₀ qp).2
    nlinarith [mul_le_mul_of_nonneg_left rq (show 0 ≤ 6*b*r by positivity)]
  · change c*q ≤ _ at hc
    change s ≤ t+b*q at hs
    nlinarith only [Aw, congrArg (· * q) Cq, mul_le_mul_of_nonneg_right hc qp.le,
      mul_le_mul_of_nonneg_right hs (sq_nonneg r), ha,
      congrArg (C * ·) qq, congrArg (c * ·) qq]
  · intro u hu h
    have uu := Real.sq_sqrt hu
    have qu := Real.sqrt_nonneg u
    have hq : 6 * Real.sqrt u ≤ 5*q :=
      le_of_sq_le_sq (by nlinarith only [uu,qq,h,wp]) (by positivity)
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left h Ap, Aw]
    · nlinarith only [mul_le_mul_of_nonneg_left hq Cp,Cq]

private abbrev Vert (n m : ℕ) := Fin n ⊕ Fin m

private lemma partition {n m r t b : ℕ} {E : Fin n → Fin m → Bool} (hr : 0 < r)
    (sep : ∀ W : Finset (Vert n m), r^2 < W.card →
      ∃ U B : Finset (Vert n m), U ⊆ W ∧ B ⊆ W ∧ Disjoint U B ∧
        3*U.card ≤ 2*W.card ∧ 3*B.card ≤ 2*W.card ∧
        ((W \ (U ∪ B)).card - t)^2 ≤ b^2*W.card ∧
        ∀ i j, E i j = true →
          ¬ ((Sum.inl i ∈ U ∧ Sum.inr j ∈ B) ∨ (Sum.inl i ∈ B ∧ Sum.inr j ∈ U)))
    (W : Finset (Vert n m)) (a c : ℝ)
    (ha : a*W.card ≤ 2*t*(r:ℝ)^2) (hc : c*Real.sqrt W.card ≤ 5*b*(r:ℝ)^2)
    (hk : a+c ≤ 3*(t:ℝ)+6*b*r) :
    ∃ (S : Finset (Vert n m)) (P : Vert n m → Finset (Vert n m)),
      (S.card:ℝ)*r^2 + W.card*(a+c) ≤ W.card*(3*(t:ℝ)+6*b*r) ∧
      (∀ v ∈ W, v ∈ P v ∧ (P v).card ≤ r^2) ∧
      ∀ i j, E i j = true → Sum.inl i ∈ W → Sum.inr j ∈ W →
        Sum.inl i ∉ S → Sum.inr j ∉ S → P (.inl i) = P (.inr j) := by
  classical
  by_cases small : W.card ≤ r^2
  · exact ⟨∅,fun _ => W,by simpa using mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg W.card),
      fun _ hv => ⟨hv,small⟩,fun _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨U,B,uW,bW,dis,ub,bb,sz,hcross⟩ := sep W (by omega)
  let D := W \ (U ∪ B)
  have wpos : 0 < W.card := by omega
  have wlt : (r:ℝ)^2 < W.card := by exact_mod_cast (show r^2 < W.card by omega)
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) W.card)
  have ds : (D.card:ℝ) ≤ t+b*Real.sqrt W.card := by
    by_cases h : t ≤ D.card
    · change (D.card-t)^2 ≤ b^2*W.card at sz
      have hh : (((D.card-t:ℕ):ℝ))^2 ≤ (b:ℝ)^2*W.card := by exact_mod_cast sz
      rw [Nat.cast_sub h] at hh
      have hn : 0 ≤ (b:ℝ)*Real.sqrt W.card := by positivity
      nlinarith [congrArg ((b:ℝ)^2 * ·) sq,
        sq_nonneg ((D.card:ℝ)-t-b*Real.sqrt W.card)]
    · have : (D.card:ℝ) ≤ t := by exact_mod_cast (show D.card ≤ t by omega)
      linarith [show 0 ≤ (b:ℝ)*Real.sqrt W.card by positivity]
  obtain ⟨A,C,AC,pay,sub⟩ := splitCharge (by exact_mod_cast hr) (Nat.cast_nonneg t)
    (Nat.cast_nonneg b) wlt ds ha hc
  have u := sub U.card (Nat.cast_nonneg _) (by exact_mod_cast ub)
  have v := sub B.card (Nat.cast_nonneg _) (by exact_mod_cast bb)
  obtain ⟨S,P,hS,hP,eP⟩ := partition hr sep U A C u.1 u.2 AC
  obtain ⟨T,Q,hT,hQ,eQ⟩ := partition hr sep B A C v.1 v.2 AC
  refine ⟨D ∪ S ∪ T, fun x => if x ∈ U then P x else if x ∈ B then Q x else {x},?_,?_,?_⟩
  · have hcard : (D ∪ S ∪ T).card ≤ D.card+S.card+T.card :=
      (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
    have hcard' : ((D ∪ S ∪ T).card:ℝ) ≤ D.card+S.card+T.card := by exact_mod_cast hcard
    have sumle : U.card+B.card ≤ W.card := by
      rw [← Finset.card_union_of_disjoint dis]
      exact Finset.card_le_card (Finset.union_subset uW bW)
    have ws : (U.card:ℝ)+B.card ≤ W.card := by exact_mod_cast sumle
    nlinarith only [pay,hS,hT,mul_le_mul_of_nonneg_right hcard' (sq_nonneg (r:ℝ)),
      mul_nonneg (sub_nonneg.mpr ws) (sub_nonneg.mpr AC)]
  · intro x hx
    dsimp only
    split_ifs with h h
    · exact hP _ h
    · exact hQ _ h
    · simp [show 1 ≤ r^2 from pow_pos hr 2]
  · intro i j edge hi hj ni nj
    have hi' : Sum.inl i ∈ U ∪ B := by
      by_contra h
      exact ni (by simp [D,hi,h])
    have hj' : Sum.inr j ∈ U ∪ B := by
      by_contra h
      exact nj (by simp [D,hj,h])
    simp only [Finset.mem_union,not_or] at ni nj hi' hj'
    have gx := hcross i j edge
    dsimp only
    split_ifs <;> first | apply eP <;> tauto | apply eQ <;> tauto | tauto
termination_by W.card
decreasing_by all_goals omega

end PEqualNP.Outside.L_lib_2260

open PEqualNP.Outside.L_lib_2260

theorem PEqualNP.Outside.L_lib_2260 : (∀ (n m d r t b : Nat) (A : Fin n → Fin m → Bool), 0 < r →
  (∀ i, (Finset.univ.filter (fun j => A i j = true)).card ≤ d) →
  (∀ j, (Finset.univ.filter (fun i => A i j = true)).card ≤ d) →
  let V := Sum (Fin n) (Fin m)
  let left : Fin n → V := Sum.inl
  let right : Fin m → V := Sum.inr
  (∀ W : Finset V, r^2 < W.card →
    ∃ U B : Finset V, U ⊆ W ∧ B ⊆ W ∧ Disjoint U B ∧
      3*U.card ≤ 2*W.card ∧ 3*B.card ≤ 2*W.card ∧
      ((W \ (U ∪ B)).card - t)^2 ≤ b^2*W.card ∧
      ∀ i j, A i j = true →
        ¬ ((left i ∈ U ∧ right j ∈ B) ∨ (left i ∈ B ∧ right j ∈ U))) →
  let input := fun (u : Fin n) (v : Fin m) =>
    List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (fun j : Fin m => decide (j = v))
  ∃ e : Nat, r^2*e ≤ d*(n+m)*(3*t + 6*b*r) ∧
    ∀ j : Nat, j ≤ e → ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧ C.output < n+m+C.size ∧
      C.size ≤ 2*(n+m) + (d+1)*(r^2+1)^d + 4 + 2*j ∧
      (∀ i k, C.eval (input i k) = true → A i k = true) ∧
      (Finset.univ.filter (fun z : Fin n × Fin m =>
        C.eval (input z.1 z.2) ≠ A z.1 z.2)).card = e-j) := by
  classical
  intro n m d r t b A hr row col
  dsimp only
  intro sep
  obtain ⟨S,P,hpay,blocks,inside⟩ := partition hr sep Finset.univ 0 0
    (by simp; positivity) (by simp; positivity) (by simp; positivity)
  have sp : S.card*r^2 ≤ (n+m)*(3*t+6*b*r) := by
    simp [Vert, Fintype.card_sum] at hpay
    exact_mod_cast hpay
  let code (p : Finset (Vert n m)) : ℕ := (Fintype.equivFin _ p).val
  have inj : Function.Injective code := fun _ _ h =>
    (Fintype.equivFin _).injective (Fin.ext h)
  let L (i : Fin n) := code (P (.inl i))
  let R (j : Fin m) := code (P (.inr j))
  have sizeR (h : ℕ) : (fiber R h).card ≤ r^2 := by
    by_cases hh : (fiber R h).Nonempty
    · obtain ⟨k,hk⟩ := hh
      refine le_trans (Finset.card_le_card_of_injOn (Sum.inr : Fin m → Vert n m)
        (t := P (.inr k)) ?_ (fun _ _ _ _ e => Sum.inr.inj e)) (blocks _ (Finset.mem_univ _)).2
      intro j hj
      have eq : P (.inr j) = P (.inr k) :=
        inj ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
      exact eq ▸ (blocks (.inr j) (Finset.mem_univ _)).1
    · simp [Finset.not_nonempty_iff_eq_empty.mp hh]
  have deg (i : Fin n) :
      (Finset.univ.filter fun j => L i = R j ∧ A i j = true).card ≤ d :=
    (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ j,(Finset.mem_filter.mp hj).2.2⟩)).trans (row i)
  let X := Finset.univ.filter fun z : Fin n × Fin m => L z.1 ≠ R z.2 ∧ A z.1 z.2 = true
  let incident : Vert n m → Finset (Fin n × Fin m)
    | .inl i => (Finset.univ.filter (fun j => A i j = true)).image (fun j => (i,j))
    | .inr j => (Finset.univ.filter (fun i => A i j = true)).image (fun i => (i,j))
  have inc (v : Vert n m) : (incident v).card ≤ d := by
    cases v with
    | inl i => exact Finset.card_image_le.trans (row i)
    | inr j => exact Finset.card_image_le.trans (col j)
  have sub : X ⊆ S.biUnion incident := by
    rintro ⟨i,j⟩ h
    obtain ⟨hne,he⟩ := (Finset.mem_filter.mp h).2
    apply Finset.mem_biUnion.mpr
    by_cases hi : Sum.inl i ∈ S
    · exact ⟨.inl i,hi,Finset.mem_image.mpr ⟨j,by simp [he],rfl⟩⟩
    · have hj : Sum.inr j ∈ S := by
        by_contra hn
        exact hne (congrArg code (inside i j he (Finset.mem_univ _) (Finset.mem_univ _) hi hn))
      exact ⟨.inr j,hj,Finset.mem_image.mpr ⟨i,by simp [he],rfl⟩⟩
  have count := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul S incident d (fun v _ => inc v))
  refine ⟨X.card,?_,?_⟩
  · calc
      r^2*X.card ≤ r^2*(S.card*d) := Nat.mul_le_mul_left _ count
      _ = d*(S.card*r^2) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d sp
  · intro j hj
    obtain ⟨F,hF,hj'⟩ := Finset.exists_subset_card_eq hj
    obtain ⟨C,hg,hback,hout,hsize,heval⟩ := circuitMain n m (r^2) d A L R sizeR deg F
    refine ⟨C,hg,hback,hout,hj' ▸ hsize,?_,?_⟩
    · intro i k h
      change C.eval (PEqualNP.Represents.oneEach i k) = true at h
      rw [heval,decide_eq_true_eq] at h
      exact h.elim And.right (fun h => (Finset.mem_filter.mp (hF h)).2.2)
    · rw [← hj', ← Finset.card_sdiff_of_subset hF]
      congr 1
      ext ⟨i,k⟩
      change (_ ∈ Finset.univ.filter (fun z : Fin n × Fin m =>
        C.eval (PEqualNP.Represents.oneEach z.1 z.2) ≠ A z.1 z.2)) ↔ _
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,heval,Finset.mem_sdiff,X]
      have hf : (i,k) ∈ F → L i ≠ R k ∧ A i k = true := fun h => (Finset.mem_filter.mp (hF h)).2
      by_cases h : (i,k) ∈ F <;> by_cases e : L i = R k <;> cases v : A i k <;>
        simp_all
