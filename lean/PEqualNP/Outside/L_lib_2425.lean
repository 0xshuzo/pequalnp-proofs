import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2425_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

section Cube

variable {α : Type} [Fintype α] [DecidableEq α]

private def zeros (f : Finset α → Bool) : Finset (Finset α) :=
  Finset.univ.filter (fun s => f s=false)

private def differs (f g : Finset α → Bool) : Finset (Finset α) :=
  Finset.univ.filter (fun s => f s≠g s)

private def project (a : α) (s : Finset α) : Bool := decide (a∈s)

private lemma in_zeros (f : Finset α → Bool) (s : Finset α) :
    s ∈ zeros f ↔ f s=false := by simp [zeros]

private lemma zero_lower {f : Finset α → Bool} (hf : Monotone f) :
    IsLowerSet (zeros f : Set (Finset α)) := by
  intro t s h hs
  change t∈zeros f at hs
  change s∈zeros f
  rw [in_zeros] at hs ⊢
  exact Bool.le_antisymm (hs ▸ hf h) (by simp)

private lemma zero_partition (f g : Finset α → Bool) :
    (zeros f).card+(zeros g).card = (differs f g).card+2*(zeros f ∩ zeros g).card := by
  have hu : differs f g ∪ (zeros f ∩ zeros g) = zeros f ∪ zeros g := by
    ext s
    cases h : f s <;> cases h' : g s <;> simp [differs,zeros,h,h']
  have hd : Disjoint (differs f g) (zeros f ∩ zeros g) := by
    apply Finset.disjoint_left.mpr
    intro s hd hi
    simp only [differs,Finset.mem_filter,Finset.mem_univ,true_and] at hd
    rw [Finset.mem_inter,in_zeros,in_zeros] at hi
    exact hd (hi.1.trans hi.2.symm)
  rw [← Finset.card_union_add_card_inter,← hu,Finset.card_union_of_disjoint hd]
  omega

private lemma zero_project (a : α) :
    zeros (project a) = (Finset.univ : Finset (Finset α)).nonMemberSubfamily a := by
  ext s
  simp [in_zeros,project,Finset.mem_nonMemberSubfamily]

private lemma half_project (a : α) : 2*(zeros (project a)).card = Fintype.card (Finset α) := by
  have he : (Finset.univ : Finset (Finset α)).memberSubfamily a =
      (Finset.univ : Finset (Finset α)).nonMemberSubfamily a := by
    ext s
    simp [Finset.mem_memberSubfamily,Finset.mem_nonMemberSubfamily]
  have hh := Finset.card_memberSubfamily_add_card_nonMemberSubfamily a
    (Finset.univ : Finset (Finset α))
  rw [he,←zero_project,Finset.card_univ] at hh
  omega

private lemma project_if_equal {a : α} {f : Finset α → Bool}
    (h : zeros f = zeros (project a)) : f = project a := by
  funext s
  have hh : s∈zeros f ↔ s∈zeros (project a) := by rw [h]
  simp only [in_zeros] at hh
  cases hf : f s <;> cases ha : project a s <;> simp_all

private lemma projects_or_heavy (a : α) {f : Finset α → Bool} (hf : Monotone f)
    (ht : f {a}=true) :
    f=project a ∨ (zeros f).card < (zeros (project a)).card := by
  have hsub : zeros f ⊆ zeros (project a) := by
    intro s hs
    simp only [in_zeros,project,decide_eq_false_iff_not] at hs ⊢
    intro ha
    have hh := hf (Finset.singleton_subset_iff.mpr ha)
    rw [ht,hs] at hh
    contradiction
  by_cases he : zeros f = zeros (project a)
  · exact Or.inl (project_if_equal he)
  · right
    apply lt_of_le_of_ne (Finset.card_le_card hsub)
    exact fun eq => he (Finset.eq_of_subset_of_card_le hsub eq.ge)

private lemma no_two_heavy (a : α) {f g : Finset α → Bool} (hf : Monotone f) (hg : Monotone g)
    (hd : 2*(differs f g).card=Fintype.card (Finset α))
    (hF : (zeros f).card < (zeros (project a)).card)
    (hG : (zeros g).card < (zeros (project a)).card) : False := by
  let A := (zeros f).card
  let B := (zeros g).card
  let H := (zeros (project a)).card
  let C := (zeros f ∩ zeros g).card
  have hp := zero_partition f g
  have hH := half_project a
  have he : A+B=H+2*C := by dsimp [A,B,H,C]; omega
  have harris := (zero_lower hf).le_card_inter_finset (zero_lower hg)
  rw [← Fintype.card_finset,← hH] at harris
  have hg' : A*B ≤ 2*H*C := harris
  have h₁ : (A:ℤ) + (B:ℤ) = (H:ℤ)+2*(C:ℤ) := by exact_mod_cast he
  have h₂ : (A:ℤ)*(B:ℤ) ≤ 2*(H:ℤ)*(C:ℤ) := by exact_mod_cast hg'
  have h₃ : (A:ℤ) < (H:ℤ) := by exact_mod_cast hF
  have h₄ : (B:ℤ) < (H:ℤ) := by exact_mod_cast hG
  have h₅ := mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)
  have h₆ := congrArg (fun x : ℤ => (H:ℤ)*x) h₁
  change (H:ℤ)*((A:ℤ)+(B:ℤ)) = (H:ℤ)*((H:ℤ)+2*(C:ℤ)) at h₆
  nlinarith only [h₂,h₅,h₆]

private lemma projection_independent (a : α) {f : Finset α → Bool} (hf : Monotone f)
    (hd : 2*(differs (project a) f).card = Fintype.card (Finset α)) :
    ∀ s, f (insert a s)=f s := by
  let Z := zeros f
  let lo := Z.nonMemberSubfamily a
  let hi := Z.memberSubfamily a
  have he : zeros (project a) ∩ Z = lo := by
    ext s
    simp [zero_project,lo,Finset.mem_nonMemberSubfamily,and_comm]
  have hz : Z.card = 2*lo.card := by
    have hp := zero_partition (project a) f
    have hh := half_project a
    rw [show zeros f=Z from rfl,he] at hp
    omega
  have hsplit := Finset.card_memberSubfamily_add_card_nonMemberSubfamily a Z
  change hi.card+lo.card=Z.card at hsplit
  have hs := (zero_lower hf).memberSubfamily_subset_nonMemberSubfamily (a := a)
  have hEq : hi=lo := Finset.eq_of_subset_of_card_le hs (by omega)
  intro s
  by_cases ha : a∈s
  · rw [Finset.insert_eq_of_mem ha]
  · have hiff : s∈hi ↔ s∈lo := by rw [hEq]
    have he : f (insert a s)=false ↔ f s=false := by
      simpa only [hi,lo,Z,Finset.mem_memberSubfamily,Finset.mem_nonMemberSubfamily,
        in_zeros,ha,not_false_eq_true,and_true] using hiff
    cases hf₀ : f s <;> cases hf₁ : f (insert a s) <;> simp_all

private lemma bottom_false {f : Finset α → Bool} (hf : Monotone f)
    (hl : ∃ s t, f s≠f t) : f ∅=false := by
  cases hx : f ∅
  · rfl
  · obtain ⟨s,t,hn⟩ := hl
    have hs := hf (Finset.empty_subset s)
    have ht := hf (Finset.empty_subset t)
    rw [hx] at hs ht
    have hs' : f s=true := Bool.le_antisymm (by simp) hs
    have ht' : f t=true := Bool.le_antisymm (by simp) ht
    exact (hn (hs'.trans ht'.symm)).elim

set_option maxHeartbeats 1000000 in
private lemma cube_rigid {I : Type} (f : I → Finset α → Bool)
    (hf : ∀ i, Monotone (f i)) (hl : ∀ i, ∃ s t, f i s≠f i t)
    (hd : ∀ i j, i≠j → 2*(differs (f i) (f j)).card=Fintype.card (Finset α))
    (hsep : ∀ s t, s≠t → ∃ i, f i s≠f i t) :
    ∃ e : α ≃ I, ∀ a, f (e a)=project a := by
  classical
  have hBot (i : I) := bottom_false (hf i) (hl i)
  have hAt (a : α) : ∃ i, f i {a}=true := by
    obtain ⟨i,hi⟩ := hsep {a} ∅ (by simp)
    rw [hBot] at hi
    cases h : f i {a}
    · exact (hi h).elim
    · exact ⟨i,h⟩
  let Good (a : α) := ∃ i, f i=project a
  have hHeavy {a : α} (ha : ¬Good a) {i : I} (hi : f i {a}=true) :
      (zeros (f i)).card < (zeros (project a)).card := by
    exact (projects_or_heavy a (hf i) hi).resolve_left (fun h => ha ⟨i,h⟩)
  have hSame {a b : α} (ha : ¬Good a) (hb : ¬Good b) {i j : I}
      (hi : f i {a}=true) (hj : f j {b}=true) : i=j := by
    by_contra hn
    have he : (zeros (project a)).card=(zeros (project b)).card := by
      have h₁ := half_project a
      have h₂ := half_project b
      omega
    exact no_two_heavy a (hf i) (hf j) (hd i j hn) (hHeavy ha hi) (he.symm ▸ hHeavy hb hj)
  have one_bad {a b : α} (ha : ¬Good a) (hb : ¬Good b) : a=b := by
    by_contra hn
    obtain ⟨i,hi⟩ := hAt a
    obtain ⟨j,hj⟩ := hAt b
    have eq := hSame ha hb hi hj
    subst j
    obtain ⟨t,ht⟩ := hsep {a} {b} (by simpa using hn)
    by_cases ht' : f t {a}=true
    · have et := hSame ha hb ht' hj
      exact ht (by rw [et,hi,hj])
    · have ht'' : f t {b}=true := by
        cases he : f t {b}
        · exact (ht (by cases h : f t {a} <;> simp_all)).elim
        · rfl
      have et := hSame ha hb hi ht''
      exact ht (by rw [← et,hi,hj])
  have hAll (a : α) : Good a := by
    by_contra ha
    obtain ⟨i,hi⟩ := hAt a
    have hLess (b : α) (hb : b≠a) : ∀ s, f i (insert b s)=f i s := by
      have hGood : Good b := by
        by_contra hn
        exact hb (one_bad hn ha)
      obtain ⟨j,hj⟩ := hGood
      have hn : j≠i := by
        intro h
        subst j
        rw [hj] at hi
        simpa [project,hb] using hi
      have hd' := hd j i hn
      rw [hj] at hd'
      exact projection_independent b (hf i) hd'
    have hz (s : Finset α) : a∉s → f i s=false := by
      induction s using Finset.induction_on with
      | empty => exact fun _ => hBot i
      | insert b s _ ih =>
        intro hs
        have hab : b≠a := fun e => hs (e ▸ Finset.mem_insert_self _ _)
        rw [hLess b hab]
        exact ih (fun h => hs (Finset.mem_insert_of_mem h))
    apply ha
    refine ⟨i,funext fun s => ?_⟩
    by_cases hs : a∈s
    · have hh := hf i (Finset.singleton_subset_iff.mpr hs)
      rw [hi] at hh
      have hh' : f i s=true := Bool.le_antisymm (by simp) hh
      simp [project,hs,hh']
    · simp [project,hs,hz s hs]
  choose p hp using hAll
  have hInj : Function.Injective p := by
    intro a b h
    by_contra hab
    have hh : project a {a}=project b {a} := by rw [←hp,←hp,h]
    exact hab ((show b=a by simpa [project] using hh).symm)
  have hSurj : Function.Surjective p := by
    intro i
    by_contra! hn
    have hInd (a : α) : ∀ s, f i (insert a s)=f i s := by
      have hh := hd (p a) i (hn a)
      rw [hp] at hh
      exact projection_independent a (hf i) hh
    have hh (s : Finset α) : f i s=false := by
      induction s using Finset.induction_on with
      | empty => exact hBot i
      | insert a s _ ih => rw [hInd,ih]
    obtain ⟨s,t,he⟩ := hl i
    exact he ((hh s).trans (hh t).symm)
  exact ⟨Equiv.ofBijective p ⟨hInj,hSurj⟩,hp⟩

end Cube

private def ordered (x y : List Bool) : Prop :=
  ∀ i, x.getD i false = true → y.getD i false = true

private lemma get_right {x y : List Bool} {i : ℕ} (h : x.length ≤ i) :
    (x++y).getD i false = y.getD (i-x.length) false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right h]

private lemma ordered_append {x y a b : List Bool} (h : x.length = y.length)
    (hx : ordered x y) (hy : ordered a b) : ordered (x++a) (y++b) := by
  intro i hi
  by_cases ex : i < x.length
  · rw [List.getD_append _ _ _ _ ex] at hi
    rw [List.getD_append _ _ _ _ (h ▸ ex)]
    exact hx i hi
  · have h₁ : x.length ≤ i := Nat.le_of_not_gt ex
    have h₂ : y.length ≤ i := h ▸ h₁
    rw [get_right h₁] at hi
    rw [get_right h₂,← h]
    exact hy _ hi

private lemma unappend {x y a b : List Bool} (h : x.length = y.length)
    (hh : ordered (x++a) (y++b)) : ordered x y ∧ ordered a b := by
  constructor
  · intro i hi
    by_cases ex : i < x.length
    · have ey : i < y.length := h ▸ ex
      have h₁ := hh i (by rw [List.getD_append _ _ _ _ ex]; exact hi)
      rwa [List.getD_append _ _ _ _ ey] at h₁
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt ex)] at hi
      contradiction
  · intro i hi
    have ex : x.length ≤ x.length+i := Nat.le_add_right _ _
    have ey : y.length ≤ x.length+i := by rw [← h]; exact ex
    have H := hh (x.length+i)
    rw [get_right ex,get_right ey,← h,Nat.add_sub_cancel_left] at H
    exact H hi

private abbrev wires (p : List Gate) (x : List Bool) := Circuit.wires ⟨p,0⟩ x

private lemma g_mono (g : Gate) {x y : List Bool} (h : g.op = .and ∨ g.op = .or)
    (he : ordered x y) :
    g.op.eval (g.inputs.map (x.getD · false)) = true →
      g.op.eval (g.inputs.map (y.getD · false)) = true := by
  rcases h with h | h <;> rw [h] <;> simp [GateOp.eval,List.all_eq_true,List.any_eq_true]
  · exact fun h i hi => he i (h i hi)
  · exact fun i hi h => ⟨i,hi,he i h⟩

private lemma wires_mono (C : Circuit) (hm : Monotone2 C) {x y : List Bool}
    (h : x.length = y.length) (ho : ordered x y) : ordered (C.wires x) (C.wires y) := by
  have H (p : List Gate) (hp : ∀ g ∈ p, g.op = .and ∨ g.op = .or)
      (x y : List Bool) (he : x.length = y.length) (hh : ordered x y) :
      ordered (wires p x) (wires p y) := by
    induction p generalizing x y with
    | nil => exact hh
    | cons g p ih =>
      apply ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      · simp [he]
      · exact ordered_append he hh (fun i => by
          cases i with
          | zero => exact g_mono g (hp g (by simp)) hh
          | succ => simp)
  exact H C.gates (fun g hg => by simpa using (hm g hg).1) x y h ho

private lemma w_append (p q : List Gate) (x : List Bool) :
    wires (p++q) x = wires q (wires p x) := by simp [Circuit.wires,List.foldl_append]

private lemma w_length (p : List Gate) (x : List Bool) :
    (wires p x).length = x.length+p.length := by
  induction p generalizing x with
  | nil => simp [Circuit.wires]
  | cons g p ih =>
    change (wires p (x++[_])).length = _
    rw [ih]
    simp
    omega

private lemma w_old (p : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (wires p x).getD i false = x.getD i false := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih =>
    change (wires p (x++[_])).getD i false = _
    rw [ih _ (by simp; omega),List.getD_append _ _ _ _ hi]

private def good (N : ℕ) (p : List Gate) := Monotone2 ⟨p,0⟩ ∧ ReadsBack N ⟨p,0⟩

private lemma good_push {N : ℕ} {p : List Gate} (h : good N p) (g : Gate)
    (ho : g.op = .and ∨ g.op = .or) (hg : g.inputs.length ≤ 2)
    (hb : ∀ i ∈ g.inputs, i < N+p.length) : good N (p++[g]) := by
  refine ⟨?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.1 a ha
    · rw [List.mem_singleton.mp ha]
      exact ⟨by simpa using ho,hg⟩
  · intro j hj i hi
    change i ∈ ((p++[g]).getD j ⟨.or,[]⟩).inputs at hi
    rcases lt_or_ge j p.length with h' | h'
    · rw [List.getD_append _ _ _ _ h'] at hi
      exact h.2 j h' i hi
    · have he : j=p.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      exact hb i (by simpa using hi)

private inductive Form
  | var : ℕ → Form
  | bit : Bool → Form
  | gate : Bool → Form → Form → Form

private def op (b : Bool) : GateOp := if b then .and else .or

private def fEval (x : List Bool) : Form → Bool
  | .var i => x.getD i false
  | .bit b => b
  | .gate b f g => (op b).eval [fEval x f,fEval x g]

private def fOK (N : ℕ) : Form → Prop
  | .var i => i < N
  | .bit _ => True
  | .gate _ f g => fOK N f ∧ fOK N g

private lemma gate_value (N : ℕ) (p : List Gate) (g : Gate) (x : List Bool) (hx : x.length=N) :
    (wires (p++[g]) x).getD (N+p.length) false =
      g.op.eval (g.inputs.map (fun i => (wires p x).getD i false)) := by
  have he : (wires p x).length=N+p.length := by rw [w_length,hx]
  rw [w_append,←he]
  change (wires p x++[_]).getD (wires p x).length false = _
  simp

private lemma compile_from (N : ℕ) (f : Form) (hf : fOK N f) (p : List Gate) (hp : good N p) :
    ∃ (q : List Gate) (i : ℕ), good N (p++q) ∧ i < N+(p++q).length ∧
      ∀ x : List Bool, x.length=N → (wires (p++q) x).getD i false=fEval x f := by
  induction f generalizing p with
  | var i =>
    refine ⟨[],i,by simpa using hp,by have h : i < N := hf; simp; omega,?_⟩
    intro x hx
    exact w_old _ x i (hx.symm ▸ (show i < N from hf))
  | bit b =>
    let g : Gate := ⟨op b,[]⟩
    have hh : g.op = .and ∨ g.op = .or := by cases b <;> simp [g,op]
    refine ⟨[g],N+p.length,good_push hp g hh (by simp [g]) (by simp [g]),by simp,?_⟩
    intro x hx
    rw [gate_value _ _ _ x hx]
    cases b <;> rfl
  | gate b f g ih ih' =>
    obtain ⟨q,i,hq,hi,hf'⟩ := ih hf.1 p hp
    obtain ⟨r,j,hr,hj,hg'⟩ := ih' hf.2 (p++q) hq
    let z : Gate := ⟨op b,[i,j]⟩
    let s := (p++q)++r
    have hi' : i < N+s.length := by simp only [s,List.length_append] at hi ⊢; omega
    have hz : good N (s++[z]) :=
      good_push hr z (by cases b <;> simp [z,op]) (by simp [z]) (by
        intro w hw
        change w ∈ [i,j] at hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl | rfl <;> assumption)
    refine ⟨q++r++[z],N+s.length,by simpa only [s,List.append_assoc] using hz,?_,?_⟩
    · simp only [s,List.length_append,List.length_singleton]
      omega
    · intro x hx
      rw [show p ++ (q++r++[z])=s++[z] by simp [s,List.append_assoc],gate_value _ _ _ x hx]
      have hio : (wires s x).getD i false = fEval x f := by
        dsimp [s]
        rw [w_append,w_old _ _ _ (by rw [w_length,hx]; exact hi)]
        exact hf' x hx
      have hjv : (wires s x).getD j false = fEval x g := hg' x hx
      simp only [z,List.map_cons,List.map_nil,hio,hjv]
      rfl

private lemma compile_many (N b : ℕ) (fs : Fin b → Form) (hf : ∀ i, fOK N (fs i))
    (p : List Gate) (hp : good N p) :
    ∃ q : List Gate, good N (p++q) ∧ ∃ tap : Fin b → ℕ,
      ∀ i, tap i < N+(p++q).length ∧
        ∀ x : List Bool, x.length=N → (wires (p++q) x).getD (tap i) false = fEval x (fs i) := by
  induction b generalizing p with
  | zero => exact ⟨[],by simpa using hp,Fin.elim0,fun i => Fin.elim0 i⟩
  | succ b ih =>
    obtain ⟨q,k,hq,hk,hval⟩ := compile_from N (fs 0) (hf 0) p hp
    obtain ⟨r,hr,t,ht⟩ := ih (fun i => fs i.succ) (fun i => hf i.succ) (p++q) hq
    refine ⟨q++r,by simpa only [List.append_assoc] using hr,Fin.cons k t,fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · refine ⟨by simp only [Fin.cons_zero,List.length_append] at hk ⊢; omega,?_⟩
      intro x hx
      rw [Fin.cons_zero,← List.append_assoc,w_append,w_old _ _ _ (by rw [w_length,hx]; exact hk)]
      exact hval x hx
    · simpa only [Fin.cons_succ,List.append_assoc] using ht i

private def term : List ℕ → Form
  | [] => .bit true
  | i::t => .gate true (.var i) (term t)

private def terms : List (List ℕ) → Form
  | [] => .bit false
  | a::s => .gate false (term a) (terms s)

private lemma term_ok (N : ℕ) (t : List ℕ) (h : ∀ i ∈ t, i < N) : fOK N (term t) := by
  induction t with
  | nil => trivial
  | cons i t ih => exact ⟨h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

private lemma terms_ok (N : ℕ) (s : List (List ℕ)) (h : ∀ t ∈ s, ∀ i ∈ t, i < N) :
    fOK N (terms s) := by
  induction s with
  | nil => trivial
  | cons a s ih => exact ⟨term_ok N a (h a (by simp)),ih (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩

private lemma term_value (x : List Bool) (t : List ℕ) :
    fEval x (term t)=true ↔ ∀ i ∈ t, x.getD i false=true := by
  induction t with
  | nil => simp [term,fEval]
  | cons i t ih =>
    simp only [term,fEval,op,ite_true,GateOp.eval,List.all_cons,id_eq,List.all_nil,Bool.and_true,
      Bool.and_eq_true,ih,List.mem_cons]
    constructor
    · rintro ⟨h,hh⟩ w (rfl|hw)
      · exact h
      · exact hh w hw
    · intro h
      exact ⟨h _ (Or.inl rfl),fun a ha => h _ (Or.inr ha)⟩

private lemma terms_value (x : List Bool) (s : List (List ℕ)) :
    fEval x (terms s)=true ↔ ∃ t ∈ s, ∀ i ∈ t, x.getD i false=true := by
  induction s with
  | nil => simp [terms,fEval]
  | cons a s ih => simp [terms,fEval,op,GateOp.eval,term_value,ih,exists_eq_or_imp]

private lemma realize {X : Type} [Fintype X] (N b : ℕ) (w : X → List Bool) (f : Fin b → X → Bool)
    (hw : ∀ x, (w x).length=N)
    (hf : ∀ i x y, ordered (w x) (w y) → f i x=true → f i y=true) :
    ∃ (C : Circuit) (tap : Fin b → ℕ), Monotone2 C ∧ ReadsBack N C ∧
      (∀ i, tap i < N+C.size) ∧ ∀ x i, (C.wires (w x)).getD (tap i) false=f i x := by
  classical
  let pattern (x : X) := (List.range N).filter (fun i => (w x).getD i false)
  let ts (i : Fin b) := ((Finset.univ.filter (fun x => f i x=true)).toList).map pattern
  have hl (i : Fin b) (t : List ℕ) (ht : t ∈ ts i) (j : ℕ) (hj : j ∈ t) : j < N := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mp (List.mem_filter.mp hj).1
  obtain ⟨C,hC,tap,he⟩ := compile_many N b (fun i => terms (ts i))
    (fun i => terms_ok _ _ (hl i)) [] (by simp [good,Monotone2,ReadsBack])
  refine ⟨⟨[]++C,0⟩,tap,hC.1,hC.2,fun i => (he i).1,?_⟩
  intro y i
  rw [(he i).2 _ (hw y)]
  apply Bool.eq_iff_iff.mpr
  rw [terms_value]
  constructor
  · rintro ⟨t,ht,h₁⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    have hx' := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
    apply hf i x y _ hx'
    intro j hj
    by_cases hb : j < N
    · exact h₁ j (List.mem_filter.mpr ⟨List.mem_range.mpr hb,hj⟩)
    · rw [List.getD_eq_default _ _ (by rw [hw]; exact Nat.le_of_not_gt hb)] at hj
      contradiction
  · intro hy
    refine ⟨pattern y,List.mem_map.mpr ⟨y,Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩),rfl⟩,?_⟩
    exact fun j hj => (List.mem_filter.mp hj).2

private noncomputable def lit (p : ℕ) (i : Fin p) (S : Finset (Fin p)) : List Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn fun j : Fin p => decide (i=j ∧ j∈S)

private def dark (p : ℕ) : List Bool := List.ofFn (fun _ : Fin p => false)

private lemma lit_length (p : ℕ) (i : Fin p) (S : Finset (Fin p)) : (lit p i S).length=p := by simp [lit]
private lemma dark_length (p : ℕ) : (dark p).length=p := by simp [dark]

private lemma dark_lit (p : ℕ) (i : Fin p) (S : Finset (Fin p)) (h : i ∉ S) :
    lit p i S=dark p := by
  unfold lit dark
  congr 1
  funext j
  have he : ¬ (i=j ∧ j∈S) := fun ⟨e,h'⟩ => h (e.symm ▸ h')
  exact @decide_eq_false _ (Classical.propDecidable _) he

private lemma dark_min (p : ℕ) (w : List Bool) : ordered (dark p) w := by
  intro i h
  by_cases h' : i < p
  · have he : i < (dark p).length := by simp [dark,h']
    rw [List.getD_eq_getElem _ _ he] at h
    simp [dark] at h
  · rw [List.getD_eq_default _ _ (by rw [dark_length]; omega)] at h
    contradiction

private lemma ofFn_at {p : ℕ} (f : Fin p → Bool) (j : Fin p) :
    (List.ofFn f).getD j.val false = f j := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

private lemma get_lit (p : ℕ) (i j : Fin p) (S : Finset (Fin p)) :
    (lit p i S).getD j.val false=true ↔ i=j ∧ j∈S := by
  unfold lit
  rw [ofFn_at]
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

private lemma base_same {n : ℕ} {i j : Fin n} {S T : Finset (Fin n)} (h : ordered (lit n i S) (lit n j T))
    (hi : i∈S) : i=j ∧ j∈T := by
  have hA := h i.val ((get_lit _ _ _ _).2 ⟨rfl,hi⟩)
  have hB := (get_lit _ _ _ _).1 hA
  exact ⟨hB.1.symm,hB.1 ▸ hB.2⟩

private noncomputable def marks {b : ℕ} (z : Finset (Fin b)) : List Bool :=
  List.ofFn fun i => @decide (i∈z) (Classical.propDecidable _)

private lemma marks_order {b : ℕ} {s t : Finset (Fin b)} :
    ordered (marks s) (marks t) ↔ s ⊆ t := by
  constructor
  · intro h i hi
    have hh := h i.val
    simp only [marks,ofFn_at,decide_eq_true_eq] at hh
    exact hh hi
  · intro h i hi
    by_cases hi' : i < b
    · let k : Fin b := ⟨i,hi'⟩
      have hs : (marks s).getD i false = @decide (k∈s) (Classical.propDecidable _) := ofFn_at _ k
      have ht : (marks t).getD i false = @decide (k∈t) (Classical.propDecidable _) := ofFn_at _ k
      exact ht.trans (@decide_eq_true _ (Classical.propDecidable _)
        (h (@of_decide_eq_true _ (Classical.propDecidable _) (hs.symm.trans hi))))
    · rw [List.getD_eq_default _ _ (by simpa [marks] using Nat.le_of_not_gt hi')] at hi
      contradiction

private noncomputable def high {b : ℕ} (C : Circuit) (tap : Fin b → ℕ) (x : List Bool) :
    Finset (Fin b) := Finset.univ.filter (fun h => (C.wires x).getD (tap h) false=false)

private lemma in_high {b : ℕ} (C : Circuit) (tap : Fin b → ℕ) (x : List Bool) (i : Fin b) :
    i ∈ high C tap x ↔ (C.wires x).getD (tap i) false=false := by
  simp only [high,Finset.mem_filter,Finset.mem_univ,true_and]

private lemma high_anti {b : ℕ} {H : Circuit} (hH : Monotone2 H) {tap : Fin b → ℕ} {x y : List Bool}
    (hl : x.length = y.length) (hle : ordered x y) : high H tap y ⊆ high H tap x := by
  intro i hi
  rw [in_high] at hi ⊢
  cases hx : (H.wires x).getD (tap i) false
  · rfl
  · have hh := wires_mono H hH hl hle (tap i) hx
    rw [hi] at hh
    cases hh

private abbrev Col (d : ℕ) := Fin (2^d)
private abbrev Table (n d : ℕ) := Fin n → Col d → Bool

private noncomputable def live {n d : ℕ} (A : Table n d) (T : Finset (Fin n)) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  T.filter (fun i => ∃ j k, A i j≠A i k)

private noncomputable def colDiff {d : ℕ} (f g : Col d → Bool) : Finset (Col d) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j => f j≠g j)

private def balanced {n d : ℕ} (A : Table n d) (T : Finset (Fin n)) : Prop :=
  ∀ i∈live A T, ∀ k∈live A T, i≠k → 2*(colDiff (A i) (A k)).card=2^d

private def distinguishes {n d : ℕ} (A : Table n d) (T : Finset (Fin n)) : Prop :=
  ∀ j k : Col d, j≠k → ∃ i∈T, A i j≠A i k

private def uniformAt {n d : ℕ} (A : Table n d) (j : Col d) : Prop :=
  ∀ i, A i j=true → ∀ k, A i k=true

private noncomputable def mask {n : ℕ} (T : Finset (Fin n)) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ \ T

private noncomputable def front {n d : ℕ} (T : Finset (Fin n)) (i : Fin n) (j : Col d) : List Bool :=
  lit n i (mask T) ++ lit _ j Finset.univ

private noncomputable def blank (n : ℕ) {d : ℕ} (j : Col d) : List Bool :=
  List.replicate n false ++ lit _ j Finset.univ

private noncomputable def back {n d : ℕ} (i : Fin n) (z : Finset (Fin d)) : List Bool :=
  lit n i Finset.univ ++ marks z

private lemma front_len {n d : ℕ} (T : Finset (Fin n)) (i : Fin n) (j : Col d) :
    (front T i j).length=n+2^d := by simp [front,lit]

private lemma blank_len (n : ℕ) {d : ℕ} (j : Col d) : (blank n j).length=n+2^d := by simp [blank,lit]

private lemma back_len {n d : ℕ} (i : Fin n) (z : Finset (Fin d)) : (back i z).length=n+d := by
  simp [back,lit,marks]

private lemma front_blank {n d : ℕ} {T : Finset (Fin n)} {i : Fin n} (hi : i∈T) (j : Col d) :
    front T i j=blank n j := by
  unfold front blank
  rw [dark_lit _ _ _ (by simpa [mask] using hi),dark,List.ofFn_const]

private lemma blank_le {n d : ℕ} (T : Finset (Fin n)) (i : Fin n) (j : Col d) :
    ordered (blank n j) (front T i j) := by
  unfold blank front
  rw [← List.ofFn_const]
  exact ordered_append (by simp [dark,lit]) (dark_min _ _) (fun _ h => h)

private lemma back_order {n d : ℕ} (i : Fin n) {s t : Finset (Fin d)} (h : s ⊆ t) :
    ordered (back i s) (back i t) :=
  ordered_append rfl (fun _ h => h) (marks_order.mpr h)

private def Fits {n d : ℕ} (A : Table n d) (T : Finset (Fin n)) (B : Col d → Finset (Fin d)) : Prop :=
  ∃ (H M : Circuit) (tap : Fin d → ℕ),
    Monotone2 H ∧ Monotone2 M ∧ ReadsBack (n+2^d) H ∧ ReadsBack (n+d) M ∧
    (∀ h, tap h < n+2^d+H.size) ∧ M.output < n+d+M.size ∧
    (∀ j, high H tap (blank n j)=B j) ∧
    ∀ i j, M.eval (back i (high H tap (front T i j)))=A i j

private def Codes {n d : ℕ} (A : Table n d) (T : Finset (Fin n)) (B : Col d → Finset (Fin d)) :=
  (∀ j k, B j ⊆ B k → ∀ i∈T, A i j=true → A i k=true) ∧ (∀ j, B j=∅ → uniformAt A j)

private lemma necessary {n d : ℕ} {A : Table n d} {T : Finset (Fin n)} {B : Col d → Finset (Fin d)}
    (h : Fits A T B) : Codes A T B := by
  obtain ⟨H,M,t,hH,hM,_,_,_,_,hBlank,he⟩ := h
  have hsub (i : Fin n) (j : Col d) : high H t (front T i j) ⊆ B j := by
    rw [← hBlank]
    exact high_anti hH (by rw [blank_len,front_len]) (blank_le _ _ _)
  have hprop (i : Fin n) (j k : Col d)
      (h : high H t (front T i j) ⊆ high H t (front T i k)) (hy : A i j=true) :
      A i k=true := by
    have hh := wires_mono M hM (by rw [back_len,back_len]) (back_order i h) M.output
    exact (he i k).symm.trans (hh ((he i j).trans hy))
  refine ⟨?_,?_⟩
  · intro j k h i hi
    apply hprop
    simpa only [front_blank hi,hBlank] using h
  · intro j hj i hy k
    have hh : high H t (front T i j)=∅ := Finset.subset_empty.mp (hj ▸ hsub i j)
    exact hprop i j k (by rw [hh]; exact Finset.empty_subset _) hy

private noncomputable def lead {n : ℕ} (T : Finset (Fin n)) (r : Option (Fin n)) : List Bool :=
  match r with
  | none => List.replicate n false
  | some i => lit n i (mask T)

private lemma lead_len {n : ℕ} (T : Finset (Fin n)) (r : Option (Fin n)) :
    (lead T r).length=n := by cases r <;> simp [lead,lit]

private noncomputable def desired {n d : ℕ} (A : Table n d) (T : Finset (Fin n))
    (B : Col d → Finset (Fin d)) (r : Option (Fin n)) (j : Col d) : Finset (Fin d) :=
  if ∃ i, r = some i ∧ i∉T ∧ A i j=false then ∅ else B j

set_option maxHeartbeats 1200000 in
private lemma sufficient {n d : ℕ} {A : Table n d} {T : Finset (Fin n)}
    {B : Col d → Finset (Fin d)} (hB : Codes A T B) : Fits A T B := by
  classical
  let X := Option (Fin n) × Col d
  let Y := Fin n × Col d
  let D (x : X) := desired A T B x.1 x.2
  let F (x : X) := lead T x.1 ++ lit _ x.2 Finset.univ
  have hFront (x y : X) (h : ordered (F x) (F y)) : D y ⊆ D x := by
    have hh := unappend (by rw [lead_len,lead_len]) h
    have hj := (base_same hh.2 (Finset.mem_univ _)).1
    by_cases hx : ∃ i, x.1 = some i ∧ i∉T ∧ A i x.2=false
    · obtain ⟨i,hi,ht,ha⟩ := hx
      have hm : i ∈ mask T := by simp [mask,ht]
      have hi' : y.1=some i := by
        have he := hh.1
        rw [hi] at he
        cases hy : y.1 with
        | none =>
          rw [hy] at he
          change ordered (lit _ i (mask T)) (List.replicate n false) at he
          have ht := he i.val ((get_lit _ _ _ _).mpr ⟨rfl,hm⟩)
          rw [← List.ofFn_const] at ht
          have hh : false=true := by simpa using dark_min n [] i.val ht
          exact (Bool.false_ne_true hh).elim
        | some k =>
          rw [hy] at he
          have hk := (base_same he hm).1
          exact congrArg some hk.symm
      have he : x=y := Prod.ext (hi.trans hi'.symm) hj
      exact he ▸ (fun _ h => h)
    · have he : D x=B x.2 := by simp [D,desired,hx]
      rw [he,hj]
      by_cases hy : ∃ i, y.1 = some i ∧ i∉T ∧ A i y.2=false <;> simp [D,desired,hy]
  let G (y : Y) := back y.1 (D (some y.1,y.2))
  have hBack (x y : Y) (h : ordered (G x) (G y)) (hx : A x.1 x.2=true) : A y.1 y.2=true := by
    have hh := unappend (by rw [lit_length,lit_length]) h
    have hi := (base_same hh.1 (Finset.mem_univ _)).1
    have hsub := marks_order.mp hh.2
    have ex : D (some x.1,x.2)=B x.2 := by simp [D,desired,hx]
    rw [ex] at hsub
    by_cases ht : x.1∈T
    · have hy : y.1∈T := hi ▸ ht
      have ey : D (some y.1,y.2)=B y.2 := by simp [D,desired,hy]
      rw [ey] at hsub
      simpa only [hi] using hB.1 _ _ hsub _ ht hx
    · by_contra hy
      have ht' : y.1∉T := hi ▸ ht
      have hf : A y.1 y.2=false := by cases h : A y.1 y.2 <;> simp_all
      have ey : D (some y.1,y.2)=∅ := by simp [D,desired,ht',hf]
      rw [ey] at hsub
      exact hy (by simpa only [hi] using hB.2 _ (Finset.subset_empty.mp hsub) _ hx y.2)
  obtain ⟨H,t,hH,hRH,hOH,heH⟩ := realize (n+2^d) d F
    (fun i x => @decide (i∉D x) (Classical.propDecidable _))
    (fun x => by simp [F,lead_len,lit_length])
    (fun i x y h => by simpa only [decide_eq_true_eq] using fun hn hi => hn (hFront x y h hi))
  obtain ⟨M₀,mt,hM,hRM,hOM,heM⟩ := realize (n+d) 1 G
    (fun _ x => A x.1 x.2) (fun _ => back_len _ _) (fun _ => hBack)
  let M : Circuit := ⟨M₀.gates,mt 0⟩
  have hD (x : X) : high H t (F x)=D x := by
    ext h
    rw [in_high,heH x h,decide_eq_false_iff_not]
    simp
  refine ⟨H,M,t,hH,hM,hRH,hRM,hOH,hOM 0,?_,?_⟩
  · intro j
    change high H t (F (none,j))=B j
    rw [hD]
    simp [D,desired]
  · intro i j
    change M.eval (back i (high H t (F (some i,j))))=A i j
    rw [hD]
    exact heM (i,j) 0

private lemma cube_card (d : ℕ) : Fintype.card (Finset (Fin d))=2^d := by
  rw [Fintype.card_finset,Fintype.card_fin]

private lemma injective_code {n d : ℕ} {A : Table n d} {T : Finset (Fin n)}
    {B : Col d → Finset (Fin d)} (hS : distinguishes A T) (hB : Codes A T B) :
    Function.Injective B := by
  intro j k he
  by_contra hn
  obtain ⟨i,hi,hA⟩ := hS j k hn
  apply hA
  exact Bool.eq_iff_iff.mpr ⟨hB.1 j k he.le i hi,hB.1 k j he.ge i hi⟩

private lemma live_mem {n d : ℕ} {A : Table n d} {T : Finset (Fin n)} (i : Fin n) :
    i ∈ live A T ↔ i∈T ∧ ∃ j k, A i j≠A i k := by simp only [live,Finset.mem_filter]

set_option maxHeartbeats 1200000 in
private lemma rigidity {n d : ℕ} {A : Table n d} {T : Finset (Fin n)}
    {B : Col d → Finset (Fin d)} (hD : balanced A T) (hS : distinguishes A T) (hB : Codes A T B) :
    ((live A T).card=d ∧ ∃ u, uniformAt A u) ∧
      ∃ p : Fin d ≃ ↥(live A T), ∀ j h, h∈B j ↔ A (p h).val j=true := by
  classical
  let I := ↥(live A T)
  let e : Col d ≃ Finset (Fin d) :=
    Equiv.ofBijective B ((Fintype.bijective_iff_injective_and_card B).mpr
      ⟨injective_code hS hB,by rw [Fintype.card_fin,cube_card]⟩)
  let f (i : I) (s : Finset (Fin d)) := A i.val (e.symm s)
  have hMono (i : I) : Monotone (f i) := by
    intro s t hs
    have hsub : B (e.symm s) ⊆ B (e.symm t) := by
      change e (e.symm s) ⊆ e (e.symm t)
      simpa only [Equiv.apply_symm_apply] using hs
    have hAi := hB.1 _ _ hsub i.val ((live_mem _).mp i.2).1
    cases h : f i s
    · simp [h]
    · have h' : f i t=true := hAi h
      simp [h,h']
  have hLive (i : I) : ∃ s t, f i s≠f i t := by
    obtain ⟨_,j,k,h⟩ := (live_mem _).mp i.2
    exact ⟨e j,e k,by simpa only [f,Equiv.symm_apply_apply] using h⟩
  have hDist (i k : I) (hi : i≠k) :
      2*(differs (f i) (f k)).card = Fintype.card (Finset (Fin d)) := by
    have h := hD i.val i.2 k.val k.2 (fun h => hi (Subtype.ext h))
    have hm : (colDiff (A i.val) (A k.val)).map e.toEmbedding = differs (f i) (f k) := by
      ext s
      simp only [Finset.mem_map,differs,colDiff,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,hj,rfl⟩
        simpa only [f,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hj
      · intro hs
        exact ⟨e.symm s,hs,e.apply_symm_apply s⟩
    rw [←hm,Finset.card_map,cube_card]
    exact h
  have hSep (s t : Finset (Fin d)) (h : s≠t) : ∃ i : I, f i s≠f i t := by
    obtain ⟨i,hi,hA⟩ := hS (e.symm s) (e.symm t) (fun he => h (e.symm.injective he))
    exact ⟨⟨i,(live_mem _).mpr ⟨hi,_,_,hA⟩⟩,hA⟩
  obtain ⟨p,hp⟩ := cube_rigid f hMono hLive hDist hSep
  refine ⟨⟨?_,e.symm ∅,hB.2 _ (e.apply_symm_apply ∅)⟩,p,?_⟩
  · have hh := (Fintype.card_congr p).symm
    change Fintype.card ↥(live A T)=Fintype.card (Fin d) at hh
    rwa [Fintype.card_coe,Fintype.card_fin] at hh
  · intro j h
    have h' := congrFun (hp h) (e j)
    rw [show f (p h) (e j)=A (p h).val j by simp [f]] at h'
    change h∈e j ↔ A (p h).val j=true
    rw [h']
    simp [project]

private lemma exists_code {n d : ℕ} {A : Table n d} {T : Finset (Fin n)}
    (hS : distinguishes A T) (hC : (live A T).card=d) {u : Col d} (hu : uniformAt A u) :
    ∃ B : Col d → Finset (Fin d), Codes A T B := by
  classical
  let p : Fin d ≃ ↥(live A T) := Fintype.equivOfCardEq (by simp [hC])
  let B (j : Col d) := Finset.univ.filter (fun h : Fin d => A (p h).val j=true)
  have hB (j : Col d) (a : Fin d) : a∈B j ↔ A (p a).val j=true := by simp [B]
  have hMono (j k : Col d) (h : B j ⊆ B k) (i : Fin n) (hi : i∈T) (hA : A i j=true) :
      A i k=true := by
    by_cases hv : i∈live A T
    · let a : Fin d := p.symm ⟨i,hv⟩
      have he : (p a).val=i := congrArg Subtype.val (p.apply_symm_apply ⟨i,hv⟩)
      have hY := (hB _ a).mp (h ((hB j a).mpr (he.symm ▸ hA)))
      simpa only [he] using hY
    · by_contra hh
      exact hv ((live_mem _).mpr ⟨hi,j,k,fun e => hh (e ▸ hA)⟩)
  have hz : B u=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,j,k,h⟩ := (live_mem _).mp (p i).2
    have hAll := hu _ ((hB u i).mp hi)
    exact h ((hAll j).trans (hAll k).symm)
  refine ⟨B,hMono,fun j hj => ?_⟩
  have he : B j=B u := hj.trans hz.symm
  have hEq : j=u := by
    by_contra hn
    obtain ⟨i,hi,h⟩ := hS j u hn
    exact h (Bool.eq_iff_iff.mpr ⟨hMono j u he.le i hi,hMono u j he.ge i hi⟩)
  rw [hEq]
  exact hu

private noncomputable def asSet {d : ℕ} (f : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter (fun h => f h=true)

private lemma in_asSet {d : ℕ} (f : Fin d → Bool) (h : Fin d) : h∈asSet f ↔ f h=true := by
  simp [asSet]

private lemma in_high_not {d : ℕ} (H : Circuit) (t : Fin d → ℕ) (x : List Bool) (h : Fin d) :
    h∈high H t x ↔ (!(H.wires x).getD (t h) false)=true := by
  rw [in_high]
  cases (H.wires x).getD (t h) false <;> simp

private lemma makes_marks {d : ℕ} (H : Circuit) (t : Fin d → ℕ) (x : List Bool) :
    List.ofFn (fun h => !(H.wires x).getD (t h) false) = marks (high H t x) := by
  unfold marks
  congr 1
  funext i
  exact (Bool.eq_iff_iff.mpr ((in_high_not H t x i).symm.trans
    (Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _) )).symm))

private def BitFit {n d : ℕ} (A : Table n d) (T : Finset (Fin n)) (B : Col d → Fin d → Bool) : Prop :=
  ∃ (H M : Circuit) (tap : Fin d → ℕ),
    Monotone2 H ∧ Monotone2 M ∧ ReadsBack (n+2^d) H ∧ ReadsBack (n+d) M ∧
    (∀ h, tap h < n+2^d+H.size) ∧ M.output < n+d+M.size ∧
    (∀ j h, B j h=!(H.wires (blank n j)).getD (tap h) false) ∧
    ∀ i j, M.eval (lit n i Finset.univ ++ List.ofFn (fun h =>
      !(H.wires (front T i j)).getD (tap h) false))=A i j

private lemma bits_iff {n d : ℕ} (A : Table n d) (T : Finset (Fin n)) (B : Col d → Fin d → Bool) :
    BitFit A T B ↔ Fits A T (fun j => asSet (B j)) := by
  constructor
  · rintro ⟨H,M,t,hH,hM,hRH,hRM,ht,hm,h1,h2⟩
    refine ⟨H,M,t,hH,hM,hRH,hRM,ht,hm,?_,?_⟩
    · intro j
      ext h
      rw [in_high_not,in_asSet,h1]
    · intro i j
      have hh := h2 i j
      rw [makes_marks] at hh
      exact hh
  · rintro ⟨H,M,t,hH,hM,hRH,hRM,ht,hm,h1,h2⟩
    refine ⟨H,M,t,hH,hM,hRH,hRM,ht,hm,?_,?_⟩
    · intro j h
      apply Bool.eq_iff_iff.mpr
      have he : high H t (blank n j)=asSet (B j) := h1 j
      rw [← in_asSet,← he,in_high_not]
    · intro i j
      rw [makes_marks]
      exact h2 i j

private lemma main {n d : ℕ} (A : Table n d) (T : Finset (Fin n))
    (hD : balanced A T) (hS : distinguishes A T) :
    ((∃ B, BitFit A T B) ↔ (live A T).card=d ∧ ∃ u, uniformAt A u) ∧
      ∀ B, BitFit A T B → ∃ p : Fin d ≃ ↥(live A T), ∀ j h, B j h=A (p h).val j := by
  constructor
  · constructor
    · rintro ⟨B,hB⟩
      exact (rigidity hD hS (necessary ((bits_iff A T B).mp hB))).1
    · rintro ⟨hC,u,hu⟩
      obtain ⟨B,hB⟩ := exists_code hS hC hu
      let X (j : Col d) (h : Fin d) : Bool := @decide (h∈B j) (Classical.propDecidable _)
      refine ⟨X,(bits_iff A T X).mpr ?_⟩
      have hX : (fun j => asSet (X j))=B := by
        funext j
        ext i
        rw [in_asSet]
        exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
      rw [hX]
      exact sufficient hB
  · intro B hB
    obtain ⟨p,hp⟩ := (rigidity hD hS (necessary ((bits_iff A T B).mp hB))).2
    exact ⟨p,fun j h => Bool.eq_iff_iff.mpr ((in_asSet _ _).symm.trans (hp j h))⟩


open scoped BigOperators Classical
noncomputable section
abbrev F := ZMod 2
abbrev WV (d : ℕ) := Fin d→F

theorem f_double (a : F) : a+a=0 := by fin_cases a <;> decide
theorem f_eq_01 (a : F) : a=0 ∨ a=1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem f_zero (a b : F) : a+b=0 ↔ a=b := by
  rcases f_eq_01 a with rfl|rfl <;> rcases f_eq_01 b with rfl|rfl <;> decide

theorem v_double {d : ℕ} (a : WV d) : a+a=0 := by
  funext j
  exact f_double (a j)

theorem v_cancel {d : ℕ} (a b : WV d) : a+(a+b)=b := by rw [←add_assoc,v_double,zero_add]

theorem v_zero {d : ℕ} (a b : WV d) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    have h' : a+(a+b)=a := by rw [h,add_zero]
    simpa only [v_cancel] using h'.symm
  · rintro rfl
    exact v_double _

def wDot {d : ℕ} (a b : WV d) : F := ∑ i,a i*b i

def wBilin (d : ℕ) : LinearMap.BilinForm F (WV d) := dotProductBilin F F

theorem wBilin_apply {d : ℕ} (a b : WV d) : wBilin d a b=wDot a b := rfl

theorem w_comm {d : ℕ} (a b : WV d) : wDot a b=wDot b a := by simp only [wDot,mul_comm]

theorem w_addL {d : ℕ} (a b c : WV d) : wDot (a+b) c=wDot a c+wDot b c :=
  LinearMap.congr_fun ((wBilin d).map_add a b) c

theorem w_addR {d : ℕ} (a b c : WV d) : wDot a (b+c)=wDot a b+wDot a c :=
  ((wBilin d) a).map_add b c

theorem w_smulL {d : ℕ} (a : F) (b c : WV d) : wDot (a • b) c=a*wDot b c :=
  LinearMap.congr_fun ((wBilin d).map_smul a b) c

theorem w_zeroL {d : ℕ} (x : WV d) : wDot 0 x=0 := by simp [wDot]
theorem w_zeroR {d : ℕ} (x : WV d) : wDot x 0=0 := by rw [w_comm,w_zeroL]

def delta {d : ℕ} (i : Fin d) : WV d := fun j=>if j=i then 1 else 0

theorem w_delta {d : ℕ} (i : Fin d) (x : WV d) : wDot (delta i) x=x i := by
  unfold wDot
  rw [Finset.sum_eq_single i]
  · simp [delta]
  · intro j _ hj
    simp [delta,hj]
  · simp

theorem w_choose {d : ℕ} (h : WV d) (hh : h≠0) : ∃ p,wDot p h=1 := by
  have he : ∃ i,h i≠0 := by
    by_contra! hn
    exact hh (funext hn)
  obtain ⟨i,hi⟩ := he
  exact ⟨delta i,(w_delta i h).trans ((f_eq_01 (h i)).resolve_left hi)⟩

theorem w_nondeg (d : ℕ) : (wBilin d).Nondegenerate := by
  constructor
  · intro a ha
    funext i
    exact (w_delta i a).symm.trans ((w_comm a (delta i)).symm.trans (ha (delta i)))
  · intro a ha
    funext i
    exact (w_delta i a).symm.trans (ha (delta i))

theorem w_finrank (d : ℕ) : Module.finrank F (WV d)=d := by simp [WV,Module.finrank_fintype_fun_eq_card]

def normal {d : ℕ} (L : Finset (WV d)) (z : WV d) : Prop :=
  ∀ t ∈ L,∀ u ∈ L,wDot (t+u) z=0

theorem normal_eq {d : ℕ} (L : Finset (WV d)) (z : WV d) :
    normal L z ↔ ∀ t ∈ L,∀ u ∈ L,wDot t z=wDot u z := by
  unfold normal
  simp only [w_addL,f_zero]

theorem normal_add {d : ℕ} {L : Finset (WV d)} {x y : WV d} (hx : normal L x) (hy : normal L y) :
    normal L (x+y) := by
  intro t ht u hu
  rw [w_addR,hx t ht u hu,hy t ht u hu,zero_add]

def spanAt {d : ℕ} (L : Finset (WV d)) (t : WV d) : Submodule F (WV d) :=
  Submodule.span F (Set.range (fun u : ↥(L.erase t)=>u.val+t))

theorem ortho_spanAt {d : ℕ} (L : Finset (WV d)) (t : WV d) (ht : t ∈ L) (z : WV d) :
    z ∈ (wBilin d).orthogonal (spanAt L t) ↔ normal L z := by
  have he : z ∈ (wBilin d).orthogonal (spanAt L t) ↔ ∀ u ∈ L.erase t,wDot (u+t) z=0 := by
    have hk : z ∈ (wBilin d).orthogonal (spanAt L t) ↔ spanAt L t ≤ LinearMap.ker ((wBilin d) z) := by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff,SetLike.le_def,LinearMap.mem_ker,wBilin_apply,w_comm z]
    rw [hk]
    rw [spanAt,Submodule.span_le]
    simp only [Set.range_subset_iff,SetLike.mem_coe,LinearMap.mem_ker,wBilin_apply,Subtype.forall,w_comm z]
  rw [he,normal_eq]
  simp only [w_addL,f_zero,Finset.mem_erase]
  constructor
  · intro h
    have hh (u : WV d) (hu : u ∈ L) : wDot u z=wDot t z := by
      by_cases he : u=t
      · rw [he]
      · exact h u ⟨he,hu⟩
    exact fun u hu v hv=>(hh u hu).trans (hh v hv).symm
  · exact fun h u hu=>h u hu.2 t ht

theorem spanAt_le {d : ℕ} (L : Finset (WV d)) (t : WV d) :
    Module.finrank F (spanAt L t) ≤ (L.erase t).card := by
  calc
    _ ≤ Fintype.card ↥(L.erase t) := finrank_range_le_card (R:=F) (fun u : ↥(L.erase t)=>u.val+t)
    _ = _ := Fintype.card_coe _

theorem normal_exists {d : ℕ} (hd : 0 < d) (L : Finset (WV d)) (hL : L.card=d) :
    ∃ z : WV d,z≠0 ∧ normal L z := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < L.card by rwa [hL])
  let S := (wBilin d).orthogonal (spanAt L t)
  have hRank : 0 < Module.finrank F S := by
    change 0 < Module.finrank F ((wBilin d).orthogonal (spanAt L t))
    rw [LinearMap.BilinForm.finrank_orthogonal (w_nondeg d),w_finrank]
    have h := spanAt_le L t
    rw [Finset.card_erase_of_mem ht,hL] at h
    omega
  have hn : S≠⊥ := by
    intro h
    rw [h,finrank_bot] at hRank
    omega
  obtain ⟨z,hz,hne⟩ := (S.ne_bot_iff).mp hn
  exact ⟨z,hne,(ortho_spanAt L t ht z).1 hz⟩

def rowFlat {d : ℕ} (R : WV d→F) (t : WV d) : Prop :=
  ∃ s : F,∀ x,R x=wDot t x+s

def rowVal {d : ℕ} (Q R : WV d→F) (t x : WV d) : F := wDot t x+Q t+R x

def rowBit {d : ℕ} (Q R : WV d→F) (t x : WV d) : Bool := decide (rowVal Q R t x=1)

theorem bit_inj : Function.Injective (fun x : F=>decide (x=1)) := by
  intro x y
  rcases f_eq_01 x with rfl|rfl <;> rcases f_eq_01 y with rfl|rfl <;> decide

theorem row_constant {d : ℕ} (Q R : WV d→F) (t : WV d) :
    (∀ x y,rowBit Q R t x=rowBit Q R t y) ↔ rowFlat R t := by
  constructor
  · intro h
    refine ⟨R 0,fun x=>?_⟩
    have he : rowVal Q R t x=rowVal Q R t 0 := bit_inj (h x 0)
    simp only [rowVal,w_zeroR,zero_add] at he
    linear_combination he - f_double (wDot t x)
  · rintro ⟨s,hs⟩ x y
    have he (x : WV d) : rowVal Q R t x=Q t+s := by
      rw [rowVal,hs x]
      linear_combination f_double (wDot t x)
    exact congrArg (fun z : F=>decide (z=1)) ((he x).trans (he y).symm)

theorem rowFlat_subsingleton {d : ℕ} (R : WV d→F) (t u : {x : WV d // rowFlat R x}) : t=u := by
  obtain ⟨a,ha⟩ := t.property
  obtain ⟨b,hb⟩ := u.property
  have e : a=b := by
    have h := (ha 0).symm.trans (hb 0)
    simpa only [w_zeroR,zero_add] using h
  apply Subtype.ext
  funext i
  have hh := (ha (delta i)).symm.trans (hb (delta i))
  rw [w_comm t.val,w_comm u.val,w_delta,w_delta,e] at hh
  exact add_right_cancel hh

def deriv {d : ℕ} (R : WV d→F) (h x : WV d) : F := R (x+h)+R x

theorem deriv_add {d : ℕ} (R : WV d→F) (a b x : WV d) :
    deriv R (a+b) x=deriv R a (x+b)+deriv R b x := by
  unfold deriv
  rw [show x+b+a=x+(a+b) by abel]
  linear_combination -f_double (R (x+b))

theorem deriv_flat {d : ℕ} (R : WV d→F) (h t : WV d) (ht : rowFlat R t) (x : WV d) :
    deriv R h x=wDot t h := by
  obtain ⟨s,hs⟩ := ht
  rw [deriv,hs (x+h),hs x,w_addR]
  linear_combination f_double (wDot t x) + f_double s

theorem row_ne {d : ℕ} (Q R : WV d→F) (t x h : WV d) :
    rowBit Q R t x≠rowBit Q R t (x+h) ↔ deriv R h x=1+wDot t h := by
  have he (a b : F) : (decide (a=1)≠decide (b=1)) ↔ a+b=1 := by
    rcases f_eq_01 a with rfl|rfl <;> rcases f_eq_01 b with rfl|rfl <;> decide
  unfold rowBit
  rw [he]
  have hsum : rowVal Q R t x+rowVal Q R t (x+h)=wDot t h+deriv R h x := by
    unfold rowVal deriv
    rw [w_addR]
    linear_combination f_double (wDot t x) + f_double (Q t)
  rw [hsum]
  generalize wDot t h=a
  generalize deriv R h x=b
  rcases f_eq_01 a with rfl|rfl <;> rcases f_eq_01 b with rfl|rfl <;> decide

theorem mixed_ne {d : ℕ} (Q R : WV d→F) (t u x : WV d) :
    rowBit Q R t x≠rowBit Q R u x ↔ wDot (t+u) x+(Q t+Q u)=1 := by
  have he (a b : F) : (decide (a=1)≠decide (b=1)) ↔ a+b=1 := by
    fin_cases a <;> fin_cases b <;> decide
  unfold rowBit
  rw [he]
  have hsum : rowVal Q R t x+rowVal Q R u x=wDot (t+u) x+(Q t+Q u) := by
    unfold rowVal
    rw [w_addL]
    linear_combination f_double (R x)
  rw [hsum]

theorem f_not_odd (x y : F) : x≠1+y ↔ x=y := by
  rcases f_eq_01 x with rfl|rfl <;> rcases f_eq_01 y with rfl|rfl <;> decide
theorem f_odd (x y : F) : 1+(x+y)≠(1+x)+(1+y) := by fin_cases x <;> fin_cases y <;> decide

def separates {d : ℕ} (Q R : WV d→F) (L : Finset (WV d)) : Prop :=
  ∀ x y : WV d,x≠y → ∃ t ∈ L,rowBit Q R t x≠rowBit Q R t y

theorem separation_test {d : ℕ} (Q R : WV d→F) (L : Finset (WV d)) (hL : L.Nonempty) :
    separates Q R L ↔ ∀ h : WV d,h≠0 → normal L h →
      ∀ t ∈ L,∀ x,deriv R h x=1+wDot t h := by
  constructor
  · intro hsep h hn hNor t ht x
    have hne : x≠x+h := by
      intro e
      apply hn
      exact add_left_cancel (e.symm.trans (add_zero x).symm)
    obtain ⟨u,hu,hb⟩ := hsep x (x+h) hne
    exact ((row_ne Q R u x h).1 hb).trans
      (congrArg (1+·) ((normal_eq L h).1 hNor u hu t ht))
  · intro ht x y hxy
    by_contra! h
    let z := x+y
    have hZ : z≠0 := fun hz=>hxy ((v_zero x y).1 hz)
    have he : x+z=y := v_cancel x y
    have hz (t : WV d) (ht : t ∈ L) : deriv R z x=wDot t z := by
      apply (f_not_odd _ _).1
      intro hD
      apply (row_ne Q R t x z).2 hD
      rw [he]
      exact h t ht
    have hN : normal L z :=
      (normal_eq L z).2 (fun t h₁ u h₂=>(hz _ h₁).symm.trans (hz _ h₂))
    obtain ⟨t,hT⟩ := hL
    have hc := (hz t hT).symm.trans (ht z hZ hN t hT x)
    exact one_ne_zero (by linear_combination -hc)

def goodBasis {d : ℕ} (R : WV d→F) (L : Finset (WV d)) : Prop :=
  L.card=d ∧ ∃ (h : WV d) (c : F),h≠0 ∧ (∀ t ∈ L,wDot t h=c) ∧
    (∀ z,normal L z→z=0 ∨ z=h) ∧ ∀ x,deriv R h x=1+c

theorem basis_sep {d : ℕ} (hd : 0 < d) (Q R : WV d→F) (L : Finset (WV d)) :
    (separates Q R L ∧ L.card=d) ↔ goodBasis R L := by
  constructor
  · rintro ⟨hs,hc⟩
    have hL : L.Nonempty := Finset.card_pos.mp (by rwa [hc])
    have e := (separation_test Q R L hL).1 hs
    obtain ⟨t,ht⟩ := hL
    obtain ⟨h,h₀,hn⟩ := normal_exists hd L hc
    have one (z : WV d) (hz : normal L z) : z=0 ∨ z=h := by
      by_cases hZ : z=0
      · exact Or.inl hZ
      right
      by_contra hne
      have hS : h+z≠0 := fun he=>hne ((v_zero h z).1 he).symm
      have hsum := e (h+z) hS (normal_add hn hz) t ht 0
      rw [deriv_add,w_addR,e h h₀ hn t ht,e z hZ hz t ht] at hsum
      exact f_odd _ _ hsum.symm
    exact ⟨hc,h,wDot t h,h₀,fun u hu=>(normal_eq L h).1 hn u hu t ht,one,e h h₀ hn t ht⟩
  · rintro ⟨hc,h,c,hne,hC,hN,hD⟩
    have hL : L.Nonempty := Finset.card_pos.mp (by rwa [hc])
    refine ⟨(separation_test Q R L hL).2 ?_,hc⟩
    intro z hZ hzn t ht x
    obtain rfl := (hN z hzn).resolve_left hZ
    rw [hC t ht,hD]

theorem odd_half {d : ℕ} (h : WV d) (hh : h≠0) (c : F) :
    2*(Finset.univ.filter (fun x : WV d=>wDot h x+c=1)).card=Fintype.card (WV d) := by
  obtain ⟨p,hp⟩ := w_choose h hh
  have hinv (x : WV d) : x+p+p=x := by rw [add_assoc,v_double,add_zero]
  let e : WV d≃WV d := ⟨fun x=>x+p,fun x=>x+p,hinv,hinv⟩
  let Y := (Finset.univ : Finset (WV d)).filter (fun x=>wDot h x+c=1)
  let N := (Finset.univ : Finset (WV d)).filter (fun x=>wDot h x+c≠1)
  have ht (x : WV d) : e x ∈ N ↔ x ∈ Y := by
    simp only [Y,N,Finset.mem_filter,Finset.mem_univ,true_and,e,Equiv.coe_fn_mk,w_addR,w_comm h p,hp]
    generalize wDot h x=a
    rcases f_eq_01 a with rfl|rfl <;> rcases f_eq_01 c with rfl|rfl <;> decide
  have he : Y.map e.toEmbedding=N := by
    ext x
    constructor
    · rintro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
      exact (ht y).2 hy
    · intro hx
      obtain ⟨y,rfl⟩ := e.surjective x
      exact Finset.mem_map.mpr ⟨y,(ht y).1 hx,rfl⟩
  have hc : Y.card=N.card := (Finset.card_map _).symm.trans (congrArg Finset.card he)
  have hall : Y.card+N.card=Fintype.card (WV d) := by
    simpa [Y,N] using (Finset.card_filter_add_card_filter_not
      (s:=(Finset.univ : Finset (WV d))) (fun x : WV d=>wDot h x+c=1))
  change 2*Y.card=_
  omega

open Module Submodule

def planeKernel {d : ℕ} (h : WV d) : Submodule F (WV d) := LinearMap.ker ((wBilin d) h)

theorem kernel_mem {d : ℕ} (h x : WV d) : x ∈ planeKernel h ↔ wDot x h=0 := by
  simp only [planeKernel,LinearMap.mem_ker,wBilin_apply,w_comm h]

theorem plane_nonempty {d : ℕ} (h : WV d) (hn : h≠0) (c : F) : ∃ x,wDot x h=c := by
  obtain ⟨p,hp⟩ := w_choose h hn
  exact ⟨c • p,by rw [w_smulL,hp,mul_one]⟩

theorem rank_kernel {d : ℕ} (h : WV d) (hn : h≠0) : finrank F (planeKernel h)=d-1 := by
  have hs : Function.Surjective ((wBilin d) h) := by
    intro c
    obtain ⟨p,hp⟩ := plane_nonempty h hn c
    exact ⟨p,(w_comm h p).trans hp⟩
  have hr := LinearMap.finrank_range_add_finrank_ker ((wBilin d) h)
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,w_finrank] at hr
  unfold planeKernel
  omega

abbrev Plane {d : ℕ} (h : WV d) (c : F) := {x : WV d // wDot x h=c}

theorem plane_card {d : ℕ} (h : WV d) (hn : h≠0) (c : F) : Fintype.card (Plane h c)=2^(d-1) := by
  obtain ⟨a,ha⟩ := plane_nonempty h hn c
  let e : Plane h c ≃ planeKernel h :=
    ⟨fun x=>⟨x.val+a,(kernel_mem h _).2 (by rw [w_addL,x.property,ha,f_double])⟩,
      fun y=>⟨y.val+a,by rw [w_addL,(kernel_mem h _).1 y.property,ha,zero_add]⟩,
      fun x=>Subtype.ext (by change x.val+a+a=x.val; rw [add_assoc,v_double,add_zero]),
      fun y=>Subtype.ext (by change y.val+a+a=y.val; rw [add_assoc,v_double,add_zero])⟩
  rw [Fintype.card_congr e,Module.card_eq_pow_finrank (K:=F),rank_kernel h hn]
  rfl

def planeBasis {d : ℕ} (h : WV d) (c : F) (L : Finset (WV d)) : Prop :=
  L.card=d ∧ (∀ t ∈ L,wDot t h=c) ∧ (∀ z,normal L z→z=0 ∨ z=h)

theorem span_plane {d : ℕ} {h : WV d} {c : F} {L : Finset (WV d)} (hn : h≠0)
    (hp : ∀ t ∈ L,wDot t h=c) {a : WV d} (ha : a ∈ L) :
    spanAt L a ≤ planeKernel h := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact (kernel_mem h _).2 (by rw [w_addL,hp _ (Finset.mem_of_mem_erase j.property),hp _ ha,f_double])

theorem span_full {d : ℕ} {h : WV d} {c : F} {L : Finset (WV d)} (hn : h≠0)
    (hp : planeBasis h c L) {a : WV d} (ha : a ∈ L) : spanAt L a=planeKernel h := by
  have hle := span_plane hn hp.2.1 ha
  have hA : (wBilin d).orthogonal (spanAt L a) ≤ Submodule.span F {h} := by
    intro z hz
    rcases hp.2.2 z ((ortho_spanAt L a ha z).1 hz) with rfl|rfl
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span (Set.mem_singleton _)
  have hd := Submodule.finrank_mono hA
  rw [finrank_span_singleton hn,LinearMap.BilinForm.finrank_orthogonal (w_nondeg d),w_finrank] at hd
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [rank_kernel h hn]
  omega

theorem plane_unique {d : ℕ} {h : WV d} {L : Finset (WV d)} {a : WV d} (hn : h≠0)
    (ha : a ∈ L) (hs : spanAt L a=planeKernel h) (z : WV d) (hz : normal L z) : z=0 ∨ z=h := by
  have hl : Submodule.span F {h} ≤ (wBilin d).orthogonal (planeKernel h) := by
    apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    exact fun y hy=>(kernel_mem h y).1 hy
  have hEq : Submodule.span F {h}=(wBilin d).orthogonal (planeKernel h) := by
    apply Submodule.eq_of_le_of_finrank_le hl
    rw [finrank_span_singleton hn,LinearMap.BilinForm.finrank_orthogonal (w_nondeg d),w_finrank,rank_kernel h hn]
    omega
  have h := (ortho_spanAt L a ha z).2 hz
  rw [hs,←hEq,Submodule.mem_span_singleton] at h
  obtain ⟨s,rfl⟩ := h
  rcases f_eq_01 s with rfl|rfl <;> simp

def rowset {d : ℕ} (p : Fin (d+1)→WV (d+1)) : Finset (WV (d+1)) := Finset.univ.image p

theorem range_steps {d : ℕ} (p : Fin (d+1)→WV (d+1)) (hp : Function.Injective p) :
    Set.range (fun i : Fin d=>p i.succ + p 0) =
      Set.range (fun x : ↥((rowset p).erase (p 0))=>x.val+p 0) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨⟨p i.succ,Finset.mem_erase.mpr ⟨fun he=>Fin.succ_ne_zero i (hp he),?_⟩⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨i.succ,Finset.mem_univ _,rfl⟩
  · rintro ⟨⟨y,hy⟩,rfl⟩
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hmem
    cases j using Fin.cases with
    | zero => exact (hne rfl).elim
    | succ j => exact ⟨j,rfl⟩

abbrev PlaneSets {d : ℕ} (h : WV d) (c : F) := {L : Finset (WV d) // planeBasis h c L}

abbrev Ordered {d : ℕ} (h : WV (d+1)) (c : F) :=
  {p : Fin (d+1)→WV (d+1) // Function.Injective p ∧ planeBasis h c (rowset p)}

def orderRows {d : ℕ} (h : WV (d+1)) (c : F) :
    (Σ L : PlaneSets h c,(Fin (d+1)≃↥L.val)) ≃ Ordered h c := by
  let er (L : PlaneSets h c) (f : Fin (d+1)≃↥L.val) : Fin (d+1)→WV (d+1) := fun i=>(f i).val
  have hS (L : PlaneSets h c) (f : Fin (d+1)≃↥L.val) : rowset (er L f)=L.val := by
    ext x
    change (x ∈ Finset.univ.image (er L f)) ↔ x ∈ L.val
    constructor
    · intro hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      exact (f u).property
    · intro hx
      exact Finset.mem_image.mpr ⟨f.symm ⟨x,hx⟩,Finset.mem_univ _,congrArg Subtype.val (f.apply_symm_apply _)⟩
  let enc (s : Σ L : PlaneSets h c,Fin (d+1)≃↥L.val) : Ordered h c :=
    ⟨er s.1 s.2,Subtype.val_injective.comp s.2.injective,by rw [hS]; exact s.1.property⟩
  refine Equiv.ofBijective enc ⟨?_,?_⟩
  · rintro ⟨L,e⟩ ⟨M,f⟩ he
    have he' : er L e=er M f := congrArg Subtype.val he
    have hLM : L=M := Subtype.ext ((hS L e).symm.trans (he' ▸ hS M f))
    subst M
    have hEF : e=f := Equiv.ext (fun i=>Subtype.ext (congrFun he' i))
    subst f
    rfl
  · intro p
    let L : PlaneSets h c := ⟨rowset p.val,p.property.2⟩
    let f (i : Fin (d+1)) : ↥L.val := ⟨p.val i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨fun i j he=>p.property.1 (congrArg Subtype.val he),?_⟩
      intro x
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i,Subtype.ext hi⟩
    exact ⟨⟨L,Equiv.ofBijective f hf⟩,rfl⟩

abbrev PlaneIndependent {d : ℕ} (h : WV (d+1)) :=
  {p : Fin d→planeKernel h // LinearIndependent F p}

theorem point_mem {d : ℕ} {h : WV (d+1)} {c : F} (p : Ordered h c) (i : Fin (d+1)) :
    wDot (p.val i) h=c :=
  p.property.2.2.1 _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem step_mem {d : ℕ} {h : WV (d+1)} {c : F} (p : Ordered h c) (i : Fin d) :
    p.val i.succ+p.val 0 ∈ planeKernel h :=
  (kernel_mem h _).2 (by rw [w_addL,point_mem p,point_mem p,f_double])

theorem independent_steps {d : ℕ} {h : WV (d+1)} (hn : h≠0) {c : F} (p : Ordered h c) :
    LinearIndependent F (fun i : Fin d => (⟨_,step_mem p i⟩ : planeKernel h)) := by
  have he : LinearIndependent F (fun i : Fin d=>p.val i.succ+p.val 0) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [range_steps p.val p.property.1]
    change Fintype.card (Fin d)=finrank F (spanAt (rowset p.val) (p.val 0))
    rw [span_full hn p.property.2 (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩),rank_kernel h hn,Fintype.card_fin]
    omega
  exact he.of_comp (planeKernel h).subtype

def encodeOrder {d : ℕ} {h : WV (d+1)} (hn : h≠0) {c : F} (p : Ordered h c) :
    Plane h c × PlaneIndependent h :=
  (⟨p.val 0,point_mem p 0⟩,⟨fun i=>⟨_,step_mem p i⟩,independent_steps hn p⟩)

def decodePoints {d : ℕ} {h : WV (d+1)} {c : F} (a : Plane h c) (s : PlaneIndependent h) :
    Fin (d+1)→WV (d+1) := Fin.cons a.val (fun i=>(s.val i).val+a.val)

theorem decoded_inj {d : ℕ} {h : WV (d+1)} {c : F} (a : Plane h c) (s : PlaneIndependent h) :
    Function.Injective (decodePoints a s) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rename_i j
    change a.val=(s.val j).val+a.val at h
    have he : (s.val j).val=0 := add_right_cancel (h.symm.trans (zero_add a.val).symm)
    exact (s.property.ne_zero j (Subtype.ext he)).elim
  · rename_i i
    change (s.val i).val+a.val=a.val at h
    have he : (s.val i).val=0 := add_right_cancel (h.trans (zero_add a.val).symm)
    exact (s.property.ne_zero i (Subtype.ext he)).elim
  · rename_i i j
    change (s.val i).val+a.val=(s.val j).val+a.val at h
    exact congrArg Fin.succ (s.property.injective (Subtype.ext (add_right_cancel h)))

theorem decoded_good {d : ℕ} {h : WV (d+1)} (hn : h≠0) {c : F} (a : Plane h c) (s : PlaneIndependent h) :
    planeBasis h c (rowset (decodePoints a s)) := by
  let p := decodePoints a s
  have hp := decoded_inj a s
  have ht : p 0 ∈ rowset p := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have hPlane : ∀ t ∈ rowset p,wDot t h=c := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    cases i using Fin.cases with
    | zero => exact a.property
    | succ i =>
      change wDot ((s.val i).val+a.val) h=c
      rw [w_addL,(kernel_mem h _).1 (s.val i).property,a.property,zero_add]
  refine ⟨by simp [rowset,Finset.card_image_of_injective _ hp],hPlane,?_⟩
  have he (i : Fin d) : p i.succ+p 0=(s.val i).val := by
    change (s.val i).val+a.val+a.val=_
    rw [add_assoc,v_double,add_zero]
  have hI : LinearIndependent F (fun i : Fin d=>p i.succ+p 0) := by
    simp only [he]
    exact s.property.map' (planeKernel h).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hSpan : spanAt (rowset p) (p 0)=planeKernel h := by
    apply Submodule.eq_of_le_of_finrank_le (span_plane hn hPlane ht)
    rw [spanAt,←range_steps p hp,finrank_span_eq_card hI,Fintype.card_fin,rank_kernel h hn]
    omega
  exact plane_unique hn ht hSpan

def encodeEquiv {d : ℕ} (h : WV (d+1)) (hn : h≠0) (c : F) :
    Ordered h c≃Plane h c × PlaneIndependent h := by
  refine Equiv.ofBijective (encodeOrder hn) ⟨?_,?_⟩
  · intro p q h
    have hp : p.val 0=q.val 0 := congrArg (fun x : Plane _ _ × PlaneIndependent _=>x.1.val) h
    apply Subtype.ext
    funext i
    cases i using Fin.cases
    · exact hp
    · rename_i i
      have he : p.val i.succ+p.val 0=q.val i.succ+q.val 0 :=
        congrArg (fun x : Plane _ _ × PlaneIndependent _=>(x.2.val i).val) h
      rw [hp] at he
      exact add_right_cancel he
  · rintro ⟨a,s⟩
    let p : Ordered h c := ⟨decodePoints a s,decoded_inj a s,decoded_good hn a s⟩
    refine ⟨p,Prod.ext rfl (Subtype.ext ?_)⟩
    funext i
    apply Subtype.ext
    change (s.val i).val+a.val+a.val=_
    rw [add_assoc,v_double,add_zero]

theorem order_card {d : ℕ} (h : WV (d+1)) (c : F) :
    Fintype.card (Ordered h c)= (d+1).factorial*Fintype.card (PlaneSets h c) := by
  rw [←Fintype.card_congr (orderRows h c),Fintype.card_sigma]
  have hC (L : PlaneSets h c) : Fintype.card (Fin (d+1)≃↥L.val)=(d+1).factorial := by
    let e : Fin (d+1)≃↥L.val := Fintype.equivOfCardEq (by simp [L.property.1])
    let iso : (Fin (d+1)≃↥L.val)≃Equiv.Perm (Fin (d+1)) :=
      ⟨fun f=>f.trans e.symm, fun f=>f.trans e, fun f=>by ext i; simp, fun f=>by ext i; simp⟩
    rw [Fintype.card_congr iso,Fintype.card_perm,Fintype.card_fin]
  simp [hC,mul_comm]

theorem plane_sets_card {d : ℕ} (h : WV (d+1)) (hn : h≠0) (c : F) :
    (d+1).factorial*Fintype.card (PlaneSets h c)=2^d*∏ i ∈ Finset.range d,(2^d-2^i) := by
  rw [←order_card,Fintype.card_congr (encodeEquiv h hn c),Fintype.card_prod,plane_card h hn]
  have hr : finrank F (planeKernel h)=d := by rw [rank_kernel h hn]; omega
  have e := card_linearIndependent (K:=F) (V:=planeKernel h) (k:=d) (by rwa [hr])
  rw [Nat.card_eq_fintype_card,hr] at e
  have hF : Fintype.card F=2 := by decide
  rw [hF] at e
  rw [e,Fin.prod_univ_eq_prod_range (fun i=>(2:ℕ)^d-2^i) d,Nat.add_sub_cancel]

def directionsOf {d : ℕ} (R : WV d→F) : Finset (WV d) :=
  Finset.univ.filter (fun h=>h≠0 ∧ ∃ a,∀ x,deriv R h x=a)

abbrev Dir {d : ℕ} (R : WV d→F) := ↥(directionsOf R)

theorem dir_data {d : ℕ} {R : WV d→F} (h : Dir R) : h.val≠0 ∧ ∃ a,∀ x,deriv R h.val x=a :=
  (Finset.mem_filter.mp h.property).2

def height {d : ℕ} {R : WV d→F} (h : Dir R) : F := 1+(dir_data h).2.choose

theorem height_eq {d : ℕ} {R : WV d→F} (h : Dir R) (x : WV d) :
    deriv R h.val x=1+height h := by
  rw [(dir_data h).2.choose_spec x,height,←add_assoc,f_double,zero_add]

abbrev GoodBases {d : ℕ} (R : WV d→F) := {L : Finset (WV d) // goodBasis R L}

theorem unique_dir {d : ℕ} {R : WV d→F} {L : Finset (WV d)}
    (h v : Dir R) (hp : planeBasis h.val (height h) L) (hv : planeBasis v.val (height v) L) : h=v := by
  have hn : normal L v.val := (normal_eq L _).2 (fun t ht u hu=>(hv.2.1 t ht).trans (hv.2.1 u hu).symm)
  exact Subtype.ext ((hp.2.2 v.val hn).resolve_left (dir_data v).1).symm

def basisDirs {d : ℕ} (R : WV d→F) :
    (Σ h : Dir R,PlaneSets h.val (height h)) ≃ GoodBases R := by
  let e (q : Σ h : Dir R,PlaneSets h.val (height h)) : GoodBases R :=
    ⟨q.2.val,q.2.property.1,q.1.val,height q.1,(dir_data q.1).1,
      q.2.property.2.1,q.2.property.2.2,height_eq q.1⟩
  refine Equiv.ofBijective e ⟨?_,?_⟩
  · rintro ⟨h,L⟩ ⟨v,K⟩ he
    have hl : L.val=K.val := congrArg Subtype.val he
    have hv : planeBasis v.val (height v) L.val := hl.symm ▸ K.property
    have hvh := unique_dir h v L.property hv
    subst v
    have heq : L=K := Subtype.ext hl
    subst K
    rfl
  · intro L
    obtain ⟨hC,h,c,hn,hH,hN,hD⟩ := L.property
    let H : Dir R := ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,1+c,hD⟩⟩
    have hc : height H=c := by
      have hx := (height_eq H 0).symm.trans (hD 0)
      exact add_left_cancel hx
    exact ⟨⟨H,⟨L.val,hC,fun t ht=>(hH t ht).trans hc.symm,hN⟩⟩,Subtype.ext rfl⟩

theorem no_flat_basis {d : ℕ} {R : WV d→F} (L : GoodBases R) (t : WV d) (ht : t ∈ L.val) : ¬rowFlat R t := by
  obtain ⟨_,h,c,_,hc,_,hD⟩ := L.property
  intro hf
  have he := (deriv_flat R h t hf 0).symm.trans (hD 0)
  rw [hc t ht] at he
  exact (f_not_odd c c).2 rfl he

abbrev FlatRows {d : ℕ} (R : WV d→F) := {t : WV d // rowFlat R t}
abbrev GoodSets {d : ℕ} (R : WV d→F) := {T : Finset (WV d) // goodBasis R (T.filter (fun t=>¬rowFlat R t))}

def flatEmb {d : ℕ} (R : WV d→F) : FlatRows R ↪ WV d := ⟨Subtype.val,Subtype.val_injective⟩

def flatPart {d : ℕ} {R : WV d→F} (T : Finset (WV d)) : Finset (FlatRows R) := T.subtype (rowFlat R)

theorem join_nonflat {d : ℕ} {R : WV d→F} (L : GoodBases R) (K : Finset (FlatRows R)) :
    (L.val ∪ K.map (flatEmb R)).filter (fun t=>¬rowFlat R t)=L.val := by
  ext t
  simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_map]
  constructor
  · rintro ⟨ht|⟨u,hu,he⟩,hn⟩
    · exact ht
    · exact (hn (he ▸ u.property)).elim
  · exact fun ht=>⟨Or.inl ht,no_flat_basis L t ht⟩

theorem join_flat {d : ℕ} {R : WV d→F} (L : GoodBases R) (K : Finset (FlatRows R)) :
    flatPart (R:=R) (L.val ∪ K.map (flatEmb R))=K := by
  ext t
  simp only [flatPart,Finset.mem_subtype,Finset.mem_union,Finset.mem_map]
  constructor
  · rintro (he|⟨u,hu,h⟩)
    · exact (no_flat_basis L t.val he t.property).elim
    · exact (Subtype.ext h) ▸ hu
  · exact fun ht=>Or.inr ⟨t,ht,rfl⟩

def allGood {d : ℕ} (R : WV d→F) : GoodBases R × Finset (FlatRows R) ≃ GoodSets R where
  toFun q := ⟨q.1.val ∪ q.2.map (flatEmb R),by rw [join_nonflat]; exact q.1.property⟩
  invFun t := (⟨t.val.filter (fun a=>¬rowFlat R a),t.property⟩,flatPart t.val)
  left_inv := by
    rintro ⟨L,K⟩
    exact Prod.ext (Subtype.ext (join_nonflat L K)) (join_flat L K)
  right_inv t := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_map,flatPart,Finset.mem_subtype]
    constructor
    · rintro (⟨h,_⟩|⟨u,h,he⟩)
      · exact h
      · exact he ▸ h
    · intro hx
      by_cases hF : rowFlat R x
      · exact Or.inr ⟨⟨x,hF⟩,hx,rfl⟩
      · exact Or.inl ⟨hx,hF⟩

theorem flat_choice_count {d : ℕ} (R : WV d→F) :
    Fintype.card (Finset (FlatRows R))=if ∃ t,rowFlat R t then 2 else 1 := by
  rw [Fintype.card_finset]
  by_cases he : ∃ t,rowFlat R t
  · obtain ⟨t,ht⟩ := he
    letI : Unique (FlatRows R) := ⟨⟨⟨t,ht⟩⟩,fun x=>rowFlat_subsingleton R x _⟩
    rw [Fintype.card_unique,pow_one]
    simp [show ∃ t,rowFlat R t from ⟨t,ht⟩]
  · have hn : IsEmpty (FlatRows R) := ⟨fun t=>he ⟨t.val,t.property⟩⟩
    rw [Fintype.card_of_isEmpty,pow_zero,if_neg he]

theorem protected_count {d : ℕ} (R : WV (d+1)→F) :
    (d+1).factorial*Fintype.card (GoodSets R) =
      (if ∃ t,rowFlat R t then 2 else 1)*(directionsOf R).card*
      2^d*∏ i ∈ Finset.range d,(2^d-2^i) := by
  rw [←Fintype.card_congr (allGood R),Fintype.card_prod,←Fintype.card_congr (basisDirs R),
    Fintype.card_sigma,flat_choice_count]
  let B := if ∃ t,rowFlat R t then 2 else 1
  have he (h : Dir R) :
      (d+1).factorial*Fintype.card (PlaneSets h.val (height h))=2^d*∏ i ∈ Finset.range d,(2^d-2^i) :=
    plane_sets_card _ (dir_data h).1 _
  calc
    _ = B*(∑ h : Dir R,(d+1).factorial*Fintype.card (PlaneSets h.val (height h))) := by
      rw [←Finset.mul_sum]
      dsimp only [B]
      ac_rfl
    _ = _ := by
      simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,B]
      ac_rfl

def tableBy {d : ℕ} (v : Fin (2^d)≃WV d) (Q R : WV d→F) : Table (2^d) d :=
  fun i j=>rowBit Q R (v i) (v j)

def moveSet {d : ℕ} (v : Fin (2^d)≃WV d) (T : Finset (Fin (2^d))) : Finset (WV d) :=
  T.map v.toEmbedding

theorem moved_mem {d : ℕ} (v : Fin (2^d)≃WV d) (T : Finset (Fin (2^d))) (i : Fin (2^d)) :
    v i ∈ moveSet v T ↔ i ∈ T := Finset.mem_map' _

def hasAlign {d : ℕ} (Q R : WV d→F) : Prop :=
  ∃ u : WV d,∀ t,rowFlat R t ∨ Q t=wDot t u+R u

theorem table_balanced {d : ℕ} (v : Fin (2^d)≃WV d) (Q R : WV d→F) (T : Finset (Fin (2^d))) :
    balanced (tableBy v Q R) T := by
  intro j _ k _ hne
  let A := tableBy v Q R
  let E := Finset.univ.filter (fun x : WV d=>wDot (v j+v k) x+(Q (v j)+Q (v k))=1)
  have hm : moveSet v (colDiff (A j) (A k))=E := by
    ext x
    obtain ⟨i,rfl⟩ := v.surjective x
    simp only [moved_mem,colDiff,Finset.mem_filter,
      Finset.mem_univ,true_and,E,A,tableBy,mixed_ne]
  have hn : v j+v k≠0 := fun he=>hne (v.injective ((v_zero _ _).1 he))
  change 2*(colDiff (A j) (A k)).card=_
  rw [←Finset.card_map v.toEmbedding,show (colDiff (A j) (A k)).map v.toEmbedding=E from hm]
  exact (odd_half (v j+v k) hn _).trans ((Fintype.card_congr v.symm).trans (Fintype.card_fin _))

theorem table_aligned {d : ℕ} (v : Fin (2^d)≃WV d) (Q R : WV d→F) :
    (∃ j,uniformAt (tableBy v Q R) j) ↔ hasAlign Q R := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨v j,fun t=>?_⟩
    by_cases hn : rowFlat R t
    · exact Or.inl hn
    obtain ⟨i,rfl⟩ := v.surjective t
    right
    have hy : rowBit Q R (v i) (v j)≠true := by
      intro hh
      have hall := hj i hh
      apply hn
      apply (row_constant Q R (v i)).1
      intro x y
      obtain ⟨a,rfl⟩ := v.surjective x
      obtain ⟨b,rfl⟩ := v.surjective y
      exact (hall a).trans (hall b).symm
    have hz : rowVal Q R (v i) (v j)=0 := (f_eq_01 _).resolve_right (fun h=>hy (decide_eq_true h))
    unfold rowVal at hz
    linear_combination hz - f_double (wDot (v i) (v j)) - f_double (R (v j))
  · rintro ⟨u,hu⟩
    refine ⟨v.symm u,fun i hi j=>?_⟩
    change rowBit Q R (v i) (v (v.symm u))=true at hi
    rw [Equiv.apply_symm_apply] at hi
    rcases hu (v i) with hf|he
    · exact ((row_constant Q R _).2 hf (v j) u).trans hi
    · have hn : rowVal Q R (v i) u=0 := by
        unfold rowVal
        linear_combination he + f_double (wDot (v i) u) + f_double (R u)
      have hO : rowVal Q R (v i) u=1 := of_decide_eq_true hi
      exact (zero_ne_one (hn.symm.trans hO)).elim

theorem moved_live {d : ℕ} (v : Fin (2^d)≃WV d) (Q R : WV d→F) (T : Finset (Fin (2^d))) :
    moveSet v (live (tableBy v Q R) T)=(moveSet v T).filter (fun t=>¬rowFlat R t) := by
  ext z
  obtain ⟨i,rfl⟩ := v.surjective z
  simp only [Finset.mem_filter,moved_mem,live_mem,tableBy]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨j,k,h⟩ hf
    exact h ((row_constant Q R _).2 hf (v j) (v k))
  · intro hn
    by_contra! hh
    apply hn ((row_constant Q R _).1 ?_)
    intro x y
    obtain ⟨j,rfl⟩ := v.surjective x
    obtain ⟨k,rfl⟩ := v.surjective y
    exact hh j k

theorem table_separates {d : ℕ} (v : Fin (2^d)≃WV d) (Q R : WV d→F) (T : Finset (Fin (2^d))) :
    distinguishes (tableBy v Q R) T ↔ separates Q R ((moveSet v T).filter (fun t=>¬rowFlat R t)) := by
  constructor
  · intro hh x y hxy
    obtain ⟨j,rfl⟩ := v.surjective x
    obtain ⟨k,rfl⟩ := v.surjective y
    obtain ⟨i,hi,he⟩ := hh j k (fun e=>hxy (congrArg v e))
    have hd : ¬rowFlat R (v i) := fun h=>he ((row_constant Q R _).2 h (v j) (v k))
    exact ⟨v i,Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,hi,rfl⟩,hd⟩,he⟩
  · intro hh j k hj
    obtain ⟨t,ht,he⟩ := hh (v j) (v k) (v.injective.ne hj)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp ht).1
    exact ⟨i,hi,he⟩

def goodIndex {d : ℕ} (v : Fin (2^d)≃WV d) (Q R : WV d→F) (T : Finset (Fin (2^d))) : Prop :=
  distinguishes (tableBy v Q R) T ∧ ∃ B, BitFit (tableBy v Q R) T B

theorem good_characterization {d : ℕ} (hd : 0 < d) (v : Fin (2^d)≃WV d) (Q R : WV d→F)
    (T : Finset (Fin (2^d))) :
    goodIndex v Q R T ↔ hasAlign Q R ∧ goodBasis R ((moveSet v T).filter (fun t=>¬rowFlat R t)) := by
  let A := tableBy v Q R
  let L := (moveSet v T).filter (fun t=>¬rowFlat R t)
  have hc : (live A T).card=L.card := (Finset.card_map _).symm.trans (congrArg Finset.card (moved_live v Q R T))
  have base (h : distinguishes A T) := (main A T (table_balanced v Q R T) h).1
  constructor
  · rintro ⟨h,ho⟩
    obtain ⟨hg,ha⟩ := (base h).1 ho
    exact ⟨(table_aligned v Q R).1 ha,(basis_sep hd Q R L).1
      ⟨(table_separates v Q R T).1 h,hc.symm.trans hg⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨hs,hg⟩ := (basis_sep hd Q R L).2 hb
    have h := (table_separates v Q R T).2 hs
    exact ⟨h,(base h).2 ⟨hc.trans hg,(table_aligned v Q R).2 ha⟩⟩

theorem norm_move {d : ℕ} (v : Fin (2^d)≃WV d) (L : Finset (Fin (2^d))) (z : WV d) :
    normal (moveSet v L) z ↔ ∀ i ∈ L,∀ j ∈ L,wDot (v i+v j) z=0 := by
  constructor
  · intro h i hi j hj
    exact h _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩) _ (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  · intro h x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact h i hi j hj

theorem coord_move {d : ℕ} (v : Fin (2^d)≃WV d) (L : Finset (Fin (2^d))) (h : WV d) (c : F) :
    (∀ t ∈ moveSet v L,wDot t h=c) ↔ ∀ i ∈ L,wDot (v i) h=c := by
  constructor
  · intro hh i hi
    exact hh _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  · intro hh t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht
    exact hh i hi

set_option maxHeartbeats 1500000 in

theorem finish2425 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : ℕ, 0 < d →
  let n := 2^d
  let m := n
  let V := Fin d → ZMod 2
  let dot := fun x y : V => ∑ a : Fin d, x a * y a
  ∀ (v : Fin n ≃ V) (Q R : V → ZMod 2),
  let A := fun i j : Fin n => decide (dot (v i) (v j) + Q (v i) + R (v j) = 1)
  let flat := fun t : V => ∃ s : ZMod 2, ∀ x, R x = dot t x + s
  let aligned := ∃ u : V, ∀ t : V, flat t ∨ Q t = dot t u + R u
  let directions := Finset.univ.filter (fun h : V =>
    h ≠ 0 ∧ ∃ a : ZMod 2, ∀ x, R (x+h) + R x = a)
  let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
    List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
  let good := fun (T : Finset (Fin n)) =>
    (∀ j k : Fin n, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) ∧
    ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin d → ℕ),
      PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+d) M ∧
      (∀ h, tap h < n+m+H.size) ∧ M.output < n+d+M.size ∧
      ∀ i j, let w := H.wires (lit n i (Finset.univ \ T) ++ lit m j Finset.univ)
             M.eval (lit n i Finset.univ ++ List.ofFn (fun h =>
               !(w.getD (tap h) false))) = A i j
  (∀ T, let L := T.filter (fun i => ¬ flat (v i))
        good T ↔ aligned ∧ L.card = d ∧
          ∃ (h : V) (c : ZMod 2), h ≠ 0 ∧
            (∀ i ∈ L, dot (v i) h = c) ∧
            (∀ z : V, (∀ i ∈ L, ∀ k ∈ L, dot (v i + v k) z = 0) → z = 0 ∨ z = h) ∧
            ∀ x, R (x+h) + R x = 1+c) ∧
  d.factorial * (Finset.univ.filter good).card =
    (if aligned then (if ∃ t, flat t then 2 else 1) * directions.card *
      2^(d-1) * ∏ i ∈ Finset.range (d-1), (2^(d-1) - 2^i) else 0) := by
  classical
  intro d hd
  obtain ⟨e,rfl⟩ : ∃ e,d=e+1 := ⟨d-1,by omega⟩
  intro n m V dd v Q R A flat aligned directions onehot good
  have hd' : 0 < e+1 := hd
  have hA : A=tableBy v Q R := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [A,tableBy,rowBit,rowVal,dd,wDot,decide_eq_true_eq]
    exact ⟨fun h=>decide_eq_true h,fun h=>of_decide_eq_true h⟩
  have hGood (T : Finset (Fin n)) :
      good T↔aligned ∧ goodBasis R ((moveSet v T).filter (fun t=>¬rowFlat R t)) := by
    apply Iff.trans _ (good_characterization hd' v Q R T)
    change _↔distinguishes (tableBy v Q R) T ∧ ∃ B,BitFit (tableBy v Q R) T B
    rw [←hA]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨H,M,t,hH,hM,hRH,hRM,ht,hm,he⟩
      exact ⟨fun j h=>!(H.wires (blank n j)).getD (t h) false,H,M,t,hH,hM,hRH,hRM,ht,hm,by intros; rfl,he⟩
    · rintro ⟨B,H,M,t,hH,hM,hRH,hRM,ht,hm,_,he⟩
      exact ⟨H,M,t,hH,hM,hRH,hRM,ht,hm,he⟩
  refine ⟨?_,?_⟩
  · intro T L
    have hm : moveSet v L=(moveSet v T).filter (fun t=>¬rowFlat R t) := by
      ext x
      obtain ⟨i,rfl⟩ := v.surjective x
      have hl : i ∈ L ↔ i ∈ T ∧ ¬flat (v i) :=
        @Finset.mem_filter _ _ (fun j=>Classical.propDecidable (¬flat (v j))) T i
      have hr : v i ∈ (moveSet v T).filter (fun t=>¬rowFlat R t) ↔
          v i ∈ moveSet v T ∧ ¬rowFlat R (v i) := Finset.mem_filter
      exact (moved_mem v L i).trans (hl.trans
        ((and_congr (moved_mem v T i).symm Iff.rfl).trans hr.symm))
    rw [hGood,←hm]
    have hC : (moveSet v L).card=L.card := Finset.card_map _
    simp only [goodBasis,hC,norm_move,coord_move,deriv] <;> rfl
  · let G : Finset (Finset (Fin n)) :=
      letI : ∀ P : Prop,Decidable P := Classical.propDecidable
      Finset.univ.filter good
    change (e+1).factorial*G.card=_
    by_cases ha : aligned
    · have he (T : Finset (Fin n)) :
          good T↔goodBasis R ((moveSet v T).filter (fun t=>¬rowFlat R t)) :=
        (hGood T).trans (and_iff_right ha)
      let E := Equiv.finsetCongr v
      have hm :
          G.map E.toEmbedding=
            (Finset.univ : Finset (Finset V)).filter (fun T=>goodBasis R (T.filter (fun t=>¬rowFlat R t))) := by
        ext T
        obtain ⟨L,rfl⟩ := E.surjective T
        have hy : E L ∈ G.map E.toEmbedding ↔ L ∈ G := Finset.mem_map' _
        rw [hy,show E L=moveSet v L from rfl]
        simp only [G,Finset.mem_filter,Finset.mem_univ,true_and,he]
      have hCt : G.card=Fintype.card (GoodSets R) := by
        rw [←Finset.card_map E.toEmbedding,hm,Fintype.card_subtype]
      have hDir : directions=directionsOf R := by
        ext h
        let pred (t : V) := t≠0 ∧ ∃ a,∀ x : V,R (x+t)+R x=a
        have hl : h ∈ directions ↔ pred h := by
          letI : ∀ P : Prop,Decidable P := Classical.propDecidable
          have he : directions=(Finset.univ : Finset V).filter pred := rfl
          rw [he,Finset.mem_filter]
          exact ⟨And.right,fun hp=>⟨Finset.mem_univ _,hp⟩⟩
        have hr : h ∈ directionsOf R ↔ pred h := by
          unfold directionsOf
          rw [Finset.mem_filter]
          exact ⟨And.right,fun hp=>⟨Finset.mem_univ _,hp⟩⟩
        exact hl.trans hr.symm
      rw [if_pos ha,hCt,hDir]
      have h := protected_count (d:=e) R
      by_cases hF : ∃ t,flat t
      · rw [if_pos hF]
        rw [if_pos (show ∃ t,rowFlat R t from hF)] at h
        simpa only [Nat.add_sub_cancel] using h
      · rw [if_neg hF]
        rw [if_neg (show ¬∃ t,rowFlat R t from hF)] at h
        simpa only [Nat.add_sub_cancel] using h
    · have he : G=∅ := by
        ext T
        simp only [G,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
        exact iff_false_intro (fun h=>ha ((hGood T).1 h).1)
      rw [if_neg ha,he,Finset.card_empty,mul_zero]

end
end PEqualNP.Outside.L_lib_2425_aux


theorem PEqualNP.Outside.L_lib_2425 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : ℕ, 0 < d →
  let n := 2^d
  let m := n
  let V := Fin d → ZMod 2
  let dot := fun x y : V => ∑ a : Fin d, x a * y a
  ∀ (v : Fin n ≃ V) (Q R : V → ZMod 2),
  let A := fun i j : Fin n => decide (dot (v i) (v j) + Q (v i) + R (v j) = 1)
  let flat := fun t : V => ∃ s : ZMod 2, ∀ x, R x = dot t x + s
  let aligned := ∃ u : V, ∀ t : V, flat t ∨ Q t = dot t u + R u
  let directions := Finset.univ.filter (fun h : V =>
    h ≠ 0 ∧ ∃ a : ZMod 2, ∀ x, R (x+h) + R x = a)
  let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
    List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
  let good := fun (T : Finset (Fin n)) =>
    (∀ j k : Fin n, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) ∧
    ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin d → ℕ),
      PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+d) M ∧
      (∀ h, tap h < n+m+H.size) ∧ M.output < n+d+M.size ∧
      ∀ i j, let w := H.wires (lit n i (Finset.univ \ T) ++ lit m j Finset.univ)
             M.eval (lit n i Finset.univ ++ List.ofFn (fun h =>
               !(w.getD (tap h) false))) = A i j
  (∀ T, let L := T.filter (fun i => ¬ flat (v i))
        good T ↔ aligned ∧ L.card = d ∧
          ∃ (h : V) (c : ZMod 2), h ≠ 0 ∧
            (∀ i ∈ L, dot (v i) h = c) ∧
            (∀ z : V, (∀ i ∈ L, ∀ k ∈ L, dot (v i + v k) z = 0) → z = 0 ∨ z = h) ∧
            ∀ x, R (x+h) + R x = 1+c) ∧
  d.factorial * (Finset.univ.filter good).card =
    (if aligned then (if ∃ t, flat t then 2 else 1) * directions.card *
      2^(d-1) * ∏ i ∈ Finset.range (d-1), (2^(d-1) - 2^i) else 0) := by
  exact PEqualNP.Outside.L_lib_2425_aux.finish2425
